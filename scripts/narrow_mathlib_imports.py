#!/usr/bin/env python3
"""Audit and narrow monolithic `import Mathlib` headers in Tier-1 Lean modules.

Over 70% of `lean/GoldbachCircleToolkit/*.lean` modules currently import the entire
`Mathlib` monolith (6-7 GB peak RAM and ~25-30s cold elaboration per file). This
stdlib-only CLI provides two deterministic workflows:

1. `audit`: Offline scan of Tier-1 modules reporting monolithic `import Mathlib`
   usage and ranking the easiest narrowing candidates (smallest LOC, zero/fewest
   local monolithic dependencies) for contributors and agents.
2. `narrow`: Invokes Lean 4's `#min_imports` (via `lake env lean`) on a temporary
   copy of each target file, rewrites only the top `import` block in a temporary
   candidate, verifies the narrowed file compiles cleanly with zero errors, and
   only writes back when `--apply` is passed (optionally syncing the matching
   `docs/catalog.d/<Id>.json` shard's `imports` list via `--update-catalog`).

Usage:
    python scripts/narrow_mathlib_imports.py audit [--root PATH] [--top N] [--json]
    python scripts/narrow_mathlib_imports.py narrow FILE [FILE ...] [--apply] [--update-catalog]
"""
from __future__ import annotations

import argparse
import difflib
import io
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from check_tool_catalog import parse_lean_imports, strip_lean_comments_and_strings  # noqa: E402

TIER1_REL = Path("lean") / "GoldbachCircleToolkit"
_IMPORT_LINE_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_'.]+)\s*$")
_SKIP_MIN_IMPORT_PREFIXES = ("Init", "Std", "Lean", "ImportGraph", "Batteries")


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def audit_tier1_imports(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Scan `lean/GoldbachCircleToolkit/*.lean` and rank monolithic `import Mathlib` modules."""
    root = Path(root).resolve()
    kit_dir = root / TIER1_REL
    if not kit_dir.is_dir():
        raise FileNotFoundError(f"{TIER1_REL.as_posix()} not found under {root}")

    modules: list[dict[str, Any]] = []
    monolithic_names: set[str] = set()
    for path in sorted(kit_dir.glob("*.lean")):
        if not path.is_file() or path.name == "Examples.lean":
            continue
        source = path.read_text(encoding="utf-8")
        imports = parse_lean_imports(source)
        mod_name = f"GoldbachCircleToolkit.{path.stem}"
        has_full = "Mathlib" in imports
        if has_full:
            monolithic_names.add(mod_name)
        line_count = source.count("\n") + int(bool(source and not source.endswith("\n")))
        local_deps = [imp for imp in imports if imp.startswith("GoldbachCircleToolkit.")]
        modules.append(
            {
                "id": path.stem,
                "module": mod_name,
                "path": path.relative_to(root).as_posix(),
                "lines": line_count,
                "imports": imports,
                "local_deps": local_deps,
                "has_full_mathlib": has_full,
            }
        )

    candidates: list[dict[str, Any]] = []
    for row in modules:
        if not row["has_full_mathlib"]:
            continue
        mono_deps = [dep for dep in row["local_deps"] if dep in monolithic_names]
        candidates.append(
            {
                "id": row["id"],
                "path": row["path"],
                "lines": row["lines"],
                "local_dep_count": len(row["local_deps"]),
                "monolithic_local_deps": mono_deps,
            }
        )

    # Easiest to narrow first: no monolithic local deps, fewest local deps, smallest LOC.
    candidates.sort(key=lambda c: (len(c["monolithic_local_deps"]), c["local_dep_count"], c["lines"], c["id"]))
    total = len(modules)
    mono_count = len(candidates)
    return {
        "total_modules": total,
        "monolithic_mathlib_count": mono_count,
        "targeted_count": total - mono_count,
        "monolithic_ratio": round(mono_count / total, 4) if total else 0.0,
        "candidates": candidates,
    }


def parse_min_imports_output(output: str) -> list[str]:
    """Extract sorted, deduplicated non-core imports from Lean `#min_imports` output."""
    found: list[str] = []
    seen: set[str] = set()
    for line in output.splitlines():
        m = _IMPORT_LINE_RE.match(line)
        if not m:
            continue
        mod = m.group(1)
        if any(mod == p or mod.startswith(p + ".") for p in _SKIP_MIN_IMPORT_PREFIXES):
            continue
        if mod not in seen:
            seen.add(mod)
            found.append(mod)
    return sorted(found)


def replace_import_header(source: str, new_imports: list[str]) -> str:
    """Replace the top-level `import` block in `source`, preserving header comments and body."""
    if not new_imports:
        raise ValueError("new_imports must be non-empty")
    stripped_lines = strip_lean_comments_and_strings(source).splitlines()
    raw_lines = source.splitlines(keepends=True)

    first_import: int | None = None
    last_import: int | None = None
    for idx, stripped in enumerate(stripped_lines):
        tokens = stripped.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] == "import":
            if first_import is None:
                first_import = idx
            last_import = idx
        else:
            break

    if first_import is None or last_import is None:
        raise ValueError("source does not contain a top-level import block")

    new_block = [f"import {mod}\n" for mod in new_imports]
    return "".join(raw_lines[:first_import] + new_block + raw_lines[last_import + 1 :])


def _run_lean(
    lean_cmd: list[str],
    lean_file: Path,
    cwd: Path,
    timeout: int,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [*lean_cmd, str(lean_file)],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def _sync_catalog_shard(root: Path, target: Path, new_imports: list[str]) -> Path | None:
    """Update matching `docs/catalog.d/<Stem>.json` shard's `imports` if present."""
    shard = root / "docs" / "catalog.d" / f"{target.stem}.json"
    if not shard.is_file():
        return None
    obj = json.loads(shard.read_text(encoding="utf-8"))
    if isinstance(obj, dict) and obj.get("kind") == "lean":
        obj["imports"] = new_imports
        shard.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        return shard
    return None


def narrow_file(
    target: Path,
    *,
    root: Path = REPO_ROOT,
    lean_cmd: list[str] | None = None,
    apply: bool = False,
    update_catalog: bool = False,
    timeout: int = 180,
) -> dict[str, Any]:
    """Probe `#min_imports` on `target`, verify the narrowed copy compiles, and optionally apply."""
    target = target.resolve()
    root = root.resolve()
    lean_dir = root / "lean"
    cwd = lean_dir if lean_dir.is_dir() else target.parent
    cmd = lean_cmd if lean_cmd is not None else ["lake", "env", "lean"]

    original = target.read_text(encoding="utf-8")
    old_imports = parse_lean_imports(original)
    if "Mathlib" not in old_imports:
        return {"path": str(target), "status": "SKIP_ALREADY_TARGETED", "old_imports": old_imports}

    with tempfile.TemporaryDirectory(prefix="flk_narrow_") as td:
        tmp_dir = Path(td)
        probe_path = tmp_dir / target.name
        probe_src = original.rstrip("\n") + "\n\n#min_imports\n"
        probe_path.write_text(probe_src, encoding="utf-8", newline="\n")
        probe = _run_lean(cmd, probe_path, cwd=cwd, timeout=timeout)
        combined = (probe.stdout or "") + "\n" + (probe.stderr or "")
        new_imports = parse_min_imports_output(combined)
        if probe.returncode != 0 or not new_imports or "Mathlib" in new_imports:
            return {
                "path": str(target),
                "status": "PROBE_FAILED",
                "returncode": probe.returncode,
                "parsed_imports": new_imports,
                "stderr_tail": combined.strip().splitlines()[-8:],
            }

        # Preserve any local GoldbachCircleToolkit imports that were already present
        # plus the minimal Mathlib.* imports discovered by `#min_imports`.
        local_kept = [imp for imp in old_imports if imp.startswith("GoldbachCircleToolkit.") and imp not in new_imports]
        final_imports = sorted(set(new_imports) | set(local_kept))
        candidate_src = replace_import_header(original, final_imports)

        verify_path = tmp_dir / f"Verify_{target.name}"
        verify_path.write_text(candidate_src, encoding="utf-8", newline="\n")
        verify = _run_lean(cmd, verify_path, cwd=cwd, timeout=timeout)
        if verify.returncode != 0:
            v_err = ((verify.stdout or "") + "\n" + (verify.stderr or "")).strip().splitlines()[-8:]
            return {
                "path": str(target),
                "status": "VERIFY_FAILED",
                "returncode": verify.returncode,
                "candidate_imports": final_imports,
                "stderr_tail": v_err,
            }

    diff_text = "".join(
        difflib.unified_diff(
            original.splitlines(keepends=True),
            candidate_src.splitlines(keepends=True),
            fromfile=f"a/{target.name}",
            tofile=f"b/{target.name}",
            n=1,
        )
    )
    updated_shard: str | None = None
    if apply:
        target.write_text(candidate_src, encoding="utf-8", newline="\n")
        if update_catalog:
            shard = _sync_catalog_shard(root, target, final_imports)
            if shard is not None:
                updated_shard = shard.relative_to(root).as_posix()

    return {
        "path": str(target),
        "status": "APPLIED" if apply else "VERIFIED_DRY_RUN",
        "old_imports": old_imports,
        "new_imports": final_imports,
        "updated_catalog_shard": updated_shard,
        "diff": diff_text,
    }


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(description="Audit and narrow monolithic `import Mathlib` headers.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_audit = sub.add_parser("audit", help="Offline audit of monolithic `import Mathlib` usage in Tier 1")
    p_audit.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root (default: this repo)")
    p_audit.add_argument("--top", type=int, default=20, help="Number of top candidates to display (default: 20)")
    p_audit.add_argument("--json", action="store_true", help="Emit machine-readable JSON")

    p_narrow = sub.add_parser("narrow", help="Probe `#min_imports` and verify narrowed imports for file(s)")
    p_narrow.add_argument("files", nargs="+", type=Path, help="Target .lean file(s) to narrow")
    p_narrow.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root (default: this repo)")
    p_narrow.add_argument("--apply", action="store_true", help="Write verified narrowed imports back to disk")
    p_narrow.add_argument(
        "--update-catalog",
        action="store_true",
        help="With --apply, also sync matching docs/catalog.d/<Id>.json imports",
    )
    p_narrow.add_argument("--timeout", type=int, default=180, help="Per-invocation Lean timeout seconds (default: 180)")
    p_narrow.add_argument("--json", action="store_true", help="Emit machine-readable JSON")

    args = parser.parse_args(argv)
    if args.command == "audit":
        report = audit_tier1_imports(args.root)
        if args.json:
            print(json.dumps(report, indent=2, ensure_ascii=False))
            return 0
        pct = report["monolithic_ratio"] * 100.0
        print(
            f"Tier-1 Mathlib import audit: {report['monolithic_mathlib_count']}/{report['total_modules']} "
            f"({pct:.1f}%) use monolithic `import Mathlib` ({report['targeted_count']} targeted)."
        )
        top_n = max(0, args.top)
        if top_n and report["candidates"]:
            print(f"Top {min(top_n, len(report['candidates']))} easiest narrowing candidates:")
            for row in report["candidates"][:top_n]:
                print(
                    f"  {row['lines']:4d} lines | local_deps={row['local_dep_count']} "
                    f"(mono={len(row['monolithic_local_deps'])}) | {row['path']}"
                )
        return 0

    results = [
        narrow_file(
            f,
            root=args.root,
            apply=args.apply,
            update_catalog=args.update_catalog,
            timeout=args.timeout,
        )
        for f in args.files
    ]
    failed = any(r["status"] in ("PROBE_FAILED", "VERIFY_FAILED") for r in results)
    if args.json:
        print(json.dumps(results, indent=2, ensure_ascii=False))
    else:
        for r in results:
            print(f"[{r['status']}] {r['path']}")
            if r.get("diff"):
                print(r["diff"].rstrip())
            if r.get("stderr_tail"):
                for line in r["stderr_tail"]:
                    print(f"  | {line}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
