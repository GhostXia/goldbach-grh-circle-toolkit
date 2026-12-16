# ChebyshevPolyPrimeLawKit

## Summary

`GoldbachCircleToolkit.ChebyshevPolyPrimeLaw` provides a self-contained, zero-dependency Lean 4.36.0 library for the arithmetic of prime-index Chebyshev polynomials of the first kind `T_p(y)` and their integer quotients `W_p(y) = T_p(y) / y` (defined by integer recurrences without division). The namespace is `GoldbachCircleToolkit.ChebyshevPolyPrimeLaw`. All theorems are unconditional and use standard kernel axioms only (`[propext, Classical.choice, Quot.sound]`).

1. **Uniform prime-factor law (`chebW_prime_factor_mod4p`)**:
   - For every odd prime `p` and every prime `q ≠ p`, if `q ∣ W_p(y)` then `q ≡ ±1 (mod 4p)`.
   - Proved via self-contained Frobenius / binomial / exact-order-`4p` arithmetic in the quadratic quotient ring `(ℤ/qℤ)[W]/(W^2 - d)` without external Mathlib dependencies.
2. **Exact `p`-adic valuation and `p ∣ y` exclusions**:
   - `chebW_mod_p`, `chebW_p_dvd_iff`, `chebW_exact_vp_one`, `chebW_gcd_y`: `p ∣ W_p(y) ↔ p ∣ y`, and when `p ∣ y`, `p ∣ W_p(y)` while `p^2 ∤ W_p(y)`.
   - `chebW_not_square_of_p_dvd`, `chebW_not_cube_of_p_dvd`, `chebW_not_powerful_of_p_dvd`.
3. **Mod-8 dichotomy and even-`y` non-square theorem**:
   - `chebW_mod8_of_mod8_17`: for `p ≡ 1, 7 (mod 8)`, `W_p(y) ≡ 1 (mod 8)` for all `y`.
   - `chebW_even_mod8_of_mod8_35` and `chebW_even_not_square_of_mod8_35`: for `p ≡ 3, 5 (mod 8)` and even `y`, `W_p(y) ≡ 5 (mod 8)` and hence `W_p(y) ≠ u^2`.
4. **Cube-kernel locks (`W_p(y) = u^2 v^3`, `v > 0`, `p ∤ y`)**:
   - `chebW_cube_kernel_prime_law`, `chebW_cube_kernel_mod8p_of_mod8_17` (`v ≡ 1 (mod 8p)`), and `chebW_even_cube_kernel_lower_bound_of_mod8_35` (`v ≡ 5 (mod 8)`, `v ≥ 4p - 1`).

## Origin and Authorship

- **Author**: `@GhostXia` (adapted from our own repository [`GhostXia/GX-Math`](https://github.com/GhostXia/GX-Math), Entry 061 `erdos-364/lean/pure/ChebyshevWpPrimeLaw.lean`, commit `6e55b17ecea365fc614e26fb7ff56d956dd3e55f`, into the `GoldbachCircleToolkit.ChebyshevPolyPrimeLaw` namespace). The source repository carried no separate LICENSE file at the time of adaptation; this contribution is released under the toolkit's Apache-2.0 license.
- **License**: Apache-2.0.
- **AI / Harness Disclosure**: Initial formalization and packaging used AI assistance (Antigravity / Gemini + Lean 4.36.0 kernel verification). The worked-example build restoration, library audit, and PR preparation used DeepSeek Harness 0.2.2-rc.5 (desktop profile; session model route `gpt-6.2-sol`, described by the harness as `deepseek-flash`). No proof bodies were copied from third-party repositories; zero `sorry`, `admit`, `axiom`, `native_decide`, or global `@[simp]` attributes.
- **Human Review**: `@GhostXia` selected the submission scope and authorized this upstream contribution. Independent maintainer review remains required.

## Relation to Nearest Kits

- Existing `ChebyshevThetaKit`, `ChebyshevKernelSieveKit`, `ChebyshevOperatorKit`, and `ExplicitChebyshevMertensKit` concern analytic Chebyshev prime-counting functions `θ(x)` / `ψ(x)`. `ChebyshevPolyPrimeLawKit` instead formalizes the algebraic/Diophantine prime-factor arithmetic of Chebyshev polynomials `T_p(y)` and `W_p(y)` (applicable to Pell orbits, Lucas-sequence powers, and Diophantine equations), with zero overlap.
