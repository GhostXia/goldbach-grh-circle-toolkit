import GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit

/-!
# Worked examples for `GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit`

Concrete instantiations of the uniform prime-index Chebyshev quotient laws
(`W_p(y) = T_p(y) / y`) at `p = 3, 5, 7`, followed by `#print axioms` for all
14 main public theorems of the kit.
-/

namespace GoldbachCircleToolkitExamples.ChebyshevPolyPrimeLawKitDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw

/-- `3` is prime in `ChebyshevPolyPrimeLaw.IsPrime`. -/
private theorem isPrime_3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact Or.inr rfl

/-- `5` is prime in `ChebyshevPolyPrimeLaw.IsPrime`. -/
private theorem isPrime_5 : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

/-- `7` is prime in `ChebyshevPolyPrimeLaw.IsPrime`. -/
private theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

/-- For `p = 7`, every prime `q ≠ 7` dividing `W_7(y)` satisfies `q ≡ ±1 (mod 28)`. -/
theorem chebyshevPolyPrimeLawKitDemo {q : Nat} (hq : IsPrime q) (hqp : q ≠ 7)
    {y : Int} (hqW : (q : Int) ∣ chebW 7 y) :
    q % 28 = 1 ∨ q % 28 = 27 :=
  chebW_prime_factor_mod4p isPrime_7 (by decide) hq hqp hqW

/-- For `p = 5` and any even `y`, `W_5(y)` is never a perfect square. -/
theorem demo_W5_even_not_square {y u : Int} (hy : y % 2 = 0) :
    chebW 5 y ≠ u ^ 2 :=
  chebW_even_not_square_of_mod8_35 isPrime_5 (by decide) hy u

/-- For `p = 3` and `3 ∣ y`, `W_3(y)` is never powerful. -/
theorem demo_W3_not_powerful_of_dvd3 {y : Int} (h3 : (3 : Int) ∣ y) :
    ¬ Powerful (chebW 3 y) :=
  chebW_not_powerful_of_p_dvd isPrime_3 (by decide) h3

/-- For `p = 7`, if `W_7(y) = u^2 * v^3` with `v > 0` and `7 ∤ y`, then `v ≡ 1 (mod 56)`. -/
theorem demo_W7_cube_kernel_mod56 {y u v : Int} (hv : 0 < v) (h7 : ¬ (7 : Int) ∣ y)
    (heq : chebW 7 y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % 56 = 1 ∧ (v = 1 ∨ 57 ≤ v) :=
  chebW_cube_kernel_mod8p_of_mod8_17 isPrime_7 (by decide) (Or.inr rfl) hv h7 heq

#print axioms chebW_mod8_of_mod8_17
#print axioms chebW_even_mod8_of_mod8_35
#print axioms chebW_even_not_square_of_mod8_35
#print axioms chebW_mod_p
#print axioms chebW_p_dvd_iff
#print axioms chebW_exact_vp_one
#print axioms chebW_gcd_y
#print axioms chebW_not_square_of_p_dvd
#print axioms chebW_not_cube_of_p_dvd
#print axioms chebW_not_powerful_of_p_dvd
#print axioms chebW_prime_factor_mod4p
#print axioms chebW_cube_kernel_prime_law
#print axioms chebW_cube_kernel_mod8p_of_mod8_17
#print axioms chebW_even_cube_kernel_lower_bound_of_mod8_35

end GoldbachCircleToolkitExamples.ChebyshevPolyPrimeLawKitDemo
