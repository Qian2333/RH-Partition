import Lib.Base

open Complex DirichletCharacter CharZero Nat.Prime

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in

lemma New.prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by sorry

lemma New.exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ := by sorry

lemma New.gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by sorry

lemma New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero (s : ℂ) (h_re : s.re ≠ 0)
    (h_ne_one : s ≠ 1) (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by sorry

