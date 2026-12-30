import Lib.General.NumberTheory.PadicLimitsValuation

open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl

namespace New

structure PrimePadicIso : Type where

  prime : Nat.Primes

  iso : ℂ ≃+* PadicAlgCl prime

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ (∀ l : ℕ, 0 ≤ h l) ∧

    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧

    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ h ι.prime) ∧

    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, h l * log l ≤ c

lemma log_product_formula {M : ℕ} {q : ℚ} (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by sorry

namespace HeightLe

lemma mono (hy : HeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : HeightLe c' y' := by sorry

lemma rpow_mul (hy : HeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    HeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by sorry

lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, e l ≤ c) : HeightLe c y := by sorry

lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y := by sorry

lemma inv_const {H : ℂ} (hH : H ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ := by sorry

lemma mul (hy : HeightLe c y) (hy' : HeightLe c' y') : HeightLe (c + c') (y * y') := by sorry

lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by sorry

lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by sorry

lemma norm_algebraMap_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (h_alg : IsAlgebraic ℚ H) {b : ℝ}
    (hb : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp b) :
    ‖algebraMap ℚ F (Algebra.norm ℚ (AdjoinSimple.gen ℚ H))‖ ≤ exp (finrank ℚ ℚ⟮H⟯ * b) := by sorry

lemma nonneg_of_one (h_one : HeightLe c 1) : 0 ≤ c := by sorry

lemma neg_le_of_norm_map_le {z : ℂ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -c ≤ c' := by sorry

end HeightLe

end New
