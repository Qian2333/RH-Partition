import New.UpperBound.Kernels.JetConjugatesAndBounds

noncomputable section

section WeightsOfParameters

open Finset Fintype

namespace New.Exchange

variable {Φ n : Type} [Fintype Φ] [Fintype n]

lemma abs_hcParameter_le_of_isHCParam {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} {w : Φ} (hβ : ∀ i : n, |l w i| ≤ β) {p : ℕ}
    (hp : p < Fintype.card n) : |hcParameter κ e (Fintype.card n) w p| ≤ β := by sorry

lemma hcParameter_sub_one (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) {N : ℕ} (hN : 0 < N) (w : Φ) :
    hcParameter κ e N w (N - 1) = 2 * e w + 1 - N := by sorry

lemma boxes_le_card_mul_of_isHCParam {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} (hβ : ∀ (w : Φ) (i : n), |l w i| ≤ β) :
    boxes κ (Fintype.card n) ≤ Fintype.card Φ * Fintype.card n * β := by sorry

lemma natAbs_le_of_isHCParam [Nonempty n] {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} {w : Φ} (hβ : ∀ i : n, |l w i| ≤ β) : (e w).natAbs ≤ β := by sorry

lemma exists_eq_add_card_add_sum_Ioc {ι : Type} {v : ι → ℤ} (hv : v.Injective) (S : Finset ι)
    (g : ℤ) (f : ℕ → ℕ) (hg : ∀ i ∈ S, g ≤ v i) :
    ∃ κ : ℕ → ℕ, (∀ k > #S, κ k = f k) ∧
      ∀ i ∈ S, ∃ p < #S, v i + p + 1 = g + (#S + ∑ k ∈ Ioc p #S, κ k : ℕ) := by sorry

lemma exists_isHCParam_of_le {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e : Φ → ℤ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c)
    (he_le : ∀ (w : Φ) (i : n), e w ≤ l w i / 2 + Fintype.card n / 2) :
    ∃ f : Φ → ℕ → ℕ,
      IsHCParam f (fun w : Φ ↦ e w + f w (Fintype.card n)) l ∧
      ∀ w : Φ, ∀ k > Fintype.card n, f w k = κ w k := by sorry

lemma exists_isHCParam_of_hasGap {s : n → ℤˣ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c) :
    ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), IsHCParam κ e l := by sorry

end New.Exchange

end WeightsOfParameters

end
