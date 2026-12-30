import Lib.General.NumberTheory.PadicLimitsValuation

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing IntermediateField Module Polynomial

variable {ℓ : ℕ} [ThePrime ℓ]

lemma norm_pow_natDegree_minpoly_le {x : PadicAlgCl ℓ} (hx : ‖x‖ < 1) :
    ‖x‖ ^ (minpoly ℚ_[ℓ] x).natDegree ≤ ‖(ℓ : PadicAlgCl ℓ)‖ := by sorry

lemma addVal_ell_le_finrank (O : CoeffRing ℓ) (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] (hK : ∀ x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)), x ∈ K) :
    addVal O (ℓ : ↑O) ≤ finrank ℚ_[ℓ] K := by sorry

lemma natDegree_minpoly_le_of_pow_eq_one {k : ℕ} [NeZero k] {ζ : PadicAlgCl ℓ}
    (hζ : ζ ^ (ℓ ^ k - 1) = 1) : (minpoly ℚ_[ℓ] ζ).natDegree ≤ k := by sorry

lemma le_card_residueField_of_isPrimitiveRoot {O : CoeffRing ℓ} {m : ℕ} (hm : ¬ℓ ∣ m) {ζ : ↑O}
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl ℓ) m) : m ≤ Nat.card (ResidueField O) := by sorry

variable (ℓ) in

lemma exists_mul_add_one_lt_pow_sub_one (a : ℕ) : ∃ k : ℕ, 0 < k ∧ a * k + 1 < ℓ ^ k - 1 := by sorry

variable (ℓ) in

lemma frequently_lt_card_residueField (c : ℕ) :
    ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
      c * addVal O (ℓ : ↑O) + 1 < Nat.card (ResidueField O) := by sorry

end New.Selmer
