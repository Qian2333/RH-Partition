import Lib.General.NumberTheory.GaussValuation

noncomputable section

namespace New

open Finset IsDiscreteValuationRing

open scoped NNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

def CoeffRing.toIntQpBar (O : CoeffRing ℓ) : O.val →+* intQpBar ℓ :=
  (Subalgebra.val O.val).toRingHom.codRestrict (intQpBar ℓ)
    fun x : O.val ↦ CoeffRing.norm_le_one x

@[simp] lemma CoeffRing.coe_toIntQpBar {O : CoeffRing ℓ} (x : O.val) :
    (O.toIntQpBar x).val = x.val := by sorry

lemma CoeffRing.toIntQpBar_comp_inclusion {O O' : CoeffRing ℓ} (hO : O ≤ O') :
    O'.toIntQpBar.comp (Subalgebra.inclusion hO).toRingHom = O.toIntQpBar := by sorry

lemma CoeffRing.dvd_iff_ellVal_le {O : CoeffRing ℓ} {x y : O.val} :
    x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by sorry

lemma CoeffRing.dvd_of_toIntQpBar_dvd (O : CoeffRing ℓ) (z z' : O.val)
    (h_dvd : O.toIntQpBar z ∣ O.toIntQpBar z') : z ∣ z' := by sorry

lemma CoeffRing.normLength_addVal_eval₂ {O O' : CoeffRing ℓ} (hO : O ≤ O') {σ : Type}
    (P : MvPolynomial σ O.val) (x : σ → O'.val) :
    O'.normLength (addVal O'.val (P.eval₂ (Subalgebra.inclusion hO).toRingHom x)) =
      ellVal (MvPolynomial.eval (fun j : σ ↦ O'.toIntQpBar (x j)) (P.map O.toIntQpBar)).val := by sorry

lemma CoeffRing.eventually_exists_toIntQpBar_eq {σ : Type} [Finite σ] (x : σ → intQpBar ℓ) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ x' : σ → O.val, ∀ j : σ, O.toIntQpBar (x' j) = x j := by sorry

namespace Selmer

lemma pow_dvd_geom_sum {O : Type*} [CommRing O] (f : O →+* intQpBar ℓ)
    (hf : ∀ z z' : O, f z ∣ f z' → z ∣ z') {r : ℚ≥0} {M N : ℕ} (hr : r ≤ 1)
    (hMN : (M : ℚ≥0) ≤ N * r) {α : O} (hα : (r : ℝ≥0) ≤ ellVal (f (α - 1)).val) :
    (ℓ ^ M : O) ∣ ∑ i ∈ range (ℓ ^ N), α ^ i := by sorry

end Selmer

end New

end
