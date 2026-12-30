import Lib.General.LinearAlgebra.MinorProducts

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent ℂ y) (hS : span ℂ S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent ℂ (Sum.elim y z) ∧
      finrank ℂ V = n + n' := by sorry

end Basis

section Gram

variable {W H S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S] [DecidableEq S]

lemma det_gram_comp (u : W →ₗ[ℂ] H) (x : S → W) (h_card : finrank ℂ W = card S) :
    (gram ℂ (u ∘ x)).det = u.normDet ^ 2 * (gram ℂ x).det := by sorry

lemma norm_det_mul_det_gram_mul_det_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {φ : S → H} {u u' : Matrix S S ℂ}
    (h_inner : ∀ a b : S, ‖ι ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ‖ ≤ 1) :
    ‖ι (starRingEnd ℂ u'.det)‖ * ‖ι (gram ℂ φ).det‖ * ‖ι u.det‖ ≤ 1 := by sorry

end Gram

section FormGram

variable {I S : Type} [Fintype I] {G : Matrix I I ℂ}

noncomputable def formGram (G : Matrix I I ℂ) (v : S → I → ℂ) : Matrix S S ℂ :=
  of fun i k ↦ star (v i) ⬝ᵥ G *ᵥ v k

lemma posSemidef_formGram [Fintype S] (hG : G.PosSemidef) (v : S → I → ℂ) :
    (formGram G v).PosSemidef := by sorry

lemma norm_det_formGram_le (hG : G.PosSemidef) {n : ℕ} {v : Fin n → I → ℂ} {h : ℝ}
    (hv : ∀ i : Fin n, (star (v i) ⬝ᵥ G *ᵥ v i).re ≤ exp h) :
    ‖(formGram G v).det‖ ≤ exp (n * h) := by sorry

lemma norm_det_pairing_sq_le [Fintype S] [DecidableEq S] (hG : G.PosSemidef) (v w : S → I → ℂ) :
    ‖(of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det‖ ^ 2 ≤
      ‖(formGram G v).det‖ * ‖(formGram G w).det‖ := by sorry

end FormGram

end New
