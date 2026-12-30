import Lib.Adelic.Landherr
import Lib.Weil.MixedModel.ThetaInvariance

namespace New.Space

open Function Matrix G

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {σ : ℂ →+* ℂ} [RingHomIsometric σ] (D : CoordChange E σ s₁ s) {W V : Space E n s}
  (V₁ : Space E n₁ s₁)

lemma _root_.New.CoordChange.exists_theta_omega_map [RingHomInvPair σ σ] (V : Space E n s)
    (g : G E s) (hΓ : ∀ x : n → 𝔸 E, D.φ x ∈ V₁.ratVectors → g • x ∈ V.ratVectors) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : 𝒮 V₁, V₁.θ f = c * σ (V.θ (V.ω g (D.map f))) := by sorry

lemma exists_mapsTo_ratVectors : ∃ g : G E s, ∀ γ ∈ V.ratVectors, g • γ ∈ W.ratVectors := by sorry

private lemma _root_.Matrix.mulVec_col_apply_eq_mul_apply {R m n o : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (M : Matrix m n R) (N : Matrix n o R) (i : o) (j : m) :
    (M *ᵥ N.col i) j = (M * N) j i := by sorry

lemma theta_omega_eq_of_mapsTo_ratVectors {g : G E s}
    (h_maps : ∀ γ ∈ (signedSpace E s).ratVectors, g • γ ∈ V.ratVectors) (f : 𝒮 V) :
    V.θ (V.ω g f) = (exists_isThetaFunctional_signedSpace (E := E) (s := s)).choose f := by sorry

lemma theta_omega_rho_vacElem_eq_prod_lineTheta {g : G E s}
    (h_maps : ∀ γ ∈ (signedSpace E s).ratVectors, g • γ ∈ V.ratVectors) (x : n → 𝔸 E) :
    V.θ (V.ω g (V.ϱ x V.vacElem)) = ∏ i : n, lineTheta (s i) (x i) := by sorry

lemma theta_eq_theta_omega {W V : Space E n s} {g : G E s}
    (h_rat : ∀ y ∈ W.ratVectors, g • y ∈ V.ratVectors) (f : 𝒮 V) : W.θ f = V.θ (V.ω g f) := by sorry

lemma theta_move (V : Space E n s) (γ : G E s) (f : 𝒮 V) :
    (V.move γ).θ f = V.θ (V.ω γ f) := by sorry

lemma vacElem_apply_eq_prod_lineTheta
    (h : ∀ y : n → E, V.vecAtPoint y = (signedSpace E s).vecAtPoint y) (x : n → 𝔸 E) :
    V.vacElem x = ∏ i : n, lineTheta (s i) (x i) := by sorry

lemma theta_boxProd [DecidableEq n₂] {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V₁ : Space E n₁ s₁}
    {V₂ : Space E n₂ s₂} (h_blocks : V.x.val.submatrix e e = fromBlocks V₁.x 0 0 V₂.x)
    (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) : V.θ (V.boxProd hs f₁ f₂) = V₁.θ f₁ * V₂.θ f₂ := by sorry

end New.Space
