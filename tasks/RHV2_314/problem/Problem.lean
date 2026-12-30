import Lib.Adelic.Reduction.FirstMinimumShortBases

open NumberField Matrix Fintype Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

lemma vecAtPoint_move_mulVec (x : G E s) (γ : U V.J) (b : n → E) :
    (V.move x).vecAtPoint ((γ : Matrix n n E) *ᵥ b) =
      (x⁻¹ * V.ratEmbed γ * x).adeleMatrix *ᵥ (V.move x).vecAtPoint b := by sorry

lemma norm_coordsAt_mulVec_le (x : G E s) (γ : U V.J) (w : InfinitePlace E) (b : n → E) :
    ‖(V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b)‖ ≤
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ * ‖(V.move x).coordsAt w b‖ := by sorry

theorem exists_one_le_pow_mul_prod_norm {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≥ (0 : ℝ), ∀ (x : G E s) (γ : U V.J) (y y' : n → E) (δ : ℝ),
      y ∈ (V.move x).baseLattice → y' ∈ (V.move x).baseLattice →
      ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ →
      (x⁻¹ * V.ratEmbed γ * x).2 ∈ Ω → star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) ≠ 0 →
      1 ≤ (c * δ) ^ Core.numInfPlaces E *
        ∏ w : InfinitePlace E, ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by sorry

end New.Space
