import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Lib.DiscreteSeries.Haar.GramFibre

noncomputable section

namespace New.RealPlace

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator

variable {𝔰 : Shape} {n : Type} [Fintype n] [DecidableEq n]

theorem conjTranspose_definiteCols_mul_self : 𝔰.definiteColsᴴ * 𝔰.definiteCols = 1 := by sorry

theorem J₁_mul_definiteCols : 𝔰.J₁ * 𝔰.definiteCols = 𝔰.definiteCols := by sorry

theorem embedH_mul_definiteCols (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val * 𝔰.definiteCols = 𝔰.definiteCols * h.val.val := by sorry

theorem ae_map_mul_eq {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → 𝔰.G₁}
    {E : Matrix 𝔰.BesselIndex n ℂ} (hf : Measurable f) (h_fix : ∀ x : X, (f x).val.val * E = E) :
    ∀ᵐ g : 𝔰.G₁ ∂μ.map f, g.val.val * E = E := by sorry

theorem leFibreMeasure_definiteCols :
    LeFibreMeasure (volume.map fun x : Matrix 𝔰.κ 𝔰.κ ℂ ↦ 𝔰.definiteCols * x) volume
      (gramCoords 𝔰.J₁) (gramCoords 𝔰.J₁ 𝔰.definiteCols)
      ((ENNReal.ofReal (volU 𝔰.k / 2 ^ 𝔰.k) • volume.map embedH).map
        fun g : 𝔰.G₁ ↦ g.val.val * 𝔰.definiteCols) := by sorry

theorem _root_.New.LeGramFibre.mconv_embedH_le (e : n ⊕ 𝔰.κ ≃ 𝔰.BesselIndex)
    (he : ∀ i : 𝔰.κ, e (Sum.inr i) = 𝔰.indexX₀ i) {m : Measure 𝔰.G₁} [SFinite m]
    (hm : LeGramFibre 𝔰.J₁ (inclMatrix ℂ (e ∘ Sum.inl)) m) :
    m ∗ₘ volume.map embedH ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1)) • volume := by sorry

abbrev _root_.New.Shape.freeCols (𝔰 : Shape) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ 𝔰.κ) ℂ :=
  fromCols 𝔰.isotropicCols 𝔰.definiteCols

theorem conjTranspose_frameCols_mul_self : 𝔰.frameColsᴴ * 𝔰.frameCols = 1 := by sorry

theorem conjTranspose_freeCols_mul_self : 𝔰.freeColsᴴ * 𝔰.freeCols = 1 := by sorry

theorem frameCols_gram_freeCols : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.freeCols = 0 := by sorry

theorem card_frame_add_card_free :
    card (Fin (𝔰.ϱ + 1)) + card (Fin 𝔰.ϱ ⊕ 𝔰.κ) = card 𝔰.BesselIndex := by sorry

theorem unipotentOf_mul_dualCols_add (q : 𝔰.UnipotentParams) (a : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    (unipotentOf q).val.val * (𝔰.dualCols + 𝔰.isotropicCols * a) =
      𝔰.dualCols + 𝔰.isotropicCols * (skewOfReal q.2 + a - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) +
        𝔰.definiteCols * -q.1ᴴ := by sorry

theorem lintegral_eq_unipotent_coords {K : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ → ℝ≥0∞}
    (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin 𝔰.ϱ) ℂ, K (𝔰.dualCols + 𝔰.freeCols * p) =
      (2 ^ 𝔰.ϱ)⁻¹ * ∫⁻ t : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ, ∫⁻ q : 𝔰.UnipotentParams,
        K ((unipotentOf q).val.val *
          (𝔰.dualCols + 𝔰.isotropicCols * ((2⁻¹ : ℂ) • hermOfReal t))) := by sorry

theorem leFibreMeasure_dualCols :
    LeFibreMeasure volume volume
      (fun y : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ ↦ (𝔰.frameColsᴴ * 𝔰.J₁ * y, gramCoords 𝔰.J₁ y))
      (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.dualCols, gramCoords 𝔰.J₁ 𝔰.dualCols)
      ((((2 : ℝ≥0∞) ^ 𝔰.ϱ)⁻¹ • 𝔰.besselHaar₀.map Subtype.val).map
        fun g : 𝔰.G₁ ↦ g.val.val * 𝔰.dualCols) := by sorry

def fixerHaar (𝔰 : Shape) : Measure 𝔰.G₁ := 𝔰.besselHaar₀.map Subtype.val ∗ₘ volume.map embedH

instance : SFinite (fixerHaar 𝔰) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem _root_.New.LeGramFibre.mconv_fixerHaar_le {m : Measure 𝔰.G₁} [SFinite m]
    (hm : LeGramFibre 𝔰.J₁ 𝔰.frameCols m) :
    m ∗ₘ fixerHaar 𝔰 ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (𝔰.ϱ + 1)) • volume := by sorry

end New.RealPlace

end
