import Lib.DiscreteSeries.Haar.GramCoordinates

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

instance : (volume (α := U J)).IsMulRightInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ι", "inst._@.Lib.DiscreteSeries.Haar.GramPolar.3932757768._hygCtx._hyg.4", "inst._@.Lib.DiscreteSeries.Haar.GramPolar.3932757768._hygCtx._hyg.10", "J", "inst._@.Lib.DiscreteSeries.Haar.GramPolar.3932757768._hygCtx._hyg.22"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem IsHermitianInvolution.norm_det : ‖J.det‖ = 1 := by sorry

theorem measurePreserving_U_mul (g : U J) :
    MeasurePreserving fun y : Matrix ι n ℂ ↦ (g : Matrix ι ι ℂ) * y := by sorry

omit [Fintype n] [IsHermitianInvolution J] in
theorem gramCoords_U_mul (g : U J) (Y : Matrix ι n ℂ) :
    gramCoords J ((g : Matrix ι ι ℂ) * Y) = gramCoords J Y := by sorry

theorem ae_isUnit_add_one : ∀ᵐ g : U J, IsUnit ((g : Matrix ι ι ℂ) + 1) := by sorry

variable (J) in

structure IsGramSection (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ) : Prop where

  isOpen : IsOpen V

  measurable : Measurable σ

  differentiableAt {t : Matrix ι ι ℝ} : t ∈ V → DifferentiableAt ℝ σ t

  gramCoords_eq {t : Matrix ι ι ℝ} : t ∈ V → gramCoords J (σ t) = t

  isUnit {t : Matrix ι ι ℝ} : t ∈ V → IsUnit (σ t)

variable (J) in

theorem exists_isGramSection :
    ∃ (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ),
      IsGramSection J V σ ∧
      gramCoords J (1 : Matrix ι ι ℂ) ∈ V ∧
      σ (gramCoords J (1 : Matrix ι ι ℂ)) = 1 := by sorry

namespace IsGramSection

variable {V S : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ → Matrix ι ι ℂ}

omit [IsHermitianInvolution J] in

theorem skewCoords_fderiv_gram (hσ : IsGramSection J V σ) {t : Matrix ι ι ℝ} (ht : t ∈ V)
    (v : Matrix ι ι ℝ) :
    skewCoords (I • ((σ t)ᴴ * J * fderiv ℝ σ t v + (fderiv ℝ σ t v)ᴴ * J * σ t)) = v := by sorry

omit [IsHermitianInvolution J] in

theorem mono (hσ : IsGramSection J V σ) (hS : IsOpen S) (hSV : S ⊆ V) : IsGramSection J S σ := by sorry

omit [IsHermitianInvolution J] in

theorem abs_det_skewAddHerm_mulLeft_comp (P : Matrix ι ι ℂ)
    (D : Matrix ι ι ℝ × Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ) :
    |(skewAddHerm.symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P ∘ₗ D).det| =
      ‖P.det‖ ^ (2 * card ι) * |(skewAddHerm.symm.toLinearMap ∘ₗ D).det| := by sorry

theorem abs_det_skewAddHerm_symm_comp (hσ : IsGramSection J V σ) {t y : Matrix ι ι ℝ}
    (ht : t ∈ V) (hy : (cayleyDenom J y).det ≠ 0)
    {T : Matrix ι ι ℝ × Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ}
    (hT : ∀ p : Matrix ι ι ℝ × Matrix ι ι ℝ, T p =
      (σ t)ᴴ * logDerivU (cayleyChart J) y p.2 * σ t + (σ t)ᴴ * J * fderiv ℝ σ t p.1) :
    |(skewAddHerm.symm.toLinearMap ∘ₗ T).det| =
      ‖(σ t).det‖ ^ (2 * card ι) * cayleyDensity J y := by sorry

theorem exists_hasFDerivAt_cayleyChart_mul (hσ : IsGramSection J V σ) {t y : Matrix ι ι ℝ}
    (ht : t ∈ V) (hy : (cayleyDenom J y).det ≠ 0) :
    ∃ D : (Matrix ι ι ℝ × Matrix ι ι ℝ) →L[ℝ] Matrix ι ι ℂ,
      HasFDerivAt
        (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) D
        (t, y) ∧
      |(skewAddHerm.symm.toLinearMap ∘ₗ D.toLinearMap).det| = cayleyDensity J y := by sorry

theorem exists_mul_eq (hσ : IsGramSection J V σ) {Y : Matrix ι ι ℂ} (hY : gramCoords J Y ∈ V) :
    ∃ γ : U J, (γ : Matrix ι ι ℂ) * σ (gramCoords J Y) = Y := by sorry

theorem ae_isUnit_add (hσ : IsGramSection J V σ) :
    ∀ᵐ Y : Matrix ι ι ℂ, gramCoords J Y ∈ V → IsUnit (Y + σ (gramCoords J Y)) := by sorry

theorem injOn_cayleyChart_mul (hσ : IsGramSection J V σ) :
    (V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0}).InjOn
      fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1 := by sorry

theorem preimage_gramCoords_ae_eq_image (hσ : IsGramSection J V σ) :
    gramCoords J ⁻¹' V =ᵐ[volume]
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) ''
        (V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0}) := by sorry

theorem lintegral_eq_cayleyChart_mul (hσ : IsGramSection J V σ) {K : Matrix ι ι ℂ → ℝ≥0∞}
    (hK : Measurable K) :
    ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      (2 ^ card ι)⁻¹ * ∫⁻ p : Matrix ι ι ℝ × Matrix ι ι ℝ in
          V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0},
        ENNReal.ofReal (cayleyDensity J p.2) * K ((cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) := by sorry

theorem lintegral_eq (hσ : IsGramSection J V σ) {K : Matrix ι ι ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
        ∫⁻ t : Matrix ι ι ℝ in V, ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by sorry

end IsGramSection

end New

end
