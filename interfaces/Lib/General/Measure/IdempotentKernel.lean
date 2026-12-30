import Lib.Base

open MeasureTheory ENNReal ComplexConjugate

namespace New

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

structure IsBoundedMeasurable (F : Z → X) where

  stronglyMeasurable : StronglyMeasurable F

  bounded : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C

attribute [fun_prop] IsBoundedMeasurable.stronglyMeasurable

instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #[]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma IsBoundedMeasurable.of_continuous [TopologicalSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (h_bound : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C) (h_cont : Continuous F := by fun_prop) :
    IsBoundedMeasurable F := by sorry

lemma IsBoundedMeasurable.comp (hF : IsBoundedMeasurable F) {j : W → Z} (hj : Measurable j) :
    IsBoundedMeasurable fun w : W ↦ F (j w) := by sorry

lemma IsBoundedMeasurable.memLp_top (hF : IsBoundedMeasurable F) : MemLp F ∞ μ := by sorry

lemma IsBoundedMeasurable.integrable_mul_comp {F : Z → ℂ} (hF : IsBoundedMeasurable F) {c : W → ℂ}
    (hc : Integrable c ν) (j : W → Z) (hj : Measurable j := by fun_prop) :
    Integrable (fun a : W ↦ c a * F (j a)) ν := by sorry

lemma sq_lintegral_le {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_sq : ∀ x : Z, h x ^ 2 ≤ f x * g x) :
    lintegral μ h ^ 2 ≤ lintegral μ f * lintegral μ g := by sorry

variable [SFinite μ] [SFinite ν]

lemma _root_.MeasureTheory.MeasurePreserving.integral_integral_comp {Y : Type*}
    [MeasurableSpace Y] [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ y : Y, f y ∂ρ := by sorry

lemma _root_.MeasureTheory.MeasurePreserving.fubini {Y : Type*} [MeasurableSpace Y]
    [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    Integrable (f ∘ T) (ν.prod μ) ∧
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = integral ρ f := by sorry

lemma integrable_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ := by sorry

lemma integral_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν := by sorry

lemma integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z} (hT_map : ∀ k : W, μ.map (T k) = μ)
    {f : W × Z → X} (hf : Integrable f (ν.prod μ)) (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ ∧
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν := by sorry

omit [SFinite μ] [SFinite ν] in

lemma integrable_mul_smul_comp_mul [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X] (j : W → Z)
    {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    Integrable (fun z : W × Z ↦ (k z.1 * α z.2) • F (j z.1 * z.2)) (ν.prod μ) := by sorry

lemma integral_smul_integral_swap [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X]
    [CompleteSpace X] (j : W → Z) {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ := by sorry

lemma integral_smul_integral_eq_integral_conv_smul [Group Z] [MeasurableMul₂ Z]
    [MeasurableInv Z] [μ.IsMulLeftInvariant] [NormedSpace ℂ X] [CompleteSpace X] (j : W → Z)
    {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ := by sorry

lemma integral_conv [Group Z] [MeasurableMul₂ Z] [MeasurableInv Z] [μ.IsMulLeftInvariant]
    [NormedSpace ℂ X] [CompleteSpace X] (j : W → Z) {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ ∧
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ := by sorry

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G] {e : G → ℂ}

structure IsIdempotentKernel (e : G → ℂ) where

  continuous : Continuous e

  integrable : Integrable e

  apply_inv (g : G) : e g⁻¹ = conj (e g)

  apply_one_ne_zero : e 1 ≠ 0

  convolution_eq (x y : G) : ∫ z : G, e z * e ((z * x)⁻¹ * y) = e x⁻¹ / e 1 * e y

lemma IsIdempotentKernel.convolution_self (h : IsIdempotentKernel e) (y : G) :
    ∫ z : G, e z * e (z⁻¹ * y) = e y := by sorry

end New
