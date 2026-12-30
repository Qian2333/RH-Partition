import Lib.Adelic.Hecke.Basic

section HaarUnique

open MeasureTheory

lemma New.addHaar_eq_of_integral_eq_one {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {f : G → ℝ} (hν : ∫ x : G, f x ∂ν = 1) (hμ : ∫ x : G, f x ∂μ = 1) :
    μ = ν := by sorry

end HaarUnique

section SubgroupIntegral

open MeasureTheory AddSubgroup Set

namespace New

variable {V X : Type*} [AddCommGroup V] [MeasurableSpace V] {ν : Measure V} [ν.IsAddLeftInvariant]
  {M L : AddSubgroup V} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [BorelSpace V]

lemma setIntegral_add_left_eq_self_of_mem (F : V → X) {m : V} (hm : m ∈ M) :
    ∫ x : V in M, F (m + x) ∂ν = ∫ x : V in M, F x ∂ν := by sorry

open scoped Classical in

lemma setIntegral_char (hM : IsOpen (M : Set V)) {χ : V → ℂ}
    (h_add : ∀ x y : V, χ (x + y) = χ x * χ y) :
    ∫ x : V in M, χ x ∂ν = if ∀ x ∈ M, χ x = 1 then (ν.real M : ℂ) else 0 := by sorry

lemma setIntegral_eq_finsum [IsFiniteMeasureOnCompacts ν] [CompleteSpace X] [T2Space V]
    (hM : IsCompact (M : Set V)) (hL : IsOpen (L : Set V)) {F : V → X}
    (hF : ∀ x y : M, -(x : V) + y ∈ L → F y = F x) :
    ∫ x : V in M, F x ∂ν = ν.real (L ∩ M) • ∑ᶠ q : M ⧸ L.addSubgroupOf M, F q.out := by sorry

end New

end SubgroupIntegral

namespace New

open MeasureTheory Real GaussianFourier Finset Fintype

lemma lintegral_ofReal_eq_of_integral_eq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ} {v : ℝ} (hv : ∫ x : β, f x ∂ν = v) (hv_ne : v ≠ 0) (hf : 0 ≤ᵐ[ν] f) :
    ∫⁻ x : β, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal v := by sorry

lemma lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi {b r K : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hK : 0 < K) :
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t)))) =
      ENNReal.ofReal (K * ((1 / r) ^ b * Gamma b)) := by sorry

variable {V : Type} {W : Type} [MeasureSpace V] [MeasureSpace W]
  {q : V → ℝ} {q' : W → ℝ} {a b : ℝ} {ι : Type} [Fintype ι]
  [SigmaFinite (volume : Measure V)] [SFinite (volume : Measure W)]

class HasGaussianIntegral (a : outParam ℝ) (q : outParam (V → ℝ)) : Prop where

  integral_exp_eq {t : ℝ} : 0 < t → ∫ x : V, exp (-t * q x) = (π / t) ^ a

lemma lintegral_inv_add_rpow [h : HasGaussianIntegral a q] {s c : ℝ} (hc : 0 < c) (ha : a < s)
    (hq_nonneg : ∀ x : V, 0 ≤ q x) (hs : 0 < s) (hq : Measurable q := by fun_prop) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by sorry

instance : HasGaussianIntegral (1 / 2) fun x : ℝ ↦ x ^ 2 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #[]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasGaussianIntegral 1 fun z : ℂ ↦ ‖z‖ ^ 2 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #[]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [h : HasGaussianIntegral a q] [h' : HasGaussianIntegral b q'] :
    HasGaussianIntegral (a + b) fun x : V × W ↦ q x.1 + q' x.2 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["V", "W", "inst._@.Lib.General.Measure.HaarNormalisation.708754766._hygCtx._hyg.4", "inst._@.Lib.General.Measure.HaarNormalisation.708754766._hygCtx._hyg.7", "q", "q'", "a", "b", "inst._@.Lib.General.Measure.HaarNormalisation.708754766._hygCtx._hyg.30", "inst._@.Lib.General.Measure.HaarNormalisation.708754766._hygCtx._hyg.37", "h", "h'"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance HasGaussianIntegral.pi [h : HasGaussianIntegral a q] :
    HasGaussianIntegral (a * Fintype.card ι) fun x : ι → V ↦ ∑ i : ι, q (x i) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["V", "inst._@.Lib.General.Measure.HaarNormalisation.373199721._hygCtx._hyg.4", "q", "a", "ι", "inst._@.Lib.General.Measure.HaarNormalisation.373199721._hygCtx._hyg.27", "inst._@.Lib.General.Measure.HaarNormalisation.373199721._hygCtx._hyg.30", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New
