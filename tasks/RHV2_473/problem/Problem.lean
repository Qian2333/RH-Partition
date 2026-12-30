import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Lib.Weil.Periods.Grading

open Matrix MeasureTheory Subgroup

noncomputable section

namespace New

open RealPlace Filling

variable (𝔰 : Shape)

lemma Shape.embedH_mem_besselS (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : embedH h ∈ besselS := by sorry

lemma Shape.embedH_conj_mem_besselU_iff (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (g : 𝔰.G₁) :
    embedH h * g * (embedH h)⁻¹ ∈ besselU ↔ g ∈ besselU := by sorry

def Shape.besselGraph : Subgroup (𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :=
  .ofDiv {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) | (embedH s.2)⁻¹ * s.1 ∈ besselU} ⟨1, by simp⟩
    fun s hs t ht ↦ by

    simpa [mul_assoc] using (𝔰.embedH_conj_mem_besselU_iff t.2 _).2 (mul_mem hs (inv_mem ht))

lemma Shape.mem_besselGraph {𝔰 : Shape} {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} :
    s ∈ 𝔰.besselGraph ↔ (embedH s.2)⁻¹ * s.1 ∈ besselU := by sorry

lemma Shape.mem_besselGraph_iff_mul_inv_mem {𝔰 : Shape} {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} :
    s ∈ 𝔰.besselGraph ↔ s.1 * (embedH s.2)⁻¹ ∈ besselU := by sorry

instance : IsClosed (SetLike.coe 𝔰.besselGraph) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : SecondCountableTopology 𝔰.besselGraph := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simps!]
def Shape.besselGraphChart :
    (𝔰.middleGram (1 : ℂ)).besselU × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ≃ₜ 𝔰.besselGraph where
  toFun q := ⟨(embedH q.2 * q.1.1, q.2), by simp [Shape.mem_besselGraph]⟩
  invFun s := (⟨(embedH s.1.2)⁻¹ * s.1.1, s.2⟩, s.1.2)
  left_inv q := by simp
  right_inv s := by simp

def Shape.besselGraphMeasure : Measure 𝔰.besselGraph :=
  (𝔰.besselHaar.prod volume).map 𝔰.besselGraphChart

instance : 𝔰.besselGraphMeasure.IsOpenPosMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance Shape.besselGraphMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance Shape.besselGraphMeasure_isMulRightInvariant :
    𝔰.besselGraphMeasure.IsMulRightInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance Shape.besselGraphMeasure_isMulLeftInvariant :
    𝔰.besselGraphMeasure.IsMulLeftInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : 𝔰.besselGraphMeasure.IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace DiscreteSeries

variable {𝔰}

seal Finset.sum in

@[simp]
lemma besselGraph_fst_mem_besselS (s : 𝔰.besselGraph) :
    (s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).1 ∈ besselS := by sorry

variable {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] {I : Type*} [Fintype I] [DecidableEq I]
  (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

def besselIntegrand (y : 𝔰.G₁) (s : 𝔰.besselGraph) : EuclideanSpace ℂ I :=
  l.dsCoeffInFrame (x⁻¹ * (s.1.1 * y)) • wave (-simpleRootSum s.1.1) •
    (besselValueRep rep s.1.2⁻¹).1 v

def besselAverage (y : 𝔰.G₁) : EuclideanSpace ℂ I :=
  ∫ s : 𝔰.besselGraph, besselIntegrand l rep x v y s ∂𝔰.besselGraphMeasure

end DiscreteSeries

end New

end
