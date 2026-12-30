import Lib.Adelic.Adeles.AdditiveCharacter

namespace New

open MeasureTheory Measure Complex

variable (E : Type*) {ι : Type*} [Field E] [CMType E]

noncomputable def principalAdeleUnits : Subgroup (𝔸 E)ˣ :=
  (Units.map (toAdele (E := E)).toMonoidHom).range

instance : DiscreteTopology (principalAdeleUnits E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.Tower.PrincipalIdeles.1801140761._hygCtx._hyg.4", "inst._@.Lib.SiegelWeil.Tower.PrincipalIdeles.1801140761._hygCtx._hyg.7"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma piUnits_val_apply_ne_zero (a : (ι → ℂ)ˣ) (x : ι) : a.val x ≠ 0 := by sorry

lemma integrable_prod_inv_one_add_log_sq [Fintype ι] :
    Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹) haar := by sorry

end New
