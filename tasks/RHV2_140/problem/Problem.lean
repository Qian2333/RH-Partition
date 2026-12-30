import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.PadicHodge.PeriodRings.CrystallineRings

noncomputable section

namespace New.Lift

open Period Ideal WittVector SModEq Ainf

variable {p : ℕ} [ThePrime p]

@[simp]
lemma iterate_frobEnd_teichmuller (x : OFlat) (n : ℕ) :
    frobEnd^[n] (teichmuller p x) = teichmuller p x ^ p ^ n := by sorry

lemma pow_p_pow_sub_mem_of_xi_dvd {x y : Ainf} (h_xi_dvd : xi ∣ x - y) (m : ℕ) :
    x ^ p ^ m - y ^ p ^ m ∈ span {↑p, xi} ^ m := by sorry

lemma mu_sq_dvd_smul_mu_sub (g : Gp p) : mu ^ 2 ∣ g • mu - (cyclotomicGp g : ℤ_[p]) • mu := by sorry

end New.Lift

namespace New.Period

section PeriodT

open Amax Algebra algebraMap NeZero

variable {p : ℕ} [ThePrime p]

lemma Amax.exists_sub_mul_frobEnd_eq {u : Amax} (hp_dvd : (p : Amax) ∣ u) (w : Amax) :
    ∃ c : Amax, c - u * frobEnd c = w := by sorry

private lemma frobEnd_eq_smul (x : Amax (p := p)) :
    frobEnd x = ((Multiplicative.ofAdd 1, 1) : FrobGal) • x := by sorry

lemma exists_tPeriod : ∃ t : Amax,
    Associated (mu * p : Amax) t ∧
    frobEnd t = p * t ∧
    ∀ g : Gp p, g • t = (cyclotomicGp g : ℤ_[p]) • t := by sorry

noncomputable def tPeriodAmax : Amax := exists_tPeriod.choose

lemma associated_mu_mul_p_tPeriodAmax : Associated (mu * p : Amax) tPeriodAmax := by sorry

lemma frobEnd_tPeriodAmax : frobEnd tPeriodAmax = p * tPeriodAmax := by sorry

lemma smul_tPeriodAmax (g : Gp p) : g • tPeriodAmax = (cyclotomicGp g : ℤ_[p]) • tPeriodAmax := by sorry

noncomputable def tPeriod : BdRPlus := algebraMap Amax BdRPlus tPeriodAmax

lemma tPeriod_def : tPeriod = algebraMap Amax BdRPlus tPeriodAmax := by sorry

end PeriodT

section BdR

open Ideal MulSemiringAction nonZeroDivisors AdicCompletion IsLocalization Away BdRPlus Amax Algebra
  FormallySmooth IsScalarTower BPlus NeZero IsFractionRing algebraMap

variable {p : ℕ} [ThePrime p]
  {R : Type*} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus] [SMulDistribClass (Gp p) R BPlus]
  {S : Type*} [CommRing S] [SMul R S]

instance : SMulCommClass FrobGal ℚ_[p] Bmax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.2522338193._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance actBdRPlus : MulSemiringAction (Gp p) BdRPlus := by

  apply actionOfHoms _ fun g ↦
    adicMap (toRingHom _ _ g) (by simp [mem_span_singleton, ↓← thetaBPlus_eq_zero_iff])

  · exact DFunLike.ext' (map_ext _ fun x ↦ ext_evalₐ (by simp))
  · exact fun a b ↦ DFunLike.ext' (map_ext _ fun x ↦ ext_evalₐ (by simp [mul_smul]))

instance : SMulDistribClass (Gp p) R BdRPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3210417144._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3210417144._hygCtx._hyg.9", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3210417144._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3210417144._hygCtx._hyg.19", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3210417144._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[instance_reducible]
def BdR : Type := FractionRing BdRPlus
  deriving Field

variable [Algebra R BdRPlus] [Algebra S BdRPlus] [IsScalarTower R S BdRPlus]
  [FaithfulSMul R BdRPlus] in
deriving instance Algebra R, IsScalarTower R S, IsFractionRing BdRPlus, FaithfulSMul R for @BdR p _

instance : CharZero BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3981597788._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance actBdR : MulSemiringAction (Gp p) BdR := mulSemiringAction _ BdRPlus _

instance : SMulDistribClass (Gp p) R BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.76975782._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.76975782._hygCtx._hyg.9", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.76975782._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.76975782._hygCtx._hyg.19", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.76975782._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Algebra Bmax BdR :=
  (Away.lift _ ((coe_eq_zero_iff ..).ne.mpr mu_ne_zero).isUnit).toAlgebra

instance : IsScalarTower R Bmax BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.272757685._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.272757685._hygCtx._hyg.9", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.272757685._hygCtx._hyg.19"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : FaithfulSMul Bmax BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3066938052._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

attribute [local instance] FormallyEtale.of_isSeparable

instance : Algebra (PadicAlgCl p) BdRPlus :=
  (Exists.choose
    (exists_adicCompletionEvalOneₐ_comp_eq (thetaEquiv.symm.toAlgHom.comp (algHom ..))) :
    _ →ₐ[ℚ_[p]] BdRPlus).toAlgebra

instance : IsScalarTower ℤ_[p] (PadicAlgCl p) BdRPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.3861767119._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma BdRPlus.associated_xi_tPeriod : Associated (xi : BdRPlus) tPeriod := by sorry

lemma smul_tPeriod (g : Gp p) : g • tPeriod = (cyclotomicGp g : ℤ_[p]) • tPeriod := by sorry

@[simp]
lemma thetaBdR_algebraMap_padicAlgCl (x : PadicAlgCl p) : thetaBdR x = .coe' x := by sorry

@[simp]
lemma thetaBdR_smul (g : Gp p) (x : BdRPlus) : thetaBdR (g • x) = g • thetaBdR x := by sorry

instance : SMulDistribClass (Gp p) Bmax BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.DeRhamPeriods.1061702550._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma BdR.smul_algebraMap_padicAlgCl (g : Gp p) (x : PadicAlgCl p) : g • (x : BdR) = g x := by sorry

private lemma isUnit_coe_Bmax_of_dvd_mu {a : Ainf} (ha : a ∣ mu) : IsUnit (a : Bmax (p := p)) := by sorry

lemma Bmax.exists_coe_eq_sub (β : BdR (p := p)) :
    ∃ (y : Bmax) (x : BdRPlus), (x : BdR) = y - β := by sorry

lemma Bmax.exists_frobEnd_sub_eq_and_coe_eq (a : Bmax (p := p)) :
    ∃ (y : Bmax) (x : BdRPlus), frobEnd y - y = a ∧ (x : BdR) = y := by sorry

lemma Bmax.fundamental_sequence_surjective (a : Bmax) (β : BdR) :
    ∃ y : Bmax, ∃ x : BdRPlus, frobEnd y - y = a ∧ (x : BdR) = y - β := by sorry

end BdR

end New.Period

end
