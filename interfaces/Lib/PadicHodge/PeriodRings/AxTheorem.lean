import Lib.ClassField.Places.ProfiniteGalois
import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Algebra.AdicCompletion

noncomputable section

section CpIntegers

open Ideal WittVector Metric Perfection PadicComplex RingHom Valuation Valued ValuationRing

namespace New.Variety

variable {p : ℕ} [Fact p.Prime]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] [Fact ¬IsUnit (p : R'')]
  (f : R →+* R') (g : R' →+* R'') (x : PreTilt R p)

def tiltMap : PreTilt R p →+* PreTilt R' p := map p (quotientMap _ f (by simp))

lemma coeff_tiltMap {x : PreTilt R p} {n : ℕ} {y : R}
    (hy : y = Perfection.coeff (ModP R p) p n x) :
    f y = Perfection.coeff (ModP R' p) p n (tiltMap f x) := by sorry

lemma tiltMap_id : tiltMap (RingHom.id R) x = x := by sorry

lemma tiltMap_comp : tiltMap (g.comp f) x = tiltMap g (tiltMap f x) := by sorry

lemma wittVector_ringHom_ext_of_teichmuller {b R : Type*} [CommRing b] [CharP b p] [PerfectRing b p]
    [CommRing R] [IsHausdorff (span {(p : R)}) R] {f g : WittVector p b →+* R}
    (h_teichmuller : ∀ x : b, f (WittVector.teichmuller p x) = g (WittVector.teichmuller p x)) :
    f = g := by sorry

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : R')}) R']

@[simp]
lemma untilt_tiltMap : (tiltMap f x).untilt = f x.untilt := by sorry

lemma fontaineTheta_map_tiltMap (x : WittVector p (PreTilt R p)) :
    fontaineTheta R' p (WittVector.map (tiltMap f) x) = f (fontaineTheta R p x) := by sorry

lemma untilt_dvd_iff [IsDomain R] [IsIntegrallyClosed R] {x y : PreTilt R p} :
    x.untilt ∣ y.untilt ↔ x ∣ y := by sorry

lemma untilt_eq_zero_iff [IsDomain R] [IsIntegrallyClosed R] {x : PreTilt R p} :
    x.untilt = 0 ↔ x = 0 := by sorry

lemma untilt_surjective_of_isAbsIntegrallyClosed [h : IsAbsIntegrallyClosed R] :
    (PreTilt.untilt : PreTilt R p → R).Surjective := by sorry

lemma fontaineTheta_surjective_of_isAbsIntegrallyClosed [IsAbsIntegrallyClosed R] :
    (⇑(fontaineTheta R p)).Surjective := by sorry

variable [IsDomain R] [ValuationRing R]

instance : IsDomain (PreTilt R p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.11", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.20", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.63", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.89", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3157222790._hygCtx._hyg.92"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : ValuationRing (PreTilt R p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.11", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.20", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.63", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.89", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3531806608._hygCtx._hyg.92"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Variety

abbrev Gp (p : ℕ) [Fact p.Prime] : Type := Gal(PadicAlgCl p/ℚ_[p])

abbrev OC {p : ℕ} [ThePrime p] : Type := ↥(valRingCp p)

abbrev intQpBar (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (PadicAlgCl.valued p).v.valuationSubring

variable {p : ℕ} [Fact p.Prime] (g : Gp p)

open UniformSpace.Completion Variety IsLocalization

lemma Selmer.valuation_intQpBar_le_iff (x y : PadicAlgCl p) :
    intQpBar p x ≤ intQpBar p y ↔ ‖x‖ ≤ ‖y‖ := by sorry

@[simp]
lemma Selmer.valuation_intQpBar_lt_one_iff {z : PadicAlgCl p} : intQpBar p z < 1 ↔ ‖z‖ < 1 := by sorry

instance : IsIsometricSMul (Gp p) (PadicAlgCl p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3101466037._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : UniformContinuousConstSMul (Gp p) (PadicAlgCl p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.178122048._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsIsometricSMul (Gp p) ℂ_[p] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.1299599556._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma smul_coe_Cp (x : PadicAlgCl p) : g • x = (g x : ℂ_[p]) := by sorry

instance : ContinuousSMul (Gp p) ℂ_[p] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.2517881142._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance completionAction : MulSemiringAction (Gp p) ℂ_[p] :=
  let f (g : Gp p) := mapRingHom (MulSemiringAction.toRingHom ..) (continuous_const_smul g)
  ⟨fun g ↦ (f g).map_one, fun g ↦ (f g).map_mul⟩

@[simp]
lemma norm_smul_Cp (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ := by sorry

instance : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.1024800782._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {p : ℕ} [ThePrime p] (g : Gp p) (x : OC)

instance : MulSemiringAction (Gp p) OC := (IsInvariantSubring.mk (by simp)).toMulSemiringAction

@[simp]
lemma OC.coe_smul : (g • x).val = g • x := by sorry

abbrev cyclotomicGp : Gp p →* ℤ_[p]ˣ := cyclotomicChar (Γ := Gp p) (PadicAlgCl p) p

instance : Fact ¬IsUnit (p : OC) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3102925366._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma OC.exists_dvd_pow {s t : OC} (hs_nonunit : ¬IsUnit s) (ht_ne_zero : t ≠ 0) :
    ∃ n : ℕ, t ∣ s ^ n := by sorry

instance : Away (p : OC) ℂ_[p] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.1307881711._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsAdicComplete (span {(p : OC)}) OC := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.3386471659._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsAbsIntegrallyClosed OC := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.AxTheorem.406459604._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end CpIntegers

section AxTheorem

open Polynomial Finset IsAlgClosed IsPrimitiveRoot IsUltrametricDist Multiset Nat PadicComplex Real
  UniformSpace.Completion IntermediateField InfiniteGalois Padic

namespace New.Period

variable {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] {ζ : F}

lemma norm_pow_sub_one_le_norm_sub_one (hζ_norm : ‖ζ‖ ≤ 1) (a : ℕ) : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ := by sorry

lemma norm_zeta_sub_one_pow {m : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖(p : F)‖ := by sorry

lemma pow_le_norm_aeval {K L : Type*} [Field K] [IsAlgClosed K] [NormedField L] [Algebra K L]
    (f : K[X]) (x : L) {r : ℝ} (hr_nonneg : 0 ≤ r)
    (h_roots_far : ∀ w ∈ f.roots, r ≤ ‖x - algebraMap K L w‖) :
    ‖algebraMap K L f.leadingCoeff‖ * r ^ f.natDegree ≤ ‖aeval x f‖ := by sorry

private def axRadius (ε : ℝ) (k : ℕ) : ℝ := ε / 16 * 2 ^ ((2 * k + 4) / 2 ^ k : ℝ)

private lemma axRadius_zero (ε : ℝ) : axRadius ε 0 = ε := by sorry

private lemma axRadius_succ_pow (ε : ℝ) (k : ℕ) :
    axRadius ε (k + 1) ^ 2 ^ k = (2 ^ (k + 1))⁻¹ * axRadius ε k ^ 2 ^ k := by sorry

private lemma div_le_axRadius {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ε / 16 ≤ axRadius ε k := by sorry

private lemma axRadius_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 ≤ axRadius ε k := by sorry

private lemma inv_le_norm_natCast_padic {n m : ℕ} (hn_pos : 0 < n) (h_le : n ≤ m) :
    (m : ℝ)⁻¹ ≤ ‖(n : ℚ_[p])‖ := by sorry

private lemma axRadius_succ_le_norm_sub_of_mem [DecidableEq (PadicAlgCl p)]
    {J : Subgroup (Gp p)} {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (ih : ∀ S : Multiset (PadicAlgCl p), #S.toFinset ≤ 2 ^ k →
      (∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) → ∀ z ∈ S, axRadius ε k ≤ ‖x - z‖)
    {S : Multiset (PadicAlgCl p)} (card_S : #S.toFinset ≤ 2 ^ (k + 1))
    (hS : ∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) {z : PadicAlgCl p} (hz : z ∈ S) :
    axRadius ε (k + 1) ≤ ‖x - z‖ := by sorry

private lemma axRadius_le_norm_sub_of_mem [DecidableEq (PadicAlgCl p)] {J : Subgroup (Gp p)}
    {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) {ε : ℝ} (hε : 0 < ε)
    (h_far : ∀ y : PadicAlgCl p, (∀ g ∈ J, g y = y) → ε ≤ ‖x - y‖) (k : ℕ)
    (S : Multiset (PadicAlgCl p)) (card_S : #S.toFinset ≤ 2 ^ k)
    (hS : ∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) (z : PadicAlgCl p) (hz : z ∈ S) :
    axRadius ε k ≤ ‖x - z‖ := by sorry

lemma ax_mem_closure_fixedField (J : Subgroup (Gp p)) {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) :
    x ∈ closure (coe' '' fixedField J) := by sorry

lemma exists_algebraic_of_fixed_near_one {x : ℂ_[p]} (hx : ∀ᶠ g : Gp p in nhds 1, g • x = x) :
    ∃ y : PadicAlgCl p, x = coe' y := by sorry

end New.Period

end AxTheorem

end
