import Lib.PadicHodge.PeriodRings.DeRhamPeriods

noncomputable section

namespace New.Lift

section Chart

open Period Ainf Set Ideal Fact NeZero IsLocalRing PowerSeries Witt WittVector WithIdeal

variable {p : ℕ} [ThePrime p] (f : ℕ+)

def flatFq : Subring OFlat := (iterateFrobenius OFlat p f).eqLocus (RingHom.id OFlat)

@[simp]
lemma card_flatFq : Nat.card (flatFq f) = p ^ f.val := by sorry

instance : Finite (flatFq f) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.2321262423._hygCtx._hyg.5", "f"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Field (flatFq f) := (Finite.isField_of_domain _).toField

@[reducible]
def WittFq : Type := WittVector p (flatFq f)
  deriving CommRing

instance : Algebra (WittFq f) Ainf := inferInstance

deriving instance Algebra (WittFq f) for @WittCFlat p _

structure Chart where

  f : ℕ+

  seriesMap : (WittFq f)⟦X⟧ →ₐ[WittFq f] Ainf

  unitSeries : (WittFq f)⟦X⟧ˣ

  not_isUnit_z : ¬IsUnit (seriesMap X)

  varpiFlat : OFlat

  e : ℕ

  associated_xi : Associated (seriesMap (X ^ e * Units.val unitSeries + p.cast)) xi

  seriesMap_X : seriesMap X = teichmuller p varpiFlat

variable (c : Chart) {Γ : Type} [Group Γ]

lemma exists_algHom_X_eq (Λ : Type*) {R : Type*} [CommRing Λ] [CommRing R] [Algebra Λ R]
    {I : Ideal R} [h : IsAdicComplete I R] {z : R} (hz : z ∈ I) :
    ∃ e : Λ⟦X⟧ →ₐ[Λ] R, e X = z := by sorry

lemma exists_chart_of_pow_mul_eq_neg (f : ℕ+) {x : OC} {e : ℕ} (v : OCˣ) (h : x ^ e * v = -p) :
    ∃ ev : (WittFq f)⟦X⟧ →ₐ[WittFq f] Ainf,

      theta (ev X) = x ∧

      ∀ A : (WittFq f)⟦X⟧ˣ, theta (ev A.val) = v → ∃ c : Chart,
        c.f = f ∧
        c.seriesMap ≍ ev ∧
        c.varpiFlat.untilt = x ∧
        c.e = e ∧
        c.unitSeries ≍ A := by sorry

instance {f : ℕ+} : Module.Finite ℤ_[p] (WittFq f) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.921055833._hygCtx._hyg.5", "f"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma WittFq.exists_smul_algebraMap_eq {f : ℕ+} (m : FrobGal) (c : WittFq f) :
    ∃ b : WittFq f, m • algebraMap (WittFq f) Ainf c = algebraMap (WittFq f) Ainf b := by sorry

lemma wittFq_map_residue_injective {f : ℕ+} :
    (WittVector.map ((residue OFlat).comp (flatFq f).subtype) :
      WittFq f → WittVector p (ResidueField OFlat)).Injective := by sorry

abbrev FixesLambda (f : ℕ+) (g : Gp p) : Prop :=
  ∀ a : WittFq f, g • algebraMap (WittFq f) Ainf a = algebraMap (WittFq f) Ainf a

namespace Chart

def S : Subalgebra (WittFq c.f) Ainf := c.seriesMap.range

def z : c.S := ⟨c.seriesMap X, X, rfl⟩

abbrev maxIdeal : Ideal c.S := span {↑p, c.z}

abbrev FixesThetaZ (g : Gp p) : Prop := FixesLambda c.f g ∧ g • theta c.z = theta c.z

lemma FixesThetaZ.fixesLambda {c : Chart} {g : Gp p} (h : c.FixesThetaZ g) : FixesLambda c.f g := by sorry

lemma FixesThetaZ.smul_theta_z {c : Chart} {g : Gp p} (h : c.FixesThetaZ g) :
    g • theta c.z = theta c.z := by sorry

lemma fixesThetaZ_iff {g : Gp p} :
    c.FixesThetaZ g ↔ FixesLambda c.f g ∧ g • theta c.z = theta c.z := by sorry

def IsChartOf (j : Γ →* Gp p) : Prop := ∀ g : Gp p, c.FixesThetaZ g → g ∈ j.range

lemma z_eq_teichmuller : c.z = teichmuller p c.varpiFlat := by sorry

instance : NeZero c.e := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.1089853843._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_z_dvd_xi_sub_p_mul : ∃ b : Ainf, c.z.val ∣ xi - p * b := by sorry

lemma not_p_dvd_z : ¬↑p ∣ c.z.val := by sorry

lemma seriesMap_injective : Function.Injective c.seriesMap := by sorry

def seriesEquiv : (WittFq c.f)⟦X⟧ ≃ₐ[WittFq c.f] c.S :=
  AlgEquiv.ofInjective c.seriesMap c.seriesMap_injective

lemma coe_seriesEquiv_apply (F : (WittFq c.f)⟦X⟧) : (c.seriesEquiv F : Ainf) = c.seriesMap F := by sorry

@[irreducible, local simp]
def E : c.S := c.z ^ c.e * c.seriesEquiv c.unitSeries + p

lemma associated_E_xi : Associated c.E.val xi := by sorry

lemma theta_E : theta c.E = 0 := by sorry

lemma z_dvd_E_sub_p : c.z ∣ c.E - p := by sorry

@[simp]
lemma seriesEquiv_symm_z : c.seriesEquiv.symm c.z = X := by sorry

lemma seriesEquiv_X : c.seriesEquiv X = c.z := by sorry

lemma seriesEquiv_symm_sub (s t : c.S) :
    c.seriesEquiv.symm (s - t) = c.seriesEquiv.symm s - c.seriesEquiv.symm t := by sorry

lemma z_pow_mem_span : c.z ^ c.e ∈ span {c.E, ↑p} := by sorry

lemma exists_eq_const_add_z_mul (s : c.S) :
    ∃ (a : WittFq c.f) (t : c.S), s = algebraMap (WittFq c.f) c.S a + c.z * t := by sorry

instance : c.maxIdeal.IsMaximal := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.210159013._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsAdicComplete c.maxIdeal c.S := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.3898533706._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

private lemma maxIdeal_pow_smul_top_eq_restrictScalars (m : ℕ) :
    c.maxIdeal ^ m • (⊤ : Submodule c.S Ainf) =
      ((span {(p : Ainf), c.seriesMap X} : Ideal Ainf) ^ m).restrictScalars c.S := by sorry

lemma exists_maxIdeal_pow_le (n : ℕ) :
    ∃ N : ℕ, c.maxIdeal ^ N • ⊤ ≤ (span {↑p, xi} ^ n).restrictScalars c.S := by sorry

instance : IsHausdorff c.maxIdeal Ainf := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Charts.4129568888._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_adicBasis_coord_eq_self :
    ∃ d : AdicBasis c.maxIdeal Ainf, ∃ i : d.Index, ∀ s : c.S, d.coord i s = s := by sorry

def adicBasis : AdicBasis c.maxIdeal Ainf := c.exists_adicBasis_coord_eq_self.choose

def oneIndex : c.adicBasis.Index := c.exists_adicBasis_coord_eq_self.choose_spec.choose

abbrev coord₀ : Ainf →ₗ[c.S] c.S := c.adicBasis.coord c.oneIndex

lemma coord₀_coe : ∀ s : c.S, c.coord₀ s.val = s := by sorry

lemma dvd_iff_coe_dvd {a b : c.S} : a ∣ b ↔ a.val ∣ b := by sorry

lemma frobEnd_mem (s : c.S) : frobEnd s.val ∈ c.S := by sorry

def φ : c.S →+* c.S := (frobEnd.comp c.S.val.1).codRestrict c.S c.frobEnd_mem

def frobE (n : ℕ) : c.S := (c.φ ^ n) c.E

lemma coe_phi_apply (r : c.S) : (c.φ r).val = frobEnd r.val := by sorry

lemma coe_phi_pow (n : ℕ) : ∀ r : c.S, ((c.φ ^ n) r).val = frobEnd^[n] ↑r := by sorry

lemma phi_pow_z (n : ℕ) : (c.φ ^ n) c.z = c.z ^ p ^ n := by sorry

lemma z_dvd_frobE_sub_p (n : ℕ) : c.z ∣ c.frobE n - p := by sorry

lemma dvd_smul_sub_of_fixesLambda {g : Gp p} {d : Ainf} (hz : d ∣ g • c.z.val - c.z)
    (hg : FixesLambda c.f g) (s : c.S) :
    d ∣ g • s - s := by sorry

lemma smul_theta_of_fixesThetaZ {g : Gp p} (h : c.FixesThetaZ g) (s : c.S) :
    g • theta s = theta s := by sorry

open Polynomial hiding C X

lemma weierstrass_division (n : ℕ) {N : ℕ} (hN : p ^ n * c.e = N) (s : c.S) :
    ∃! r : (WittFq c.f)[X]_N, c.frobE n ∣ s - r.val.aeval c.z := by sorry

lemma exists_dvd_sub_sum_z_pow (n : ℕ) {N : ℕ} (hN : p ^ n * c.e = N) (s : c.S) :
    ∃ w : Fin N → WittFq c.f, c.frobE n ∣ s - ∑ i : Fin N, w i • c.z ^ i.val := by sorry

end Chart

end Chart

section ChartFixedPoints

open Period Ideal WittVector RingEquiv PreTilt Set NeZero OC Witt Algebra RingHom nonZeroDivisors

variable {p : ℕ} [ThePrime p] (c : Chart) (n : ℕ)

def thetaPhiInv : Ainf →+* OC :=
  theta.comp ((ofBijective frobEnd frobEnd_bijective)⁻¹ ^ n).toRingHom

@[simp]
lemma thetaPhiInv_succ (a : Ainf) : thetaPhiInv (n + 1) (frobEnd a) = thetaPhiInv n a := by sorry

lemma mk_thetaPhiInv_eq_coeff (a : Ainf) :
    (thetaPhiInv n a : ModP OC p) = PreTilt.coeff n a.constantCoeff := by sorry

@[simp]
lemma thetaPhiInv_smul (g : Gp p) : ∀ a : Ainf, thetaPhiInv n (g • a) = g • thetaPhiInv n a := by sorry

lemma frobE_dvd_iff {c : Chart} {n : ℕ} {a : Ainf} : (c.frobE n).val ∣ a ↔ thetaPhiInv n a = 0 := by sorry

lemma eq_zero_of_forall_thetaPhiInv_eq_zero {a : Ainf} (h : ∀ n : ℕ, thetaPhiInv n a = 0) :
    a = 0 := by sorry

namespace Chart

lemma exists_frobE_dvd_sub_of_dvd (f : Ainf →ₗ[c.S] c.S) (α : c.S) (r : Ainf)
    (h : thetaPhiInv n α.val ∣ thetaPhiInv n r) :
    ∃ x : c.S, c.frobE n ∣ f r - α * x := by sorry

abbrev thetaPhiInvS : c.S →ₐ[ℤ_[p]] ℂ_[p] := toPadicIntAlgHom ((thetaPhiInv n).comp c.S.val)

lemma mem_of_fixed_thetaPhiInvS {K : Subalgebra ℚ_[p] ℂ_[p]} {y : PadicAlgCl p}
    (h : ∀ g : Gp p, (∀ n : ℕ, ∀ x ∈ (c.thetaPhiInvS n).range, x ∈ K → g • x = x) → g y = y) :
    ↑y ∈ K := by sorry

lemma eventually_exists_coeff_eq_of_fixed {y : OFlat}
    (h : ∀ g : Gp p, (∀ s : c.S, g • s.val = s) → g • y = y) (N : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : c.S, y.coeff N = PreTilt.coeff n s.val.constantCoeff := by sorry

end Chart

end ChartFixedPoints

end New.Lift

end
