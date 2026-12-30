import Lib.PadicHodge.PeriodRings.AxTheorem

noncomputable section

namespace New.Period

section Ainf

open MulSemiringAction Variety Polynomial PreTilt IsOfFinOrder nonZeroDivisors WittVector Perfection
  NeZero Ideal.Quotient Fact ZMod ValuationRing Cardinal Complex IsPrimitiveRoot

lemma _root_.New.mk_complex_eq_mk_padicAlgCl {p : ℕ} [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := by sorry

variable {p : ℕ} [ThePrime p]

abbrev FrobGal : Type := Multiplicative ℕ × Gp p

@[instance_reducible]
def OFlat : Type := PreTilt OC p
  deriving CommRing, CharP _ p, PerfectRing _ p, IsDomain, ValuationRing

abbrev Ainf : Type := WittVector p OFlat

@[instance_reducible]
def CFlat : Type := FractionRing OFlat
  deriving Field, Algebra OFlat, IsFractionRing OFlat, FaithfulSMul OFlat, CharP _ p

@[instance_reducible]
def WittCFlat : Type := WittVector p CFlat
  deriving CommRing, IsDomain

abbrev theta : Ainf →+* OC := fontaineTheta OC p

@[simp]
lemma theta_teichmuller (x : OFlat) : theta (WittVector.teichmuller p x) = x.untilt := by sorry

instance {G : Type*} [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (Multiplicative G) p := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.739250263._hygCtx._hyg.5", "G", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.739250263._hygCtx._hyg.9", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.739250263._hygCtx._hyg.12"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

private lemma untilt_mapMonoidHom_idealQuotientMk (y : Perfection OC p) :
    PreTilt.untilt (O := OC) (p := p)
        (mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom y) =
      coeffMonoidHom OC p 0 y := by sorry

lemma exists_tilt_lift_of_character (a : Multiplicative ℚ →* ℂ_[p])
    (ha : a (Multiplicative.ofAdd 1) = 1) :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ, (χ s).untilt = a s := by sorry

def epsPow : Multiplicative ℚ →* OFlat :=

  (exists_tilt_lift_of_character
    { toFun s :=
        algebraMap (PadicAlgCl p) ℂ_[p] <|
          (IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ cantor ℵ₀)
              (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := p)))).some
            (exp (2 * Real.pi * I * s.toAdd))
      map_one' := by simp
      map_mul' := by simp [mul_add, exp_add] }
    (by simp)).choose

lemma isPrimitiveRoot_untilt_epsPow (s : Multiplicative ℚ) :
    IsPrimitiveRoot (epsPow s).untilt s.toAdd.den := by sorry

def epsRoot : OFlat := epsPow (Multiplicative.ofAdd p⁻¹)

def epsTilt : OFlat := epsRoot ^ p

@[simp]
lemma epsPow_one : epsPow (Multiplicative.ofAdd 1) = epsTilt := by sorry

@[simp]
lemma untilt_epsTilt : epsTilt.untilt = 1 := by sorry

def tau : Ainf := WittVector.teichmuller p epsRoot - 1

def mu : Ainf := WittVector.teichmuller p epsTilt - 1

def xi : Ainf := ∑ i ∈ Finset.range p, WittVector.teichmuller p epsRoot ^ i

lemma xi_mul_tau : xi * tau = mu := by sorry

lemma OFlat.exists_coeff_root_near (n : ℕ) (w : OFlat) {d : ℕ} (b : OFlat) {g : (ModP OC p)[X]}
    (hg : IsMonicOfDegree g d) :
    ∃ a : OFlat, ((d = 0 ∧ a = b) ∨ g.IsRoot (a.coeff n)) ∧
      g.eval (w.coeff n) ∣ (w - a).coeff n ^ d := by sorry

private def OFlat.iterateSeq (a : ℕ → OFlat → OFlat) : ℕ → OFlat
  | 0 => 0
  | m + 1 => a m (OFlat.iterateSeq a m)

private lemma OFlat.coeff_add_pow_pow (x : OFlat) (m n : ℕ) :
    x.coeff (m + n) ^ p ^ n = x.coeff m := by sorry

private lemma OFlat.coeff_eval_eq_of_coeff_eq {f : OFlat[X]} {x y : OFlat} {n : ℕ}
    (h_coeff : x.coeff n = y.coeff n) : (f.eval x).coeff n = (f.eval y).coeff n := by sorry

lemma OFlat.isAbsIntegrallyClosed : IsAbsIntegrallyClosed OFlat := by sorry

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

def frobEnd : A →+* A := toRingHom FrobGal A (Multiplicative.ofAdd 1, 1)

instance : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (castHom dvd_rfl R)).comp (equiv p).symm).toAlgebra

instance (priority := low) [Algebra A S] : Algebra (WittVector p A) (WittVector p S) :=
  (WittVector.map (algebraMap ..)).toAlgebra

instance actOFlat : MulSemiringAction FrobGal OFlat := by

  apply actionOfHoms _ fun m ↦ (iterateFrobenius _ p m.1.toAdd).comp (tiltMap (toRingHom _ _ m.2))
  · simp [show toRingHom (Gp p) OC 1 = RingHom.id OC by aesop, tiltMap_id, RingHom.ext_iff]
  · have hab (a b : Gp p) :
        toRingHom (Gp p) OC (a * b) = (toRingHom (Gp p) OC a).comp (toRingHom (Gp p) OC b) := by
      aesop (add simp mul_smul)
    simp [iterateFrobenius_def, hab, tiltMap_comp, pow_add, pow_mul', RingHom.ext_iff]

instance (priority := 100) FrobGal.galAct : MulSemiringAction (Gp p) A :=
  compHom (M := FrobGal) _ (.inr ..)

@[instance 100]
lemma FrobGal.smulCommClass_gal [SMulCommClass FrobGal N A] : SMulCommClass (Gp p) N A := by sorry

@[local simp]
lemma FrobGal.smul_def (x : A) : (Multiplicative.ofAdd n, g) • x = frobEnd^[n] (g • x) := by sorry

@[simp]
lemma smul_frobEnd (x : A) : g • frobEnd x = frobEnd (g • x) := by sorry

def OFlat.untiltRoot : OC := untilt ((frobeniusEquiv (PreTilt OC p) p).symm^[n] x)

lemma OFlat.mk_untiltRoot : ↑(untiltRoot n x) = x.coeff n := by sorry

open algebraMap

lemma wittVector_map_algebraMap [CharP S p] (f : R →+* S) (a : ℤ_[p]) :
    WittVector.map (p := p) f a = algebraMap ℤ_[p] (WittVector p S) a := by sorry

instance [MulSemiringAction M R] : SMulCommClass M ℤ_[p] (WittVector p R) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.121765226._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.121765226._hygCtx._hyg.23", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.121765226._hygCtx._hyg.26", "M", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.121765226._hygCtx._hyg.34", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.121765226._hygCtx._hyg.43"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [MulSemiringAction M Ainf] [MulSemiringAction M S] [Algebra ℤ_[p] S] [Algebra Ainf S]
    [IsScalarTower ℤ_[p] Ainf S] [SMulCommClass M ℤ_[p] Ainf] [SMulDistribClass M Ainf S] :
    SMulCommClass M ℤ_[p] S := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.5", "S", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.30", "M", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.34", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.43", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.47", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.51", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.58", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.62", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.70", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2767534117._hygCtx._hyg.78"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [CharP S p] [Algebra R S] : IsScalarTower ℤ_[p] (WittVector p R) (WittVector p S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.5", "R", "S", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.23", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.26", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.30", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.43", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3232893900._hygCtx._hyg.47"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma OFlat.frobEnd_apply : frobEnd x = x ^ p := by sorry

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

instance [SMul S A] [SMulDistribClass FrobGal S A] : SMulDistribClass (Gp p) S A := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.5", "A", "S", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.15", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.30", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.51", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.55", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1131020033._hygCtx._hyg.59"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma frobEnd_algebraMap [Algebra S A] [SMulDistribClass FrobGal S A] (x : S) :
    frobEnd (x : A) = frobEnd x := by sorry

instance : MulSemiringAction G CFlat := IsFractionRing.mulSemiringAction _ OFlat _

deriving instance Algebra ℤ_[p], Algebra Ainf, IsScalarTower ℤ_[p] Ainf, MulSemiringAction G,
  SMulCommClass G ℤ_[p] for @WittCFlat p _

instance : SMulDistribClass G Ainf WittCFlat := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.45859735._hygCtx._hyg.5", "G", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.45859735._hygCtx._hyg.44", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.45859735._hygCtx._hyg.47"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : CharP (IsLocalRing.ResidueField OFlat) p := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.3098001847._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsAlgClosed CFlat := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1590696926._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Ainf

section ThetaKernel

open WittVector IsLocalRing MulSemiringAction Variety ZMod Set

variable {p : ℕ} [ThePrime p]

noncomputable def toWittResidue : Ainf →ₐ[ℤ_[p]] WittVector p (ResidueField OFlat) :=
  ⟨map (residue OFlat), wittVector_map_algebraMap (residue OFlat)⟩

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

lemma Witt.p_dvd_iff : ↑p ∣ a ↔ constantCoeff a = 0 := by sorry

omit [PerfectRing k p] in

lemma Ainf.isUnit_iff_isUnit_constantCoeff : IsUnit a ↔ IsUnit (constantCoeff a) := by sorry

lemma Witt.exists_map_sub_mul_map_eq (F G : k →+* k) (s : WittVector p k)
    (h_surj : Function.Surjective fun x : k ↦ F x - constantCoeff s * G x) :
    ∃ b : WittVector p k, map F b - s * map G b = a := by sorry

open Ideal Period.Witt Function RingHom PadicComplex Pi OFlat NeZero Fact SModEq IsUltrametricDist

lemma Witt.artin_schreier_witt [Nontrivial k] [h : IsAbsIntegrallyClosed k] (s a : WittVector p k) :
    ∃ y : WittVector p k, WittVector.frobenius y - s * y = a := by sorry

lemma Witt.pow_dvd_sub_iff_coeff_eq {m : ℕ} :
    (p : WittVector p k) ^ m ∣ a - c ↔ ∀ i < m, a.coeff i = c.coeff i := by sorry

lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by sorry

lemma Witt.dvd_of_mem_of_constantCoeff_dvd {I : Ideal (WittVector p k)} (hc : c ∈ I)
    (h_sat : ∀ x : WittVector p k, (p : WittVector p k) * x ∈ I → x ∈ I)
    (h_mod_p : ∀ a ∈ I, constantCoeff c ∣ constantCoeff a) :
    ∀ a ∈ I, c ∣ a := by sorry

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

lemma frobEnd_eq_frobenius : frobEnd a = WittVector.frobenius a := by sorry

lemma smul_teichmuller : m • teichmuller p t = teichmuller p (m • t) := by sorry

@[simp]
lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p := by sorry

lemma iterate_frobEnd_teichmuller (j : ℕ) (x : OFlat) :
    frobEnd^[j] (teichmuller p x) = teichmuller p (x ^ p ^ j) := by sorry

lemma untilt_ofAdd_smul (n : ℕ) (g : Gp p) (t : OFlat) :
    ((Multiplicative.ofAdd n, g) • t).untilt = (g • t.untilt) ^ p ^ n := by sorry

lemma untilt_frobGal_smul : (m • t).untilt = (m.2 • t.untilt) ^ p ^ m.1.toAdd := by sorry

@[simp]
lemma theta_smul : theta (g • a) = g • theta a := by sorry

lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p := by sorry

lemma constantCoeff_iterate_frobEnd (n : ℕ) :
    constantCoeff (frobEnd^[n] a) = constantCoeff a ^ p ^ n := by sorry

variable {c a δ y : Ainf}

open Ainf Multiplicative

lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a := by sorry

instance : FaithfulSMul ℤ_[p] (WittVector p k) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1052309781._hygCtx._hyg.5", "k", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1052309781._hygCtx._hyg.9", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1052309781._hygCtx._hyg.12"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma theta_eq_zero_iff_dvd_of_untilt_dvd {c a : Ainf} (hc : theta c = 0)
    (hc_dvd : (constantCoeff c).untilt ∣ (p : OC)) :
    theta a = 0 ↔ c ∣ a := by sorry

instance : FaithfulSMul Ainf WittCFlat := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.1128139073._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isUnit_algebraMap_wittCFlat_of_not_p_dvd (h : ¬↑p ∣ a) :
    IsUnit (algebraMap Ainf WittCFlat a) := by sorry

lemma exists_algebraMap_eq_of_frobenius_eq {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
    (a : WittVector p k) (h_frobenius : WittVector.frobenius a = a) :
    ∃ c : ℤ_[p], algebraMap ℤ_[p] (WittVector p k) c = a := by sorry

lemma frobEnd_bijective : Bijective (frobEnd : Ainf → Ainf) := by sorry

lemma theta_surjective : Surjective theta := by sorry

@[simp]
lemma frobEnd_tau : frobEnd tau = mu := by sorry

@[simp]
lemma theta_tau_ne_zero : theta tau ≠ 0 := by sorry

lemma iterate_frobEnd_mu (j : ℕ) : frobEnd^[j] mu = teichmuller p (epsTilt ^ p ^ j) - 1 := by sorry

@[simp]
lemma theta_iterate_frobEnd_mu (j : ℕ) : theta (frobEnd^[j] mu) = 0 := by sorry

lemma theta_mu : theta mu = 0 := by sorry

lemma theta_iterate_frobEnd_xi (j : ℕ) : theta (frobEnd^[j + 1] xi) = p := by sorry

@[simp]
lemma theta_xi : theta xi = 0 := by sorry

lemma toWittResidue_tau : toWittResidue tau = 0 := by sorry

lemma associated_p_xi_sub_teichmuller : Associated ↑p (xi - teichmuller p (constantCoeff xi)) := by sorry

lemma untilt_constantCoeff_xi_dvd_p : xi.constantCoeff.untilt ∣ p := by sorry

variable {t g}

lemma toWittResidue_smul_of_isFrob {n : ℕ} (h_isFrob : IsFrob (intQpBar p) (p ^ n) g⁻¹) (a : Ainf) :
    toWittResidue ((ofAdd n, g) • a) = toWittResidue a := by sorry

lemma not_p_dvd_tau : ¬↑p ∣ tau := by sorry

lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0 := by sorry

lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a := by sorry

@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi := by sorry

lemma OFlat.exists_dvd_pow {u : OFlat} (hu : ¬IsUnit u) (ht : t ≠ 0) : ∃ n : ℕ, t ∣ u ^ n := by sorry

lemma existsUnique_shiftDiff_eq_of_pow_eq_zero {R : Type} [CommRing R] {r : R} {N : ℕ}
    (hr : r ^ N = 0) (b : ℕ → R) :
    ∃! a : ℕ → R, shiftDiff R r a = b := by sorry

lemma OFlat.exists_pow_coeff_eq_zero (h : ¬IsUnit t) (k : ℕ) :
    ∃ N : ℕ, PreTilt.coeff k t ^ N = 0 := by sorry

lemma OFlat.isHausdorff_span_singleton_of_not_isUnit (h : ¬IsUnit t) :
    IsHausdorff (span {t}) OFlat := by sorry

lemma OFlat.shiftDiff_surjective_of_not_isUnit (h : ¬IsUnit t) :
    Surjective (shiftDiff OFlat t) := by sorry

lemma OFlat.isHausdorff_and_shiftDiff_surjective (h : ¬IsUnit t) :
    IsHausdorff (span {t}) OFlat ∧ Surjective (shiftDiff OFlat t) := by sorry

private lemma pow_pow_dvd_constantCoeff_mu_of_eq_mul (n : ℕ) (a : Ainf)
    (ha : ∀ j : ℕ, theta (frobEnd^[j] a) = 0) (c : OFlat)
    (h_eq : constantCoeff mu = constantCoeff a * c) : c ^ p ^ n ∣ constantCoeff mu := by sorry

lemma mu_dvd_of_theta_frobEnd {a : Ainf} (h_theta : ∀ j : ℕ, theta (frobEnd^[j] a) = 0) :
    mu ∣ a := by sorry

lemma tau_dvd_of_theta_frobEnd (h_theta : ∀ j : ℕ, theta (frobEnd^[j + 1] a) = 0) :
    tau ∣ a := by sorry

lemma Ainf.prime_p : Prime (p : Ainf) := by sorry

lemma Ainf.mem_radical_of_not_isUnit (h : ¬IsUnit a) (hδ : ¬↑p ∣ δ) :
    a ∈ radical (span {↑p, δ}) := by sorry

lemma Ainf.exists_frobEnd_sub_xi_pow_mul_eq (n : ℕ) (x : Ainf) :
    ∃ c : Ainf, frobEnd c - xi ^ n * c = x := by sorry

lemma dvd_of_forall_exists_sub_mem_span_pow (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬↑p ∣ δ)
    (h_approx : ∀ m : ℕ, ∃ x : Ainf, y - δ * x ∈ span {a, c} ^ m) :
    δ ∣ y := by sorry

lemma Ainf.shiftDiff_surjective (h : ¬IsUnit a) : Surjective (shiftDiff Ainf a) := by sorry

lemma Ainf.prime_xi : Prime xi := by sorry

lemma associated_smul_tau : Associated (g • tau) tau := by sorry

lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := by sorry

lemma Ainf.isAdicComplete_span_pair (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (span {a, c}) Ainf := by sorry

lemma Ainf.isAdicComplete_span_singleton (h : ¬IsUnit a) : IsAdicComplete (span {a}) Ainf := by sorry

instance : IsAdicComplete (span {↑p, xi}) Ainf := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.Ainf.2225684595._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end ThetaKernel

end New.Period

end
