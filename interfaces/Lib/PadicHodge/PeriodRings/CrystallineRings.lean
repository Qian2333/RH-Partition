import Lib.PadicHodge.PeriodRings.Ainf

noncomputable section

section PeriodRings

namespace New.Period

open Ideal Polynomial AdjoinRoot nonZeroDivisors Adic Localization IsScalarTower algebraMap

variable {p : ℕ} [ThePrime p] (m : FrobGal) (a : Ainf)
  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

def Amax : Type := PrincipalCompletion (AdjoinRoot (C p.cast * X - C xi)) p
deriving CommRing, Algebra Ainf, Algebra ℤ_[p], IsScalarTower ℤ_[p] Ainf

def BPlus : Type := Away (p : Amax)
  deriving CommRing, Algebra Ainf, Algebra ℤ_[p], Algebra Amax, IsScalarTower ℤ_[p] Ainf,
  IsScalarTower Ainf Amax, IsScalarTower ℤ_[p] Amax

def Bmax : Type := Away (algebraMap Ainf BPlus mu)

def BdRPlus : Type := PrincipalCompletion BPlus (algebraMap Ainf BPlus xi)

variable [Algebra R BPlus] [Algebra S BPlus] [IsScalarTower R S BPlus] in
deriving instance CommRing, Algebra R, IsScalarTower R S for @Bmax p _, @BdRPlus p _

attribute [instance 50] instAlgebraBmaxOfBPlus instAlgebraBdRPlusOfBPlus

instance [Algebra R Amax] : IsAdicComplete (span {(p : R)}) Amax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.2593286283._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.2593286283._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.2593286283._hygCtx._hyg.22"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def amaxImage : Subalgebra Ainf BPlus := (toAlgHom Ainf Amax BPlus).range

lemma mem_amaxImage_iff {y : BPlus} : y ∈ amaxImage ↔ ∃ b : Amax, algebraMap Amax BPlus b = y := by sorry

def Amax.xiDivP : Amax := .of _ _ (root _)

open Amax IsLocalization Away Function MulSemiringAction

instance isLocalizationAway_p_bPlus : IsLocalization.Away (p : Amax) BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3651213803._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsLocalization.Away (mu : BPlus) Bmax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.1508926489._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma BPlus.isUnit_p : IsUnit (p : BPlus) := by sorry

abbrev OC.toPadicIntAlgHom [Algebra ℤ_[p] R] (f : R →+* OC) : R →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨(valRingCp p).subtype.comp f, fun a ↦ by

    have h_mem (b : ℤ_[p]) : algebraMap ℤ_[p] ℂ_[p] b ∈ valRingCp p := by
      have h_norm : ‖algebraMap ℤ_[p] ℂ_[p] b‖ ≤ 1 :=
        (norm_algebraMap' ℂ_[p] (b : ℚ_[p])).trans_le b.2
      simpa

    have h_eq :
        f.comp (algebraMap ℤ_[p] R) =
          RingHom.codRestrict (algebraMap ℤ_[p] ℂ_[p]) (valRingCp p) h_mem :=
      ringHom_ext_of_approx fun b n ↦ ⟨b.appr n, by simp, mem_span_singleton.1 (b.appr_spec n)⟩
    exact congr(($h_eq a).1)⟩

@[simp ←]
lemma p_mul_X : p * Amax.xiDivP = xi := by sorry

lemma Amax.p_mem_nonZeroDivisors : ↑p ∈ Amax⁰ := by sorry

lemma Amax.exists_lift [IsAdicComplete (span {(p : R)}) R] (f : Ainf →+* R) (x : R)
    (h_xi : f xi = p * x) :
    ∃ F : Amax →+* R, (∀ a : Ainf, F ↑a = f a) ∧ F xiDivP = x := by sorry

lemma Amax.p_pow_dvd_of_mem_pow {n : ℕ} {a : Ainf} (h_mem : a ∈ span {↑p, xi} ^ n) :
    (p : Amax) ^ n ∣ a := by sorry

lemma Amax.exists_p_pow_dvd_sub_aeval (a : Amax) (n : ℕ) :
    ∃ P : Ainf[X], (p : Amax) ^ n ∣ a - aeval xiDivP P := by sorry

lemma Amax.exists_algebraMap_eq_p_pow_mul_sub (y : Amax) (n : ℕ) :
    ∃ d : ℕ, ∃ a : Ainf, ∃ w : Amax, (a : Amax) = p ^ d * (y - p ^ n * w) := by sorry

instance actAmax : MulSemiringAction FrobGal Amax := by

  refine extendAction FrobGal (algebraMap Ainf Amax) _
    (fun _ ↦
      (exists_lift ((algebraMap Ainf Amax).comp (toRingHom FrobGal Ainf _)) _
        (pow_one (p : Amax) ▸ p_pow_dvd_of_mem_pow (by simp
          [smul_xi_mem_span])).choose_spec).choose_spec.1)
    fun {F G} h ↦ ringHom_ext_of_approx (p := p) fun y n ↦ ?_

  obtain ⟨d, a, w, ha⟩ := exists_algebraMap_eq_p_pow_mul_sub y n
  refine ⟨y - p ^ n * w, ?_, w, sub_sub_cancel ..⟩
  simpa [ha, pow_mem, mul_cancel_left_mem_nonZeroDivisors, p_mem_nonZeroDivisors] using h a

instance : SMulDistribClass FrobGal Ainf Amax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.2477189215._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance actBPlus : MulSemiringAction FrobGal BPlus := locAction _ (p : Amax) (by simp)

instance : SMulDistribClass FrobGal Amax BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3404772231._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : SMulDistribClass FrobGal Ainf BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.1108920630._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Algebra ℚ_[p] BPlus :=
  (lift (g := algebraMap ℤ_[p] BPlus) fun y : ℤ_[p]⁰ ↦ by

    rw [PadicInt.unitCoeff_spec (coe_ne_zero y)]
    simp [IsUnit.map, IsUnit.pow]).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.1677980471._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma associated_p_frobEnd_xi : Associated (p : Amax) ↑(frobEnd xi) := by sorry

lemma isUnit_smul_of_dvd_mu {a : Ainf} (ha : a ∣ mu) : IsUnit (↑(m • a) : Bmax) := by sorry

open scoped Classical in

instance actBmax : MulSemiringAction FrobGal Bmax :=
  locAction _ (mu : BPlus) (by simp [← algebraMap_apply, isUnit_smul_of_dvd_mu])

instance [SMul FrobGal R] [Algebra R BPlus] [SMulDistribClass FrobGal R BPlus] :
    SMulDistribClass FrobGal R Bmax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.308917911._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.308917911._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.308917911._hygCtx._hyg.22", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.308917911._hygCtx._hyg.26", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.308917911._hygCtx._hyg.30"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def thetaAmax : Amax →+* OC := (exists_lift theta 0 (by simp)).choose

def thetaBPlus : BPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  (Away.liftAlgHom (p : Amax) (f := OC.toPadicIntAlgHom thetaAmax)
      (by simp [NeZero.ne])).extendScalarsOfIsLocalization ℚ_[p] ℤ_[p]⁰

@[simp]
lemma thetaAmax_algebraMap : thetaAmax a = theta a := by sorry

@[simp]
lemma thetaBPlus_algebraMap_Amax (a : Amax) : thetaBPlus a = (thetaAmax a).val := by sorry

@[simp]
lemma thetaBPlus_ainf : thetaBPlus a = (theta a).val := by sorry

lemma thetaBPlus_surjective : Surjective thetaBPlus := by sorry

end New.Period

end PeriodRings

namespace New.Period.Amax

open algebraMap Ideal Quotient Polynomial Set

variable {p : ℕ} [ThePrime p] {f : Ainf[X]}

lemma exists_reduction_mod_p :
    ∃ F : Amax →+* (Ainf ⧸ span {(p : Ainf), xi})[X],
      (∀ P : Ainf[X], F (aeval xiDivP P) = P.map (mk (span {↑p, xi}))) ∧
      ∀ y : Amax, ↑p ∣ y ↔ F y = 0 := by sorry

lemma p_pow_dvd_of_dvd_aeval_mul (hf_monic : f.Monic) (y : Amax) (m : ℕ)
    (h_dvd : (p : Amax) ^ m ∣ aeval xiDivP f * y) : (p : Amax) ^ m ∣ y := by sorry

lemma exists_p_pow_mul_eq_add {ν : Ainf} (h_xi : ∃ b : Ainf, ν ∣ xi - p * b) (n : ℕ) (y : Amax) :
    ∃ (a : Ainf) (z : Amax), p ^ n * y = a + ν ^ n * z := by sorry

lemma mem_span_pow_of_p_pow_dvd {a : Ainf} {m : ℕ} (h_dvd : (p : Amax) ^ m ∣ a) :
    a ∈ span {↑p, xi} ^ m := by sorry

end New.Period.Amax

section BdRPlus

namespace New.Period

open algebraMap Adic Ideal Polynomial IsLocalization.Away IsScalarTower Algebra Amax Function BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

lemma injective_Amax_BPlus : Injective ((↑) : Amax → BPlus) := by sorry

lemma BPlus.exists_p_pow_mul_eq_amax : ∃ (m : ℕ) (b : Amax), p ^ m * y = (b : BPlus) := by sorry

lemma tau_dvd_xi_sub_p : tau ∣ xi - p := by sorry

lemma exists_tau_dvd_xi_sub_p_mul : ∃ b : Ainf, tau ∣ xi - p * b := by sorry

omit [ThePrime p] in

lemma isAdicComplete_of_p_pow_eq_zero {Q : Type*} [CommRing Q] {n : ℕ}
    (h_zero : (p : Q) ^ n = 0) : IsAdicComplete (span {(p : Q)}) Q := by sorry

lemma Amax.exists_lift_quotient {y b : Ainf} (hb : y ∣ xi - p * b) (n : ℕ) :
    ∃ F : Amax →+* Ainf ⧸ span {y, (p : Ainf) ^ n},
      ∀ c : Ainf, F (algebraMap Ainf Amax c) = Ideal.Quotient.mk (span {y, (p : Ainf) ^ n}) c := by sorry

lemma dvd_of_dvd_prime_pow_mul {q y a : Ainf} {k : ℕ} (hq : Prime q) (hy : ¬q ∣ y)
    (h_dvd : y ∣ q ^ k * a) : y ∣ a := by sorry

lemma dvd_of_algebraMap_BPlus_dvd {y a : Ainf} (hy_p : ¬(p : Ainf) ∣ y)
    (hy_xi : ∃ b : Ainf, y ∣ xi - p * b)
    (h_dvd : algebraMap Ainf BPlus y ∣ algebraMap Ainf BPlus a) : y ∣ a := by sorry

lemma amaxImage.p_pow_mul_mem_of_dvd_mu {e : Ainf} {n : ℕ} (he_dvd_mu : e ∣ mu)
    (h_mem : e ^ n • y ∈ amaxImage) : p ^ (2 * n) * y ∈ amaxImage := by sorry

lemma BPlus.exists_Ainf_approx (y : BPlus) (k n : ℕ) :
    ∃ (m : ℕ) (a : Ainf), ∃ w ∈ amaxImage, p ^ m * y = (a : BPlus) + p ^ (m + k) * mu ^ n * w := by sorry

@[simp]
lemma BPlus.iterate_frobEnd_algebraMap (j : ℕ) : frobEnd^[j] (a : BPlus) = frobEnd^[j] a := by sorry

lemma BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero (y : BPlus) {ν : Ainf} {s : ℕ → ℕ}
    (hν : ∀ {a : Ainf}, (∀ j : ℕ, theta (frobEnd^[s j] a) = 0) → ν ∣ a)
    (hθ : ∀ j : ℕ, thetaBPlus (frobEnd^[s j] y) = 0) :
    ↑ν ∣ y := by sorry

@[local simp ←]
lemma thetaBPlus_eq_zero_iff : thetaBPlus y = 0 ↔ ↑xi ∣ y := by sorry

lemma BPlus.eq_zero_of_forall_pow_dvd (a : Ainf)
    (h_pow_dvd : ∀ n : ℕ, algebraMap Ainf BPlus (xi - p * a) ^ n ∣ y) :
    y = 0 := by sorry

open scoped Classical in
instance : FaithfulSMul Ainf BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3440133645._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma BPlus.mu_ne_zero : (mu : BPlus) ≠ 0 := by sorry

open scoped Classical in

def thetaEquiv :=
  (quotientEquivAlgOfEq ℚ_[p] (by aesop (add simp mem_span_singleton) : span {↑xi} = _)).trans
    (quotientKerAlgEquivOfSurjective thetaBPlus_surjective)

def thetaBdR : BdRPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  AlgHom.comp thetaEquiv ⟨(AdicCompletion.evalOneₐ (span {(algebraMap Ainf BPlus) xi})).toRingHom,
    by tauto⟩

@[simp]
lemma thetaBdR_algebraMap_BPlus : thetaBdR y = thetaBPlus y := by sorry

@[simp]
lemma thetaBdR_ainf : thetaBdR a = (theta a).val := by sorry

lemma BdRPlus.xi_pow_dvd_iff {n : ℕ} : (xi : BdRPlus) ^ n ∣ y ↔ (xi : BPlus) ^ n ∣ y := by sorry

open BdRPlus

lemma BdRPlus.exists_xi_pow_dvd_sub (x : BdRPlus) (n : ℕ) :
    ∃ y : BPlus, (xi : BdRPlus) ^ n ∣ x - y := by sorry

lemma BdRPlus.exists_Ainf_approx (x : BdRPlus) (n : ℕ) :
    ∃ m : ℕ, ∃ r : Ainf, (xi : BdRPlus) ^ n ∣ p ^ m * x - r := by sorry

@[local simp ←]
lemma thetaBdR_eq_zero_iff : thetaBdR x = 0 ↔ ↑xi ∣ x := by sorry

@[simp]
lemma BdRPlus.isUnit_iff : IsUnit x ↔ thetaBdR x ≠ 0 := by sorry

lemma BdRPlus.exists_associated_xi_pow (hx : x ≠ 0) : ∃ n : ℕ, Associated (xi ^ n : BdRPlus) x := by sorry

open scoped Classical in
instance [FaithfulSMul R BPlus] : FaithfulSMul R BdRPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "R", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3925827845._hygCtx._hyg.6", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3925827845._hygCtx._hyg.10", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3925827845._hygCtx._hyg.13", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3925827845._hygCtx._hyg.19"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma BdRPlus.prime_xi : Prime (xi : BdRPlus) := by sorry

instance : IsDomain BdRPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3647432295._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsDiscreteValuationRing BdRPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3856878139._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsDomain BPlus := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.1247004770._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsDomain Amax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.736375941._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : CharZero Amax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.1263992314._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsDomain Bmax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.PeriodRings.CrystallineRings.3955277238._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma injective_BPlus_Bmax : Injective ((↑) : BPlus → Bmax) := by sorry

lemma Amax.nonempty_adicBasis (Λ : Type) [CommRing Λ] [Algebra Λ Amax] {I : Ideal Λ}
    (hI_span : I = span {(p : Λ)}) [I.IsMaximal] [IsAdicComplete I Λ] :
    Nonempty (Lift.AdicBasis I Amax) := by sorry

end New.Period

end BdRPlus

section Contraction

open algebraMap Ideal New.Period.Amax IsScalarTower Algebra

lemma New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd {p : ℕ} [ThePrime p] {a : Ainf} {n : ℕ}
    (h_dvd : (xi : BPlus) ^ n ∣ a) : xi ^ n ∣ a := by sorry

lemma New.Period.exists_Ainf_eq_of_contraction {p : ℕ} [ThePrime p] (V : Set BPlus) (n : ℕ)
    (u : Ainf) (hV : ∀ v ∈ V, v ∈ amaxImage)
    (h_phi : ∀ v ∈ V, ∃ w ∈ V, xi ^ n • v = u • frobEnd w) (v : BPlus) (hv : v ∈ V) :
    ∃ a : Ainf, ↑a = p ^ n.succ * v := by sorry

end Contraction

end
