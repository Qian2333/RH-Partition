import Lib.Cohomology.Etale.Basic
import Lib.PadicHodge.PeriodRings.Ainf

noncomputable section

namespace New.Variety

section CrystallineTests

open CategoryTheory ObjectProperty Ideal Nat Finset Adic

variable {p : ℕ} [ThePrime p] (S : Type) [CommRing.{0} S]
  {B k : Type} [CommRing B] [CommRing k] (f : B →+* k)

def pdIdeal : Ideal S where
  carrier := {x : S | ∀ n : ℕ, ↑n ! ∣ x ^ n}
  add_mem' {x y : S} hx hy n := by
    rw [add_pow]
    refine dvd_sum fun j hj ↦ ?_

    have h_fact : (n ! : S) = j ! * (n - j)! * n.choose j := by
      rw [← choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hj), cast_mul, cast_mul,
        mul_assoc, mul_comm]
    rw [h_fact]
    exact mul_dvd_mul_right (mul_dvd_mul (hx j) (hy (n - j))) _
  zero_mem' n := by cases n <;> simp
  smul_mem' (c : S) {x : S} hx n := by
    simpa [mul_pow] using dvd_mul_of_dvd_right (hx n) (c ^ n)

lemma pdIdeal_le_comap : pdIdeal B ≤ comap f (pdIdeal k) := by sorry

abbrev pdQuotientMk : S →+* S ⧸ pdIdeal S := Ideal.Quotient.mk (pdIdeal S)

abbrev pdQuotientMap : B ⧸ pdIdeal B →+* k ⧸ pdIdeal k :=
  quotientMap (pdIdeal k) f (pdIdeal_le_comap f)

structure IsCompleteTorsionFree [ThePrime p] where

  regular : IsSMulRegular S p

  complete : IsAdicComplete (span {(p : S)}) S

abbrev CrysTest : Type 1 := FullSubcategory fun A : CommAlg S ↦ IsCompleteTorsionFree A

def pdReduction (r : k →+* B ⧸ pdIdeal B) : CrysTest B ⥤ CommAlg k := by

  let (A : CrysTest B) := ((pdQuotientMap (algebraMap B A.1)).comp r).toAlgebra
  refine
    { obj A := .of k (A.1.1 ⧸ pdIdeal A.1.1)
      map f :=
        ConcreteCategory.ofHom ⟨pdQuotientMap f.1.1.1, fun a ↦ by

          change pdQuotientMap _ (pdQuotientMap _ (r a)) = pdQuotientMap _ (r a)
          obtain ⟨b⟩ := r a
          exact congrArg (pdQuotientMk _) (f.1.1.commutes' b)⟩
      map_id _ := ?_
      map_comp _ _ := ?_ }

  all_goals
    ext ⟨⟩
    rfl

def CrysTest.restrictScalars [Algebra S B] : CrysTest B ⥤ CrysTest S :=
  lift _ (ι _ ⋙ restrictAlg S B) fun A ↦ A.property

lemma isCompleteTorsionFree_completion (h_reg : IsSMulRegular B p) :
    IsCompleteTorsionFree (PrincipalCompletion B p) := by sorry

end CrystallineTests

section PadicTests

open CategoryTheory Functor CommAlgCat TensorProduct Ideal AdicCompletion Period WittVector
  ModuleCat H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

abbrev asModules (Φ : C ⥤ CommAlg S) : C ⥤ ModuleCat S :=
  Φ ⋙ forget₂ (CommAlg S) (AlgCat S) ⋙ forget₂ (AlgCat S) (ModuleCat S)

def tensorWith : ModuleCat.{0} S ⥤ ModuleCat T where
  obj X := ModuleCat.of T (M ⊗[S] X)
  map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor T M f.hom)

instance : (tensorWith (S := S) T M).Additive := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.11", "T", "M", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.22", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.25", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.29", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.32", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.36", "inst._@.Lib.PadicComparison.Descent.TestCategory.57736525._hygCtx._hyg.40"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {M} in

def tensorWith.mk : moduleCoeff Φ ⟶ moduleCoeff (Φ ⋙ tensorWith T M) :=
  whiskerRight {app A := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ A) m).toAddMonoidHom}
    AddCommGrpCat.uliftFunctor

variable {M} in

lemma tensorWith.mk_add (a b : M) :
    tensorWith.mk T (a + b) Φ = tensorWith.mk T a Φ + tensorWith.mk T b Φ := by sorry

variable {M} in

lemma tensorWith.mk_smul (s : S) :
    tensorWith.mk T (s • m) Φ = End.asHom (CoeffAction.act s) ≫ tensorWith.mk T m Φ := by sorry

def baseChangeMap (n : ℕ) :
    M ⊗[S] H N (moduleCoeff Φ) n →ₗ[T] H N (moduleCoeff (Φ ⋙ tensorWith T M)) n where
  toAddHom := AddMonoidHom.toAddHom <|
    liftAddHom
      ((pushHom N (moduleCoeff Φ) (moduleCoeff (Φ ⋙ tensorWith T M)) n).comp
        (AddMonoidHom.mk' (tensorWith.mk T · Φ) (tensorWith.mk_add T Φ)))
      fun (s : S) m x ↦ by
        change push N (tensorWith.mk T (s • m) Φ) n x = _
        rw [tensorWith.mk_smul, push_comp]
        rfl
  map_smul' t x := by
    induction x with
    | add x y hx hy => simp_all
    | tmul m x =>

      exact .symm (push_comp ..).symm

def HasFlatBaseChange : Prop :=
  ∀ (S T M : Type) [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
      [Module T M] [IsScalarTower S T M] [Module.Flat S M] (Φ : C ⥤ ModuleCat S) (n : ℕ),
    Function.Bijective (baseChangeMap T M N Φ n)

variable {Φ}

def coeffMap {Ψ : C ⥤ ModuleCat S} (β : Φ ⟶ Ψ) : moduleCoeff Φ ⟶ moduleCoeff Ψ :=
  whiskerRight (whiskerRight β (forget₂ (ModuleCat S) Ab)) AddCommGrpCat.uliftFunctor

abbrev Comparison.ofModuleHom {Φ' : C' ⥤ ModuleCat S} (β : φ ⋙ Φ ⟶ Φ') :
    Comparison (moduleCoeff Φ) (moduleCoeff Φ') :=
  of (F := moduleCoeff Φ) φ (coeffMap β)

abbrev Comparison.restrict : Comparison N (φ ⋙ N) := of φ (𝟙 (φ ⋙ N))

def algBaseChange : CommAlg S ⥤ CommAlg T where
  obj A := CommAlgCat.of T (T ⊗[S] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.lTensor T f.1)

instance not_isUnit_p [Nontrivial S] [IsAdicComplete (span {(p : S)}) S] : Fact ¬IsUnit (p : S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "inst._@.Lib.PadicComparison.Descent.TestCategory.842506812._hygCtx._hyg.11", "p", "inst._@.Lib.PadicComparison.Descent.TestCategory.842506812._hygCtx._hyg.59", "inst._@.Lib.PadicComparison.Descent.TestCategory.842506812._hygCtx._hyg.62"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (S) [Algebra Ainf T]

class IsCell extends IsDomain T, ValuationRing T, IsAdicComplete (span {(p : T)}) T,
  IsAbsIntegrallyClosed T where

  p_ne_zero : (p : T) ≠ 0

structure PadicTest {p : ℕ} [ThePrime p] where

  Index : Type

  Cell : Index → Type

  [nonempty : Nonempty Index]

  [commRing (i : Index) : CommRing (Cell i)]

  [isCell (i : Index) : IsCell p (Cell i)]

  structureMap : OC →+* ∀ i : Index, Cell i

namespace PadicTest

variable {p} (c : PadicTest)

attribute [instance] nonempty commRing isCell

abbrev ProdRing : Type := ∀ i : c.Index, c.Cell i

instance : Algebra OC c.ProdRing := c.structureMap.toAlgebra

instance : Category PadicTest :=
  {Hom := (·.ProdRing →ₐ[OC] ·.ProdRing), id c := .id .., comp f := (·.comp f)}

instance : Nontrivial c.ProdRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCategory.1139227067._hygCtx._hyg.17", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isAdicComplete_prodRing : IsAdicComplete (span {(p : c.ProdRing)}) c.ProdRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCategory.2085579324._hygCtx._hyg.17", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev TiltRing : Type := PreTilt c.ProdRing p

instance : Algebra OFlat c.TiltRing := (tiltMap c.structureMap).toAlgebra

def twist (g : Gp p) : PadicTest ⥤ PadicTest where
  obj c := ⟨c.Index, c.Cell, c.structureMap.comp (MulSemiringAction.toRingHom (Gp p) OC g)⟩
  map f := ⟨f.toRingHom, fun x ↦ f.commutes' (g • x)⟩

def algFunctor : PadicTest ⥤ CommAlg OC where
  obj c := CommAlgCat.of OC c.ProdRing
  map := CommAlgCat.ofHom

abbrev ringFunctor : PadicTest ⥤ CommRingCat := algFunctor ⋙ forget₂ (CommAlg OC) CommRingCat

def tilt : PadicTest ⥤ CommAlg OFlat where
  obj c := CommAlgCat.of OFlat c.TiltRing
  map {c c'} f :=
    CommAlgCat.ofHom ⟨tiltMap (RingHomClass.toRingHom (F := c.ProdRing →ₐ[OC] c'.ProdRing) f),
      fun a ↦ by
        have h_comp : f.toRingHom.comp c.structureMap = c'.structureMap := f.comp_algebraMap
        exact (tiltMap_comp c.structureMap _ a).symm.trans
          (congrArg (fun g ↦ tiltMap g a) h_comp)⟩
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ tiltMap_id a)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ tiltMap_comp _ _ a)

end PadicTest

open PadicTest Int

def algCompletion : CommAlg S ⥤ CommAlg S where
  obj A := CommAlgCat.of S (AdicCompletion (span {(p : A)}) A)
  map {A B} f :=
    CommAlgCat.ofHom ⟨adicMap (I := span {(p : A)}) (J := span {(p : B)}) f.hom.toRingHom
      (by simp), fun s ↦ ext_evalₐ (by simp [evalₐ_adicMap])⟩

  map_id _ := by
    ext x : 2
    cases x using induction_on
    exact ext_evalₐ (by simp [evalₐ_adicMap])
  map_comp _ _ := by
    ext x : 2
    cases x using induction_on
    exact ext_evalₐ (by simp [evalₐ_adicMap])

variable {p S}

instance : IsCell p OC := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCategory.3213528943._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Algebra Ainf OFlat := constantCoeff.toAlgebra

instance : Algebra Ainf OC := (fontaineTheta ..).toAlgebra

def wittFunctor {k : Type} [CommRing k] (S : Type := WittVector p k) [CommRing S]
    [Algebra S (WittVector p k)] : CommAlg k ⥤ CommAlg S where

  obj b := @CommAlgCat.of S _ (WittVector p b) _
    ((WittVector.map (algebraMap k b)).comp (algebraMap S (WittVector p k))).toAlgebra
  map f := by
    use map f.hom
    exact fun s ↦ WittVector.ext fun n ↦ f.hom.commutes' _

abbrev periodAlg : CommAlg OFlat ⥤ CommAlg T :=
  wittFunctor (k := OFlat) ⋙ algBaseChange T ⋙ algCompletion T p

def testPoints {R : CommRingCat} [Algebra R OC] :
    Over (AlgebraicGeometry.Spec R) ⥤ PadicTest ⥤ Type 1 :=
  algPoints R R ⋙ restrictAlong (algFunctor ⋙ restrictAlg R OC)

lemma exists_compatible_roots {S : Type} [CommRing S] [h : IsAbsIntegrallyClosed S]
    (x : Additive Sˣ) : ∃ χ : ℚ →+ Additive Sˣ, χ 1 = x := by sorry

end PadicTests

section ReductionModP

open PrimeSpectrum CategoryTheory TensorProduct Period Ideal Function Module LinearMap WittVector
  Flat Ainf AlgebraTensorModule LocallyConstant Nat ZMod IsSMulRegular
  AlgebraicGeometry.StructureSheaf

variable (M S : Type _) {S' Λ : Type*} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S]
  [AddCommGroup Λ] {f : S →+* S'} {p : ℕ} [ThePrime p]

lemma exists_ringHom_of_locallyConstant :
    ∃ f : LocallyConstant (PrimeSpectrum S) M →+* S,
      ∀ (x : LocallyConstant (PrimeSpectrum S) M) (q : PrimeSpectrum S),
      algebraMap S (Localization.AtPrime q.asIdeal) (f x) =
        algebraMap M (Localization.AtPrime q.asIdeal) (x q) := by sorry

lemma comapAddMonoidHom_surjective_of_isComparableRing (h_comparable : IsComparableRing f) :
    Surjective (comapAddMonoidHom (Z := Λ) ⟨PrimeSpectrum.comap f, continuous_comap f⟩) := by sorry

def locConstAlg : CommRingCat ⥤ CommAlg (ZMod p) where
  obj A := CommAlgCat.of (ZMod p) (LocallyConstant (PrimeSpectrum A) (ZMod p))
  map f := CommAlgCat.ofHom (comapₐ (ZMod p) ⟨_, continuous_comap f.hom⟩)

instance : Algebra (ZMod p) OFlat := algebra ..

deriving instance Algebra (ZMod p), IsScalarTower (ZMod p) OFlat for @CFlat p _

instance perfectRing_locConstAlg (A : CommRingCat) : PerfectRing (locConstAlg A) p := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCategory.2496515354._hygCtx._hyg.30", "A"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def pFlat : OFlat := constantCoeff xi

abbrev IsPerfectTorsionFree (b : CommAlg OFlat) : Prop := PerfectRing b p ∧ IsSMulRegular b pFlat

def IsReductionMod {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) : Prop :=
  Surjective f ∧ Exact (m • ·) f

lemma IsReductionMod.surjective {R A B : Type*} [SMul R A] [Zero B] {m : R} {g : A → B}
    (h_red : IsReductionMod m g) : Surjective g := by sorry

lemma IsReductionMod.exact {R A B : Type*} [SMul R A] [Zero B] {m : R} {g : A → B}
    (h_red : IsReductionMod m g) : Exact (m • ·) g := by sorry

private lemma subsingleton_wittVector {q : ℕ} {R : Type*} [CommRing R] [Subsingleton R] :
    Subsingleton (WittVector q R) := by sorry

lemma isReductionMod_constantCoeff [IsDomain M] [CharP M p] [PerfectRing S p] :
    IsReductionMod p (constantCoeff : WittVector p S →+* S) := by sorry

lemma isCompleteTorsionFree_wittVector [IsDomain M] [CharP M p] [PerfectRing S p] :
    IsCompleteTorsionFree (WittVector p S) := by sorry

lemma ker_constantCoeff_eq_span_p [IsDomain M] [CharP M p] [PerfectRing S p] :
    RingHom.ker (constantCoeff : WittVector p S →+* S) = span {(p : WittVector p S)} := by sorry

lemma coeff_lt_eq_zero_iff_exists_p_pow_smul_eq [IsDomain M] [CharP M p] [PerfectRing S p]
    (k : ℕ) (x : WittVector p S) :
    (∀ i < k, x.coeff i = 0) ↔ ∃ y : WittVector p S, p ^ k • y = x := by sorry

lemma isReductionMod_constantCoeff_and_isCompleteTorsionFree [IsDomain M] [CharP M p]
    [PerfectRing S p] :
    IsReductionMod p (constantCoeff : WittVector p S →+* S) ∧
    IsCompleteTorsionFree (WittVector p S) ∧
    RingHom.ker (constantCoeff : WittVector p S →+* S) = span {↑p} ∧
    ∀ (k : ℕ) (x : WittVector p S),
      (∀ i < k, x.coeff i = 0) ↔ ∃ y : WittVector p S, p ^ k • y = x := by sorry

variable {S M M' L : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
  [Module S M'] [AddCommGroup L] [Module S L] (f : M →ₗ[S] M') {m : ℕ}

lemma pFlat_ne_zero : pFlat ≠ 0 := by sorry

lemma not_isUnit_pFlat : ¬IsUnit pFlat := by sorry

lemma IsReductionMod.lTensor (h_red : IsReductionMod m f) : IsReductionMod m (f.lTensor L) := by sorry

lemma IsReductionMod.bijective_rTensor (h_red : IsReductionMod m f) (h_kills : ∀ y : L, m • y = 0) :
    Bijective (f.rTensor L) := by sorry

lemma tmul_ext {P F : Type*} [AddCommGroup P] [FunLike F (M ⊗[S] L) P]
    [AddMonoidHomClass F (M ⊗[S] L) P] {f g : F}
    (h_tmul : ∀ (m : M) (x : L), f (m ⊗ₜ x) = g (m ⊗ₜ x)) : f = g := by sorry

instance [IsDomain S] [IsBezout S] [IsTorsionFree S L] : Flat S L := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "L", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.37", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.54", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.57", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.73", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.76", "inst._@.Lib.PadicComparison.Descent.TestCategory.3043483362._hygCtx._hyg.79"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isTorsionFree_of_dvd_pow [IsDomain S] {π : S} (hπ_reg : IsSMulRegular L π)
    (h_dvd : ∀ {t : S}, t ≠ 0 → ∃ n : ℕ, t ∣ π ^ n) : IsTorsionFree S L := by sorry

lemma isSMulRegular_tensor_of_flat_mod {O : Type} [CommRing O] [Algebra S O] [Module O M']
    [IsScalarTower S O M'] [Flat O M'] (hO_red : IsReductionMod m (Algebra.linearMap S O))
    (hf_red : IsReductionMod m f) (hM_reg : IsSMulRegular M m) (hL_reg : IsSMulRegular L m) :
    IsSMulRegular (L ⊗[S] M) m := by sorry

end ReductionModP

end New.Variety

end
