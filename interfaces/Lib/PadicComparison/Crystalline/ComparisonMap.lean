import Lib.PadicComparison.Crystalline.DividedPowerEnvelope
import Lib.PadicComparison.Primitive.PeriodCoefficients

noncomputable section

namespace New.Variety

section CrystallinePeriod

open CategoryTheory Ideal Quotient Period Amax WittVector Algebra Lift

variable {p : ℕ} [ThePrime p]

instance : Module.Flat Amax Bmax := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Crystalline.ComparisonMap.1426725481._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev crysPeriodCoeff : AbFunctor (CrysTest Amax) :=
  moduleCoeff (asModules (ObjectProperty.ι _) ⋙ tensorWith Bmax Bmax)

class CrysPeriodAlgebra extends Algebra Ainf Amax, IsPeriodRingPair p Amax Bmax where

  p_cube_dvd_mu : (p : Amax) ^ 3 ∣ algebraMap mu

  isUnit_mu : IsUnit (ofId Amax Bmax (algebraMap mu))

def integersToPdQuotient [h : CrysPeriodAlgebra] : OC →+* Amax ⧸ pdIdeal Amax :=

  RingHom.liftOfSurjective theta theta_surjective
    ⟨algebraMap Ainf (Amax ⧸ pdIdeal Amax), fun _ ha ↦
      eq_zero_iff_mem.mpr
        (mem_of_dvd (pdIdeal Amax) (by grw [h.dvd_xi, theta_eq_zero_iff_xi_dvd.mp ha])
          h.p_mem_pdIdeal)⟩

lemma integersToPdQuotient_untilt [h : CrysPeriodAlgebra] (t : OFlat) :
    integersToPdQuotient t.untilt = h.algebraMap (teichmuller p t) := by sorry

lemma exists_crysPeriodAlgebra {N : ℕ} {y : OC} (hy : ↑p ∣ y ^ N) :
    ∃ h : CrysPeriodAlgebra,

      IsScalarTower ℤ_[p] Ainf Amax ∧

      (∀ (m : FrobGal) (a : Ainf), m • h.algebraMap a = h.algebraMap (m • a)) ∧

      integersToPdQuotient y = 0 := by sorry

end CrystallinePeriod

section CrystallineEtale

open CategoryTheory ConcreteCategory Ideal Function Period ObjectProperty CommAlgCat ULift RingHom
  PadicTest
open WittVector hiding map_surjective

variable {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]

def crysThickening : PadicTest ⥤ CrysTest Amax :=
  ObjectProperty.lift _ (tilt ⋙ periodAlg Amax) fun c : PadicTest ↦
    isCompleteTorsionFree_completion
      (isSMulRegular_tensor_witt h.regular c.isPerfectTorsionFree_tilt)

def toPdReduction :
    ObjectProperty.ι _ ⋙ restrictAlg Ainf Amax ⟶
      pdReduction integersToPdQuotient ⋙ restrictAlg Ainf OC where
  app E :=
    CommAlg.homOfRingHom (pdQuotientMk _) fun a ↦ by

      erw [eq_comm, RingHom.comp_apply, RingHom.comp_apply, liftOfSurjective_comp_apply]
      rfl

@[irreducible]
def testToPdReduction : algFunctor ⟶ crysThickening ⋙ pdReduction integersToPdQuotient :=

  let toAm :=
    baseChangeTranspose wittFunctor (periodAlg Amax)
      (wittFunctor.whiskerLeft ((algBaseChange Amax).whiskerLeft (algCompletion.of Amax p)))

  thetaIso.inv ≫
    (baseChangeTranspose ..).invFun
      (tilt.whiskerLeft toAm ≫ by exact crysThickening.whiskerLeft toPdReduction)

lemma testToPdReduction_theta (c : PadicTest) (x : WittVector p (PreTilt c.ProdRing p)) :
    testToPdReduction c (fontaineTheta c.ProdRing p x) = Quot.mk _ (.of _ _ (1 ⊗ₜ x)) := by sorry

def HasCrysComparison : CommAlg OC ⥤ Type 1 → Prop :=
  (Comparison.restrict crysThickening crysPeriodCoeff).IsBijectiveOn testToPdReduction

lemma bijective_comp_toPdReduction_app (E : CrysTest Amax) (b : CommAlg OFlat) [PerfectRing b p] :
    Bijective fun g : wittFunctor.obj b ⟶ (restrictAlg Ainf Amax).obj E.obj ↦
      g ≫ toPdReduction.app E := by sorry

open scoped TensorProduct in

lemma hasCrysComparison_of_witt (b : FullSubcategory IsPerfectTorsionFree)
    {T : CommAlg (WittVector p OFlat)} (k : T ⟶ wittFunctor.obj b.obj)
    (hk : IsCompletionBijective p k.hom.toLinearMap) :
    HasCrysComparison (restrictAlg Ainf OC ⋙ reprBy T) := by sorry

omit h in
open AddMonoidAlgebra Algebra TensorProduct AlgebraMonoidAlgebra in

private lemma exists_isCompletionBijective_witt_tensor (G : Type) [AddCommMonoid.{0} G]
    [Module ℚ≥0 G] (T : CommAlg Ainf[G]) [Etale Ainf[G] T] [Algebra Ainf T]
    [IsScalarTower Ainf Ainf[G] T]
    (h_perf : PerfectRing (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)) p) :
    ∃ k : CommAlgCat.of Ainf T ⟶ wittFunctor.obj (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)),
      IsCompletionBijective p k.hom.toLinearMap := by sorry

open AddMonoidAlgebra Algebra TensorProduct AlgebraMonoidAlgebra in

lemma hasCrysComparison_of_etale (G : Type) [AddCommMonoid.{0} G] [Module ℚ≥0 G] (B : CommAlg OC)
    [Algebra OC[G] B] [IsScalarTower OC OC[G] B] [Etale OC[G] B] :
    HasCrysComparison (reprBy B) := by sorry

end CrystallineEtale

section CrystallineLines

open Nat AddMonoidAlgebra CategoryTheory Function Period SModEq WittVector NNRat Envelope

variable {p : ℕ} [ThePrime p]

lemma CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {a : ℚ≥0} (ha : 1 < a.den) :
    ↑p * (algebraMap Ainf Amax (teichmuller p (epsPowNNRat (Multiplicative.ofAdd a))) - 1) ∣
      algebraMap Ainf Amax mu := by sorry

private def _root_.NNRat.equivIcoProdNat : ℚ≥0 ≃ Set.Ico (0 : ℚ≥0) 1 × ℕ where
  toFun c := (⟨c - ⌊c⌋₊, by simp [tsub_lt_iff_left, floor_le, lt_floor_add_one]⟩, ⌊c⌋₊)
  invFun := fun (a, n) ↦ a + n
  left_inv := by aesop_cat (add simp floor_le)
  right_inv := by aesop_cat (add simp [floor_add_natCast, floor_le])

private abbrev lineGen {A : CrysTest Amax} (t : A.obj) : A.obj[ℚ≥0] := single 0 t - single 1 1

private abbrev lineEnvelope {A : CrysTest Amax} (t : A.obj) : CrysTest Amax :=
  Envelope _ {lineGen t}

private abbrev lineEnvelope.incl {A : CrysTest Amax} (t : A.obj) : A ⟶ lineEnvelope t :=
  ⟨CommAlgCat.ofHom (Algebra.algHom ..)⟩

private abbrev lineEnvelope.var {A : CrysTest Amax} (t : A.obj) :
    Multiplicative ℚ≥0 →* (lineEnvelope t).obj :=
  (algebraMap A.obj[ℚ≥0] (lineEnvelope t).obj).toMonoidHom.comp (of A.obj ℚ≥0)

private lemma pdQuotientMk_lineEnvelope_var_ofAdd_one {A : CrysTest Amax} (t : A.obj) :
    pdQuotientMk (lineEnvelope t).obj (lineEnvelope.var t (.ofAdd 1)) =
      pdQuotientMk (lineEnvelope t).obj (algebraMap A.obj (lineEnvelope t).obj t) := by sorry

private abbrev lineEnvelope.point [CrysPeriodAlgebra] {A : CrysTest Amax} (t : A.obj) :
    (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩)
      (lineEnvelope t) :=
  ⟨(⟨(pdQuotientMk _).toMonoidHom.comp (lineEnvelope.var t)⟩, ⟨lineEnvelope.incl t⟩),
    congrArg ULift.up (pdQuotientMk_lineEnvelope_var_ofAdd_one t)⟩

private lemma bijective_pointMap_lineEnvelope_point [CrysPeriodAlgebra]
    {A : CrysTest Amax} (t : A.obj) (B : CrysTest Amax) :
    Bijective (pointMap (lineEnvelope.point t) B) := by sorry

private lemma koszulExact_lineEnvelope {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {A : CrysTest Amax} {t : A.obj} (ht : IsUnit (pdQuotientMk A.obj t))
    (γ : lineEnvelope t ⟶ lineEnvelope t)
    (hγ_fix : (lineEnvelope.incl t ≫ γ).hom.hom = (lineEnvelope.incl t).hom.hom)
    (hγ_v : MonoidHom.comp γ.hom.hom (lineEnvelope.var t) =
      (algebraMap Amax (lineEnvelope t).obj).toMonoidHom.comp
        ((algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)) *
        lineEnvelope.var t) :
    KoszulExact (crysPeriodCoeff.map (lineEnvelope.incl t)) (crysPeriodCoeff.map γ) := by sorry

lemma compatibleRootsAreLines_crysTest {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines crysPeriodCoeff (pdReduction integersToPdQuotient) := by sorry

end CrystallineLines

section CrystallineChart

open CategoryTheory AddMonoidAlgebra CommRingCat RingHom TensorProduct Function
  Algebra.TensorProduct MvPolynomial Fin Comparison TimesBNat Functor ULift

variable {p : ℕ} [ThePrime p]

lemma IsClosedClass.of_prod_nat {C : Type 1} [Category C] {P : (TimesBNat C ⥤ Ab) → Prop}
    (hP : IsClosedClass P) {Y : TimesBNat C ⥤ Type 1}
    (h : P (freeAb (MonoidalCategory.tensorObj (TimesBNat.fst C ⋙ incl C ⋙ Y) natWithShift))) :
    P (freeAb Y) := by sorry

variable {C C' : Type 1} [Category C] [Category C']
  {F : AbFunctor C} {F' : AbFunctor C'} {c : Comparison (C := C) (C' := C') F F'}
  {ψ : C ⥤ CommAlg OC} {ψ' : C' ⥤ CommAlg OC} {η : ψ' ⟶ c.functor ⋙ ψ} in

lemma Comparison.IsBijective.isBijectiveOn_of_compatibleRoots {n : ℕ} {U : CommAlg OC ⥤ Type 1}
    {T : CommAlg OC} (h_lines : CompatibleRootsAreLines F ψ)
    (h_lines' : CompatibleRootsAreLines F' ψ')
    (hT : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶ underlyingSet))
    (x : (fun X : Type 1 ↦ X) (U.obj T))
    (r : Fin n → Multiplicative ℚ≥0 →* T)
    (h_unit : ∀ (i : Fin n) (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A)),
      IsUnit (t i A y).down)
    (h_root : ∀ i : Fin n, ⟨r i (Multiplicative.ofAdd 1)⟩ = t i T x)
    (h_rep : ∀ (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A))
      (s : Fin n → Multiplicative ℚ≥0 →* A),
      (∀ i : Fin n, ⟨s i (Multiplicative.ofAdd 1)⟩ = t i A y) →
      ∃! f : (reprBy T).obj A,
        pointMap x A f = y ∧ ∀ i : Fin n, MonoidHom.comp f.down.hom (r i) = s i) :
    c.IsBijectiveOn η U := by sorry

lemma compatibleRootsAreLines_padicTest [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines (crysThickening ⋙ crysPeriodCoeff) PadicTest.algFunctor := by sorry

lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R : Type} [CommRing R] [Algebra R OC] {d : ℕ}
    {B : CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i : Fin d, IsUnit (t i)) :
    HasCrysComparison (restrictAlg R OC ⋙ reprBy B) := by sorry

end CrystallineChart

section CrystallineClasses

open CategoryTheory ObjectProperty TensorProduct Ideal Function Functor Period Submodule LinearEquiv
  IsDiscreteValuationRing MvPolynomial Comparison H Module Abelian Flat LinearMap Quotient Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

lemma HasFlatBaseChange.pdReduction_reprBy (G : CommAlg (S ⧸ pdIdeal S)) :
    HasFlatBaseChange (freeAb.obj (pdReduction (RingHom.id (S ⧸ pdIdeal S)) ⋙ reprBy G)) := by sorry

lemma hasFlatBaseChange_freeAb_pdReduction_of_isCharting (hV : IsCharting V) :
    HasFlatBaseChange (freeAb.obj (pdReduction r ⋙ V.toFunctor)) := by sorry

section

variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  {A K : Type} [CommRing A] [CommRing K] {L : C' ⥤ C} {U : C ⥤ C'} (adj : L ⊣ U) (φ : C'' ⥤ C)
  (Θ : C ⥤ CommAlg A)

private def counitCoeff :
    (φ ⋙ U) ⋙ (L ⋙ Θ) ⋙ asModules (𝟭 (CommAlg A)) ⟶ asModules (φ ⋙ Θ) :=
  φ.whiskerLeft (whiskerRight adj.counit (asModules Θ))

private lemma coeffCompBijective_counitCoeff (G : ModuleCat A ⥤ ModuleCat K) {Y : C' ⥤ Type 1}
    {Y'' : C'' ⥤ Type 1} (v : Y'' ⟶ (φ ⋙ U) ⋙ Y)
    (hv : (Comparison.restrict φ (moduleCoeff (asModules Θ ⋙ G))).IsBijective
      (freeAbMap (Y := U ⋙ Y) v)) :
    CoeffCompBijective (counitCoeff adj φ Θ) (freeAbMap v) G := by sorry

end

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

abbrev crysComparison :
    Comparison (moduleCoeff (asModules (ι fun (A : CommAlg S) ↦ IsCompleteTorsionFree A)))
      (moduleCoeff (asModules (crysThickening ⋙
        ι fun (A : CommAlg Amax) ↦ IsCompleteTorsionFree A) ⋙ tensorWith Bmax Bmax)) :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
    (tensorWith.mk Bmax (1 : Bmax) (asModules (crysThickening ⋙ ι _)))

def toCrysPoints :
    PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor ⟶
      (crysThickening ⋙ CrysTest.restrictScalars S) ⋙ pdReduction r ⋙ V.toFunctor :=

  (whiskerRight (whiskerRight testToPdReduction (restrictAlg R OC) ≫ crysThickening.whiskerLeft i)
    V.toFunctor :)

private def crysBaseChange [Module.Flat S Amax] : CrysTest S ⥤ CrysTest Amax :=
  lift (fun B ↦ IsCompleteTorsionFree B.1) (ι _ ⋙ algBaseChange Amax ⋙ algCompletion Amax p)
    fun D ↦
      isCompleteTorsionFree_completion fun _ _ h_smul ↦
        D.property.isSMulRegular_natCast.lTensor _ (mod_cast h_smul)

private def toCrysBaseChange [Module.Flat S Amax] :
    ((ι _ ⋙ algBaseChange Amax) ⋙ 𝟭 (CommAlg Amax) : CrysTest S ⥤ CommAlg Amax) ⟶
      crysBaseChange ⋙ ι _ :=
  (ι _ ⋙ algBaseChange _).whiskerLeft (algCompletion.of ..)

private def crysBaseChangeAdj [Module.Flat S Amax] :
    crysBaseChange (S := S) ⊣ CrysTest.restrictScalars S := by

  have bij_cpl (A : CrysTest S) (B : CrysTest Amax) :
      Bijective fun g : (crysBaseChange.obj A).obj ⟶ B.obj ↦ toCrysBaseChange.app A ≫ g :=
    (isCompletionBijective_completion (B := (algBaseChange Amax).obj A.obj)).comp_bijective
      (toCrysBaseChange.app A) B.property.complete
  let homEquiv (A : CrysTest S) (B : CrysTest Amax) :
      (crysBaseChange.obj A ⟶ B) ≃ (A ⟶ (CrysTest.restrictScalars S).obj B) :=

    .trans (.mk _ .mk) <| .trans (.ofBijective _ (bij_cpl A B)) <|
      (algBaseChangeAdj.homEquiv ..).trans (.mk (fun f ↦ ⟨f⟩) fun f ↦ f.hom)
  refine .mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f ↦ (homEquiv ..).surjective.forall.2 fun g ↦ ?_
      homEquiv_naturality_right := fun _ _ ↦ rfl }

  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  ext
  exact congrArg _ (toCrysBaseChange.naturality_apply f (1 ⊗ₜ _))

attribute [-instance] addCommGroupH in

private lemma bijective_pullₗ_toCrysBaseChange [IsDomain S] [IsDiscreteValuationRing S]
    [Module.Flat S Amax] (hS : IsCompleteTorsionFree S) (hp : Irreducible (p : S))
    {N : CrysTest S ⥤ Ab} (hN : HasFlatBaseChange N)
    (h_fin : ∀ m : ℕ, Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff ((crysBaseChange ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) m))
    (n : ℕ) :
    Bijective (pullₗ (φ := 𝟭 (CrysTest S)) (Φ := asModules (ι _) ⋙ tensorWith Amax Amax)
      (Φ' := asModules (crysBaseChange ⋙ ι _)) (N := N)
      (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) (𝟙 N) n) := by sorry

attribute [-instance] addCommGroupH in

lemma span_range_crysComparison_pull_eq_top (hi_iso : IsIso i) [IsDomain S]
    [IsDiscreteValuationRing S] (hS : IsCompleteTorsionFree S) (hV : IsCharting V)
    (hp : Irreducible (p : S))
    (h_fin : ∀ n : ℕ,
      Module.Finite Bmax
        (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n))
    (n : ℕ) :
    Submodule.span Bmax
      (Set.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤ := by sorry

end CrystallineClasses

end New.Variety

end
