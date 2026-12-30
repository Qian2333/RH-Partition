import Lib.Cohomology.SmoothBaseChange

namespace New.Variety

open CategoryTheory TensorProduct Functor Period AlgebraTensorModule AlgebraicGeometry TotalH
  Function PadicTest Abelian.Ext ConcreteCategory Comparison DirectSum ULift CommRingCat Over

variable {p : ℕ} [ThePrime p]
  {M : ModuleCat OFlat} {R : CommRingCat}
  (Ω : Type) [Field.{0} Ω] [Algebra R Ω] [Algebra Ω ℂ_[p]]

lemma PadicTest.bijective_generic_points {Y : Over (Spec R)} [IsProper Y.hom] (c : PadicTest)
    {a b r w} :
    Bijective
      ((uliftYoneda.{1} Y).map
        (.op (X := .mk b) (Y := .mk a)
          ⟨Spec.map (ofHom (algebraMap c.ProdRing c.GenericRing)), r, w⟩)) := by sorry

noncomputable def toGenericPoints [Algebra R OC]
    (he : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r) (Y : Over (Spec R)) :
    testPoints Y ⟶ genericTestOver Ω ⋙ ObjectProperty.ι _ ⋙ algPointsOf Ω R Y :=
  whiskerRight (H := genericAlg ⋙ restrictAlg Ω (ℂ_[p]) ⋙ restrictAlg R Ω)
    { app c :=
        CommAlg.homOfRingHom (algebraMap c.ProdRing c.GenericRing) fun r ↦
          (he r ▸ c.genericStructureMap_coe ((algebraMap R OC) r)).symm
      naturality := by
        intros
        ext
        exact (mapGeneric_algebraMap ..).symm }
    (algPointsOf R R Y)

set_option backward.isDefEq.respectTransparency false

lemma ComparedTheory.isFiniteLerayHirsch_freeAb_iff_relFreeAb {ℓ : ℕ} {Ω : Type} {C : Type 1}
    [Field Ω] [InvertsPrime Ω ℓ]
    [Category.{0, 1} C] {g : C ⥤ TestOver Ω} (D : ComparedTheory g) {X : TestOver Ω ⥤ Type 1} :
    D.IsFiniteLerayHirsch (freeAb X) ↔ D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre X)) := by sorry

omit [ThePrime p] [Algebra Ω ℂ_[p]] in

lemma hasFlatBaseChange_algPointsOf [InvertsPrime Ω p] (Y : Over (Spec R)) [IsProper Y.hom] :
    HasFlatBaseChange
      (freeAb (ObjectProperty.ι _ ⋙ algPointsOf Ω R Y) : AbFunctor (TestOver Ω)) := by sorry

omit [ThePrime p] [Algebra Ω ℂ_[p]] in

lemma hasFlatBaseChange_geomPoints [InvertsPrime Ω p] (Y : Over (Spec R)) [IsProper Y.hom] :
    HasFlatBaseChange (freeAb (testIncl ⋙ geomPoints R Ω Y)) := by sorry

noncomputable def tiltReprIsoGenericRepr [IsAbsIntegrallyClosedLocal Ω] :
    tilt ⋙ reprBy (.of OFlat OFlat) ≅ genericTestOver Ω ⋙ reprBy (.ofSelf Ω) :=

  have h_init (A : PadicTest) : Bijective ((toUnit (tilt ⋙ reprBy (.of OFlat OFlat))).app A) :=
    ⟨fun _ _ _ ↦ congrArg ULift.up (CommAlgCat.hom_ext (by ext)), fun _ ↦ ⟨⟨structureMap⟩, rfl⟩⟩
  isoOfAppBijective _ h_init ≪≫ isoWhiskerLeft _
    (isoOfAppBijective _ pointMap_ofSelf_bijective).symm

noncomputable def oFlatLocConstOfSelfIso [IsAbsIntegrallyClosedLocal Ω] :
    CommAlgCat.of OFlat OFlat ≅ (TestOver.toTest Ω ⋙ oFlatLocConst).obj (.ofSelf Ω) :=
  CommAlgCat.isoMk (.ofBijective _ (Algebra.TensorProduct.includeLeft_bijective
    ((bijective_const_of_isDomain (B := .of Ω)).of_comp_left up_injective)))

lemma finite_and_primitive_comparison [IsAlgClosed Ω]
    (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) (Y : Over (Spec R)) [IsCharted Y Ω]
    [IsProper Y.hom] :
    let X := testIncl ⋙ geomPoints R Ω Y

    HasFlatBaseChange (freeAb X) ∧

    (∀ n : ℕ, Finite (H (freeAb X) (locConstCoeff ⟨ZMod p⟩) n)) ∧

    ∀ [Algebra R OC] (he : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r),
      CoeffCompBijective primitiveMap
        (freeAbMap (Y := X)
          (toGenericPoints Ω he Y ≫
            whiskerLeft (genericTestOver Ω) (whiskerLeft _ (algToBaseChange Ω Y))))
        (tensorCoeff M) := by sorry

end New.Variety

section FiniteCohomology

open CategoryTheory ModuleCat.Algebra

namespace New.Variety

variable {p : ℕ} [ThePrime p]
  {R : CommRingCat} [Algebra R Ω]
  {Y : Over (AlgebraicGeometry.Spec R)} [IsCharted (R := R) Y Ω] [AlgebraicGeometry.IsProper Y.hom]

lemma finite_padic_cohomology (n : ℕ) :
    Module.Finite ℤ_[p] (H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) := by sorry

instance {n : ℕ} : Module.Finite ℚ_[p] (ellAdicCohom R Ω n ⟨Y⟩) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Primitive.ComparisonTheorem.712156109._hygCtx._hyg.5", "R", "inst._@.Lib.PadicComparison.Primitive.ComparisonTheorem.712156109._hygCtx._hyg.9", "Y", "inst._@.Lib.PadicComparison.Primitive.ComparisonTheorem.712156109._hygCtx._hyg.18", "inst._@.Lib.PadicComparison.Primitive.ComparisonTheorem.712156109._hygCtx._hyg.23", "n"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma ellAdicCohom.continuous_galoisAction (n : ℕ) (K : Type*) [Field K] [Algebra K Ω] [Algebra R K]
    [IsScalarTower R K Ω] [G : IsProGalois Gal(Ω/K) K Ω]
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) {N : ℕ}
    (l : ellAdicCohom R Ω n ⟨Y⟩ →ₗ[ℚ_[p]] Fin N → PadicAlgCl p) :
    Continuous fun g : Gal(Ω/K) ↦ l (galoisAction R Ω Gal(Ω/K) Y n g x) := by sorry

end New.Variety

end FiniteCohomology
