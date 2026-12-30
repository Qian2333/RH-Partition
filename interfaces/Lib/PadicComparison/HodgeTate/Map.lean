import Lib.PadicComparison.Primitive.PeriodCoefficients

noncomputable section

namespace New.Variety

section HodgeTatePairs

open CategoryTheory HodgeTest TrivSqZeroExt ExteriorAlgebra AddCommGrpCat TotalH thickeningOver
  CommAlgCat CliffordAlgebra

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

structure HodgeTatePair where

  test : PadicTest

  rank : ℕ

variable (X : HodgeTatePair)

namespace HodgeTatePair

abbrev GenericRing : CommAlg k := genericOver X.test

seal PadicTest.genericAlg in

@[simps] instance : Category HodgeTatePair := by
  refine' @Category.mk _ {
    Hom X Y := Σ f : X.test ⟶ Y.test, (Fin X.rank → X.GenericRing)
      →ₛₗ[((genericOver.map f).hom : X.GenericRing →+* Y.GenericRing)] Y.GenericRing ×
      (Fin Y.rank → Y.GenericRing),
    id _ := ⟨𝟙 _, ⟨(0, ·), by simp⟩, by simp⟩
    comp f g := ⟨f.1 ≫ g.1, ⟨fun m ↦ (genericOver.map g.1 (f.2 m).1, 0) + g.2 (f.2 m).2, by
      simp [add_add_add_comm]⟩, by simp⟩} ..
  all_goals
    intros
    exact congr(⟨_, $(by ext <;> simp [add_assoc])⟩)

abbrev testMap {X Y : HodgeTatePair} (f : X ⟶ Y) : X.test ⟶ Y.test := f.1

abbrev moduleMap {X Y : HodgeTatePair} (f : X ⟶ Y) :
    (Fin X.rank → X.GenericRing) →ₛₗ[((genericOver.map (testMap f)).hom :
      X.GenericRing →+* Y.GenericRing)] Y.GenericRing × (Fin Y.rank → Y.GenericRing) :=
  f.2

def toTest : HodgeTatePair ⥤ PadicTest := CategoryTheory.Functor.mk test (·.1)

def toHodgeTest : HodgeTatePair ⥤ HodgeTest k := by
  refine ⟨(⟨·.GenericRing, _⟩), (⟨_, .snd .. ∘ₛₗ ·.2⟩), ?_, ?_⟩
  all_goals
    intros
    apply HodgeTest.hom_ext <;> aesop

abbrev PairRing :
    Subalgebra k (thickeningOver.obj X.test ×
      TrivSqZeroExt (genericOver.obj X.test) (Fin X.rank → X.GenericRing)) :=
  (thickeningOver.proj X.test).hom'.pullback
    (fstHom k (genericOver.obj X.test) (Fin X.rank → X.GenericRing))

abbrev PairRing.base {X : HodgeTatePair} (x : X.PairRing) : thickeningOver.obj X.test := x.val.1

abbrev PairRing.sqZero {X : HodgeTatePair} (x : X.PairRing) :
    TrivSqZeroExt (genericOver.obj X.test) (Fin X.rank → X.GenericRing) :=
  x.val.2

lemma proj_map_fst {X Y : HodgeTatePair} (f : X ⟶ Y) (x : X.PairRing) :
    thickeningOver.proj Y.test (thickeningOver.map (testMap f) (PairRing.base x)) =
      genericOver.map (testMap f) (PairRing.sqZero x).fst := by sorry

seal PadicTest.genericAlg in

lemma map_base_add_mulMu_mul {X Y : HodgeTatePair} (f : X ⟶ Y) (x y : X.PairRing) :
    thickeningOver.map (testMap f) (PairRing.base (x * y)) +
        thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero (x * y)).snd).fst =
      (thickeningOver.map (testMap f) (PairRing.base x) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero x).snd).fst) *
        (thickeningOver.map (testMap f) (PairRing.base y) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero y).snd).fst) := by sorry

seal PadicTest.genericAlg in

lemma map_fst_add_mulMu_add {X Y : HodgeTatePair} (f : X ⟶ Y) (x y : X.PairRing) :
    thickeningOver.map (testMap f) (PairRing.base (x + y)) +
        thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero (x + y)).snd).fst =
      (thickeningOver.map (testMap f) (PairRing.base x) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero x).snd).fst) +
        (thickeningOver.map (testMap f) (PairRing.base y) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero y).snd).fst) := by sorry

seal PadicTest.genericAlg in

def pairAlg : HodgeTatePair ⥤ CommAlg k where
  obj X := CommAlgCat.of k X.PairRing
  map {X Y} f := CommAlgCat.ofHom <| AlgHom.codRestrict
    (AlgHom.prod
      { toFun (x : X.PairRing) :=
          thickeningOver.map f.1 x.1.1 + thickeningOver.mulMu Y.test (f.2 x.1.2.snd).fst
        map_one' := by simp
        map_mul' := map_base_add_mulMu_mul f
        map_zero' := by simp
        map_add' := map_fst_add_mulMu_add f
        commutes' r := by simp [algebraMap_eq_inl'] }
      (((toHodgeTest ⋙ HodgeTest.sqZeroExt).map f).1.comp (AlgHom.pullbackSnd ..)))
    Y.PairRing
    fun x ↦ (map_add ..).trans ((add_eq_left.2 (proj_mulMu ..)).trans (proj_map_fst f x))
  map_id X := by ext : 4 <;> simp <;> rfl
  map_comp f g := by
    ext : 4
    ·
      change _ = thickeningOver.map _ (_ + _) + _
      simp [← map_mulMu, add_assoc]
      rfl
    · simp
      rfl

def toSqZero : pairAlg ⟶ toHodgeTest ⋙ HodgeTest.sqZeroExt where
  app _ := CommAlgCat.ofHom (AlgHom.pullbackSnd ..)

def toGeneric : pairAlg ⟶ toTest ⋙ genericOver := toSqZero ≫ {app _ := baseProj _}

abbrev formCoeff : HodgeTatePair ⥤ AddCommGrpCat := toHodgeTest ⋙ hodgeCoeff

abbrev scalarCoeff : HodgeTatePair ⥤ AddCommGrpCat := toTest ⋙ genericCoeff

instance : CoeffAction k scalarCoeff :=
  ⟨.comp ⟨(restrictAlong _).mapEnd _, rfl, by tauto⟩ CoeffAction.act⟩

seal PadicTest.genericAlg in

def contractionCocycle : Cocycle formCoeff formCoeff where
  component f := uliftFunctor.map (AddCommGrpCat.ofHom (contraction f.2).toAddMonoidHom)
  cocycle_comp f g := by

    have h_chain x :
        contraction (f ≫ g).2 x =
          exteriorMapSnd g.2 (contraction f.2 x) + contraction g.2 (exteriorMapSnd f.2 x) ∧
        exteriorMapSnd (f ≫ g).2 x = exteriorMapSnd g.2 (exteriorMapSnd f.2 x) := by
      induction x using left_induction <;> simp_all [Algebra.algebraMap_eq_smul_one,
        mul_add] <;> module
    exact ext fun x ↦ congrArg ULift.up (h_chain x.1).1

def contractionPow : ℕ → TotalH formCoeff scalarCoeff

  | 0 => TotalH.homClass
      { app X := uliftFunctor.map <| AddCommGrpCat.ofHom
          (@algebraMapInv (toHodgeTest.obj X).baseAlg _
            ((toHodgeTest.obj X).Index → X.GenericRing) ..).toAddMonoidHom
        naturality _ _ f := AddCommGrpCat.ext fun x ↦
          congrArg ULift.up (algebraMapInv_exteriorMap (toHodgeTest.map f).2 x.down) }
  | h + 1 => TotalH.comp contractionCocycle.cohomClass (contractionPow h)

abbrev wedgePairing : abTensor formCoeff formCoeff ⟶ formCoeff :=
  toHodgeTest.whiskerLeft exteriorAlg.mulPairing

seal PadicTest.genericAlg in

lemma act_comp_contractionPow (t : k) (h : ℕ) :
    comp (TotalH.homClass (toHodgeTest.whiskerLeft (End.asHom (CoeffAction.act t))))
      (contractionPow h) =
      t • contractionPow h := by sorry

seal PadicTest.genericAlg in

lemma scaleModule_comp_contractionPow (t : k) (h : ℕ) :
    pullbackAlong (toHodgeTest.whiskerLeft (scaleModule t hodgeCoeff)) (contractionPow h) =
      t ^ h • contractionPow h := by sorry

end HodgeTatePair

end HodgeTatePairs

section HodgeTateMap

open CategoryTheory Abelian TensorProduct AddCommGrpCat TotalH HodgeTatePair Finset ExteriorAlgebra

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)}

abbrev PairH (N : CommAlg k ⥤ AddCommGrpCat) : Type 2 := TotalH (pairAlg ⋙ N) scalarCoeff

def hodgeTateMap {q : ℕ} (h : ℕ) : HodgeH N q →ₗ[k] PairH N where
  toFun x := comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull
    (Functor.whiskerRight toSqZero N) q x).toTotalH (contractionPow h)
  map_add' := by simp

  map_smul' := by
    simp [← comp_smul, ← act_comp_contractionPow, comp_assoc_of_eq, of_comp_homClass,
      Comparison.pull, H.map, H.push, Functor.mapExtAddHom, H.smul_eq_push,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

def PairH.map (α : N' ⟶ N) : PairH N →ₗ[k] PairH N' where
  toAddHom := (pullbackAlong (pairAlg.whiskerLeft α)).toAddHom
  map_smul' := comp_smul

def restrictToPairs {n : ℕ} : H (genericOver ⋙ N) genericCoeff n →ₗ[k] PairH N where
  toFun := Ext.toTotalH ∘
    (Comparison.restrict toTest genericCoeff).pull (Functor.whiskerRight toGeneric N) n
  map_add' := by simp
  map_smul' t x := by

    simp [smul_eq_comp, of_comp_homClass, Comparison.pull, H.map, H.push, Functor.mapExtAddHom,
      H.smul_eq_push, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rfl

lemma restrictToPairs_map {n : ℕ} (α : N' ⟶ N) (x : H (genericOver ⋙ N) genericCoeff n) :
    restrictToPairs (H.map genericCoeff (genericOver.whiskerLeft α) n x) =
      PairH.map α (restrictToPairs x) := by sorry

lemma hodgeTateMap_map {q h : ℕ} (α : N' ⟶ N) (x : HodgeH N q) :
    hodgeTateMap h (HodgeH.map α x) = PairH.map α (hodgeTateMap h x) := by sorry

lemma hodgeTateMap_scale {q h : ℕ} (t : k) (x : HodgeH N q) :
    hodgeTateMap h (HodgeH.scale t x) = t ^ h • hodgeTateMap h x := by sorry

def HodgeTatePair.cross {M L : AbFunctor HodgeTatePair} [HasFlatValues M]
    (y : TotalH L scalarCoeff) :
    TotalH M scalarCoeff →ₗ[k] TotalH (abTensor M L) scalarCoeff where
  toFun x :=
    (x.cup y).comp
      (TotalH.homClass (toTest.whiskerLeft
        (PadicTest.genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing))
  map_add' := by simp [TotalH.cup, comp_assoc]
  map_smul' t x := by

    simp [smul_eq_comp, cup_comp_homClass_left, comp_assoc]
    repeat erw [← homClass_comp]
    refine congrArg (comp (x.cup y)) (congrArg TotalH.homClass ?_)
    exact abTensor_hom_ext fun _ _ _ ↦ congrArg _ (smul_mul_assoc ..)

set_option backward.isDefEq.respectTransparency false

def HodgeTatePair.tensorContractionCocycle :
    Cocycle (abTensor formCoeff formCoeff)
      (piAbFunctor fun _ : Bool ↦ abTensor formCoeff formCoeff) where
  component f :=
    ofHom <|
      .pi fun b ↦
        (cond b (abTensorMap (contractionCocycle.component f) (formCoeff.map f))
          (abTensorMap (formCoeff.map f) (contractionCocycle.component f))).hom
  cocycle_comp f g :=
    addCommGrp_tensor_hom_ext <| by
      simp [funext_iff, contractionCocycle.cocycle_comp, add_tmul, tmul_add, piAbFunctor,
        abTensor, Functor.curryObj]

lemma HodgeTatePair.cup_comp_tensorContractionCocycle_π_true {a : ℕ}
    {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContractionCocycle.cohomClass).comp
        (.homClass (piAbFunctor.π _ true)) =
      .cup (x.toTotalH.comp contractionCocycle.cohomClass) y := by sorry

lemma HodgeTatePair.cup_comp_tensorContractionCocycle_π_false {a : ℕ}
    {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContractionCocycle.cohomClass).comp
        (.homClass (piAbFunctor.π _ false)) =
      (-1) ^ a • .cup x.toTotalH (y.comp contractionCocycle.cohomClass) := by sorry

lemma HodgeTatePair.tensorContractionCocycle_comp_wedgePairing :
    (tensorContractionCocycle (p := p) (k := k)).cohomClass.comp (.homClass
        ((piAbFunctor.π _ false ≫
              abTensor.map (toHodgeTest.whiskerLeft (HodgeTest.scaleModule (-1 : k) _)) _ +
            piAbFunctor.π _ true) ≫ wedgePairing)) =
      pullbackAlong wedgePairing contractionCocycle.cohomClass := by sorry

lemma HodgeTatePair.contractionPow_cup {a : ℕ} {M L : AbFunctor HodgeTatePair} [HasFlatValues M]
    (l : ℕ) (x : H M formCoeff a) (y : TotalH L formCoeff) :
    comp (TotalH.cup x.toTotalH y) (pullbackAlong wedgePairing (contractionPow l)) =
      ∑ h ∈ range (l + 1), l.choose h • (-1 : k) ^ ((a + h) * (l - h)) •
        cross (comp y (contractionPow (l - h))) (comp x.toTotalH (contractionPow h)) := by sorry

lemma hodgeTateMap_cup {n a b : ℕ} [HasFlatValues N] (x : HodgeH N a) (y : HodgeH N' b)
    (e : b + a = n) (l : ℕ) :
    hodgeTateMap l (N := abTensor N N') (cup exteriorAlg.mulPairing x y e) =
      ∑ h ∈ range (l + 1),
        (l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross (hodgeTateMap (l - h) y))
          (hodgeTateMap h x) := by sorry

end HodgeTateMap

section HodgeTateRestriction

open CategoryTheory Function TrivSqZeroExt Pi thickeningOver EtaleChart HodgeTatePair TotalH
  Comparison DirectSum Ideal

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

def PairRestrictBijective (N : CommAlg k ⥤ AddCommGrpCat) : Prop :=
  (Comparison.restrict HodgeTatePair.toTest genericCoeff).IsBijective (N := genericOver ⋙ N)
    (Functor.whiskerRight toGeneric N)

lemma PairRestrictBijective.injective_restrictToPairs {N : CommAlg k ⥤ AddCommGrpCat} {n : ℕ}
    (hN : PairRestrictBijective N) :
    Function.Injective (restrictToPairs (p := p) (k := k) (N := N) (n := n)) := by sorry

lemma HodgeTatePair.exists_contractionPow_eq_directSum_of (h : ℕ) :
    ∃ y : H formCoeff scalarCoeff h, contractionPow (p := p) (k := k) h = DirectSum.of _ h y := by sorry

lemma PairRestrictBijective.exists_hodgeTateMap_eq {N : CommAlg k ⥤ AddCommGrpCat} {q : ℕ}
    (hN : PairRestrictBijective N) (h : ℕ) (x : HodgeH N q) :
    ∃ ξ : H (genericOver ⋙ N) genericCoeff (q + h),
      hodgeTateMap h x = restrictToPairs (n := q + h) ξ := by sorry

lemma HodgeTatePair.existsUnique_hom (A D : HodgeTatePair) (f : A.test ⟶ D.test)
    (v : Fin A.rank → D.GenericRing × (Fin D.rank → D.GenericRing)) :
    ∃! g : A ⟶ D, (∀ i : Fin A.rank, moduleMap g (single i 1) = v i) ∧ testMap g = f := by sorry

lemma HodgeTatePair.isSquareZero_toGeneric (A : HodgeTatePair) : IsSquareZero (toGeneric A) := by sorry

lemma hasPartitions_genericCoeff : HasPartitions PadicTest.ringFunctor (genericCoeff (p := p)) := by sorry

lemma HodgeTatePair.hasPartitions_scalarCoeff :
    HasPartitions (HodgeTatePair.toTest ⋙ PadicTest.ringFunctor)
      (scalarCoeff (p := p) (k := k)) := by sorry

lemma IsChartCovered.pairRestrictBijective {n : ℕ} {X : CommAlg k ⥤ Type 1}
    [h : IsChartCovered n X] :
    PairRestrictBijective (freeAb X) := by sorry

end HodgeTateRestriction

end New.Variety

end
