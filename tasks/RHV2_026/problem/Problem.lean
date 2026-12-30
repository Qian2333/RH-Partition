import Lib.General.Algebra.AbsIntegrallyClosed

noncomputable section

section Defs

open CategoryTheory Functor AddCommGrpCat AddMonoidHom Function Abelian Ext FreeAbelianGroup

namespace New.Variety

variable (C : Type 1)
  {C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {D T : Type*} [Category* D] [Category* T]

scoped instance : CoeFun (D ⥤ T) fun _ ↦ D → T := ⟨obj⟩

scoped instance {F G : D ⥤ T} : CoeFun (F ⟶ G) fun _ ↦ ∀ A : D, F A ⟶ G A := ⟨(·.app)⟩

scoped instance {F : D ⥤ Type _} : CoeFun (Subfunctor F) fun _ ↦ ∀ A : D, Set (F A) := ⟨(·.obj)⟩

abbrev AbFunctor : Type 2 := C ⥤ AddCommGrpCat.{1}

@[reducible]
def HasAbFunctorExt : Prop := HasExt.{2} (AbFunctor C)

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

def cech (m : ℕ) : D ⥤ Type 1 where
  obj A := {e : Fin (m + 1) → E A // ∀ i j : Fin (m + 1), p.app A (e i) = p.app A (e j)}
  map f := ↾fun e ↦ ⟨fun i ↦ E.map f (e.1 i), fun i j ↦ by simp [e.2 i j]⟩

def cech.proj (m : ℕ) (j : Fin (m + 1)) : cech p m ⟶ E where
  app _ := ↾fun e ↦ e.1 j

def sigma : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ Σ i : J, X i A) fun f ↦ ↾fun x ↦ ⟨x.1, (X x.1).map f x.2⟩

def sigma.ι (i : J) : X i ⟶ sigma X where
  app _ := ↾fun x ↦ ⟨i, x⟩

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R : Type*) [Ring R]
  (N F G : AbFunctor C) (n : ℕ) (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

instance : HasAbFunctorExt C := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.Basic.3441271994._hygCtx._hyg.4"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev H : Type 2 := Abelian.Ext N F n

def freeAb : (D ⥤ Type 1) ⥤ D ⥤ Ab.{1} := (whiskeringRight D (Type 1) Ab) free

def liftCoeff (F : C ⥤ Ab.{0}) : AbFunctor C := F ⋙ AddCommGrpCat.uliftFunctor

def reprFunctor : Cᵒᵖ ⥤ C ⥤ Type 1 := uliftCoyoneda.{1} (C := C)

abbrev reprBy (A : C) : C ⥤ Type 1 := reprFunctor ⟨A⟩

abbrev reprMap {A B : C} (f : A ⟶ B) :
    reprFunctor.obj (Opposite.op B) ⟶ reprFunctor.obj (Opposite.op A) := reprFunctor.map f.op

abbrev restrictAlong : (C ⥤ D) ⥤ C' ⥤ D := (whiskeringLeft C' C D) φ

def H.map {N N' : AbFunctor C} (F : AbFunctor C) (α : N' ⟶ N) (n : ℕ) : H N F n →+ H N' F n :=
  (mk₀ α).precomp F n.zero_add

def H.push {F F' : AbFunctor C} (β : F ⟶ F') (n : ℕ) : H N F n →+ H N F' n := (mk₀ β).postcomp N rfl

def H.pushHom : (F ⟶ G) →+ H N F n →+ H N G n :=
  AddMonoidHom.mk' (fun β : F ⟶ G ↦ push N β n) (by simp [push, mk₀_add])

class CoeffAction where

  act : R →+* End F

instance [CoeffAction R F] (n : ℕ) : Module R (H N F n) :=
  (ModuleCat.mkOfSMul
    (.comp (.mk' ((extFunctorObj N n).mapEnd F) fun _ _ ↦ End.ext (extFunctorObj N n).map_add)
      CoeffAction.act)).isModule

def IsCohomEquiv {N N' : AbFunctor C} (α : N' ⟶ N) : Prop := ∀ n : ℕ, Bijective (H.map F α n)

structure Comparison (F' : AbFunctor C') where of ::

  functor : C' ⥤ C

  coeffHom : functor ⋙ F ⟶ F'

abbrev Comparison.id : Comparison F F := of (𝟭 C) (𝟙 F)

def Comparison.pull {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {N : AbFunctor C}
    {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) (n : ℕ) : H N F n →+ H N' F' n :=
  (H.map F' α n).comp
    ((H.push (c.functor ⋙ N) c.coeffHom n).comp ((restrictAlong c.functor).mapExtAddHom N F n))

def toArrowFunctor {T : Type*} [Category* T] :
    CategoryTheory.Arrow (D ⥤ T) ⥤ D ⥤ CategoryTheory.Arrow T :=
  (evaluation D T ⋙ mapArrowFunctor (D ⥤ T) T).flip

def cechFunctor (m : ℕ) : Arrow (C ⥤ Type 1) ⥤ C ⥤ Type 1 :=
  toArrowFunctor ⋙ (whiskeringRight C (Arrow (Type 1)) (Type 1)) (cech Arrow.leftToRight m)

def fibreProd : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ {x : W A × E A // u A x.1 = p A x.2}) fun f ↦
    ↾fun x ↦ ⟨(W.map f x.1.1, E.map f x.1.2), by aesop⟩

def fibreProd.fst : fibreProd u p ⟶ W where
  app _ := ↾fun x ↦ x.1.1

def fibreProd.snd : fibreProd u p ⟶ E where
  app _ := ↾fun x ↦ x.1.2

def pointMap {A : C} (y : Y A) : reprBy A ⟶ Y := uliftCoyonedaEquiv.symm y

def sigma.desc {ι : Type 1} {X : ι → C ⥤ Type 1} (f : ∀ i : ι, X i ⟶ Y) : sigma X ⟶ Y where
  app A := ↾fun x ↦ (f x.1).app A x.2
  naturality := by aesop (add simp sigma)

def _root_.CategoryTheory.Subfunctor.whisker : Subfunctor (φ ⋙ Y) where
  obj A := U (φ A)
  map f := U.map (φ.map f)

def IsCohomDense : Prop :=
  ∀ (A : C) (y : Y A), IsCohomEquiv F (freeAb.map (U.preimage (pointMap y)).ι)

def IsQuotientByElem {A B : C} (e : ι.obj A) π :=
  ι.map (X := A) (Y := B) π e = 0 ∧
  (∀ (B' : C) (f : A ⟶ B'), ι.map f e = 0 → ∃! g : B ⟶ B', π ≫ g = f) ∧
  Surjective (ι.map π) ∧
  RingHom.ker (ι.map π).hom ≤ Ideal.span {e}

structure HasPartitions where

  exists_quotient (A : C) (e : ι.obj A) :
      IsIdempotentElem e → e ≠ 1 → ∃ B π, IsQuotientByElem ι (B := B) e π

  bijective_prod {A B₁ B₂ : C} (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) :
      Bijective (fun x : ι.obj A ↦ (ι.map (Y := B₁) π₁ x, ι.map (Y := B₂) π₂ x)) →
      Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x)

abbrev IsZariskiLocallyTop : Prop :=
  ∀ (A : C) (y : Y.obj A) (m : Ideal (ι.obj A)), Ideal.IsMaximal m →
    ∃ a ∉ m, ∀ (B : C) (f : A ⟶ B), IsUnit (ι.map f a) → Y.map f y ∈ U B

def HasZariskiDescent : Prop :=
  ∀ ⦃Y : C ⥤ Type 1⦄ ⦃U : Subfunctor Y⦄, IsZariskiLocallyTop ι U → IsCohomDense F U

lemma IsZariskiLocallyTop.whisker {ι : C ⥤ CommRingCat} {U : Subfunctor Y}
    (h : IsZariskiLocallyTop ι U) : IsZariskiLocallyTop (φ ⋙ ι) (U.whisker φ) := by sorry

def IsPointwiseSurjective : Prop := ∀ A : C, Surjective (p A)

variable {R φ} {ι : Type} (F : ι → AbFunctor C) {I V V' : Type*} [Fintype I]

abbrev freeAbMap {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} (u : Y' ⟶ φ ⋙ Y) : freeAb Y' ⟶ φ ⋙ freeAb Y :=
  freeAb.map u

def IsComparableRing {A : Type*} [Mul A] (f : A → R) : Prop :=
  ∀ a b : R, ∃ e : A, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a

def Cancels (m : I → ℤ) (v : I → V) : Prop := ∑ i : I, m i • FreeAbelianGroup.of (v i) = 0

lemma Cancels.mono {m : I → ℤ} {v : I → V} {v' : I → V'} (h : Cancels m v)
    (hv : FactorsThrough v' v) : Cancels m v' := by sorry

def piAbFunctor : AbFunctor C :=
  CategoryTheory.Functor.mk _ fun f ↦ ofHom (AddMonoidHom.piMap fun i ↦ ((F i).map f).hom)

def piAbFunctor.π (i : ι) : piAbFunctor F ⟶ F i where
  app _ := ofHom (Pi.evalAddMonoidHom _ i)

abbrev AllBijective {ι : Sort*} {A B : ι → Type*} (f : ∀ i : ι, A i → B i) : Prop :=
  ∀ i : ι, Bijective (f i)

abbrev isoOfAppBijective {C : Type*} [Category C] {P : D → D → Type _} {T : D → Type _}
    [∀ X Y, FunLike (P X Y) (T X) (T Y)] {F G : C ⥤ D} [ConcreteCategory D P]
    [(forget D).ReflectsIsomorphisms] (γ : F ⟶ G) (h : AllBijective fun A : C ↦ γ A) :
    F ≅ G :=
  haveI h_iso : IsIso γ := by
    simpa [γ.isIso_iff_isIso_app, ConcreteCategory.isIso_iff_bijective] using h
  asIso γ

end New.Variety

end Defs

section TestCohomology

open CategoryTheory AlgebraicGeometry PrimeSpectrum Spec ObjectProperty Subfunctor

namespace New.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

class IsAbsIntegrallyClosedLocal extends IsDomain A, IsLocalRing A, IsAbsIntegrallyClosed A

structure IsTest extends IsAbsIntegrallyClosed A where

  isComparableRing : IsComparableRing (· : A → A)

  isReduced : IsReduced A

abbrev TestRing : Type 1 := FullSubcategory (C := CommRingCat.{0}) (IsTest ·)

abbrev testIncl : TestRing ⥤ CommRingCat := ObjectProperty.ι _

abbrev PointFunctor : Type 2 := CommRingCat.{0} ⥤ Type 1

variable {X Y : PointFunctor} (u : X ⟶ Y) {R : CommRingCat} (s : X ⟶ reprBy R) (I : Set R)
  {B : CommRingCat} (φ : R ⟶ B)

def locConstSpec : CommRingCat.{0} ⥤ Ab where
  obj A := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum A) Λ)
  map f :=
    AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom ⟨comap f.hom, continuous_comap f.hom⟩)

def locConstCoeff : AbFunctor TestRing := liftCoeff (testIncl ⋙ locConstSpec Λ)

abbrev mapOnTests : testIncl ⋙ X ⟶ testIncl ⋙ Y := testIncl.whiskerLeft u

abbrev TestCohomology.map :
    (n : ℕ) →
    H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n →+
      H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n :=
  H.map (locConstCoeff Λ) (freeAb.map (mapOnTests u))

abbrev IsTestCohomEquiv : Prop := IsCohomEquiv (locConstCoeff Λ) (freeAb.map (mapOnTests u))

abbrev HasCohomDenseImage : Prop := IsCohomDense (locConstCoeff Λ) (range (mapOnTests u))

def pointsToBase {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R) :
    Scheme.Spec.rightOp ⋙ uliftYoneda.obj X ⟶ reprBy R where

  app B := ↾fun x ↦ ULift.up (Spec.preimage (x.1 ≫ s))
  naturality := by

    delta reprBy reprFunctor
    aesop

def baseRingMap (x : X B) : R ⟶ B := (s B x).down

private lemma reprBy_map_down {B' : CommRingCat} (f : B ⟶ B') (y : (reprBy R).obj B) :
    ((reprBy R).map f y).down = y.down ≫ f := by sorry

@[simp]
lemma baseRingMap_map {B' : CommRingCat} (f : B ⟶ B') (x : X.obj B) :
    baseRingMap s (X.map (X := B) (Y := B') f x) = baseRingMap s x ≫ f := by sorry

def zeroPoints : Subfunctor X :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, baseRingMap s x a = 0}) (by aesop)

def unitPoints : Subfunctor X :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, IsUnit (baseRingMap s x a)}) (by simp_all [IsUnit.map])

abbrev baseChangeOf : CommRingCat ⥤ Type 1 := fibreProd s (reprMap φ)

end New.Variety

end TestCohomology
namespace New.Variety

section TestRings

open IsLocalRing ValuationRing IsLocalization IsAbsIntegrallyClosed LocallyConstant Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

instance : IsAbsIntegrallyClosedLocal K := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.Cohomology.Etale.Basic.3891903859._hygCtx._hyg.18", "inst._@.Lib.Cohomology.Etale.Basic.3891903859._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (V : ValuationSubring K) : IsAbsIntegrallyClosedLocal V := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.Cohomology.Etale.Basic.3468035053._hygCtx._hyg.18", "inst._@.Lib.Cohomology.Etale.Basic.3468035053._hygCtx._hyg.21", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma locallyConstant_mem_of_indicator {Λ : Type*} [AddCommGroup Λ]
    {S : AddSubgroup (LocallyConstant (PrimeSpectrum A) Λ)}
    (h : ∀ (a : Λ) (e : A) (he : IsIdempotentElem e),
      indicator (const (PrimeSpectrum A) a) (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) ∈ S)
    (y : LocallyConstant (PrimeSpectrum A) Λ) : y ∈ S := by sorry

lemma exists_map_dvd_of_mem_map [PreValuationRing A] {J : Ideal A} {x : B}
    (hx : x ∈ Ideal.map f J) : ∃ i ∈ J, f i ∣ x := by sorry

lemma isTest_of_preValuationRing [IsDomain A] [PreValuationRing A] [IsAbsIntegrallyClosed A] :
    IsTest A := by sorry

lemma IsTest.pi {ι : Type*} {R : ι → Type*} [∀ i : ι, CommRing (R i)]
    (h_test : ∀ i : ι, IsTest (R i)) : IsTest (∀ i : ι, R i) := by sorry

lemma IsTest.isComparableRing_of_associated (h : IsTest A)
    (hf : ∀ y : B, ∃ x : A, Associated (f x) y) : IsComparableRing f := by sorry

lemma IsComparableRing.id (h : IsComparableRing f) : IsComparableRing (id : B → B) := by sorry

lemma exists_associated_localization (y : Localization M) :
    ∃ x : A, Associated (algebraMap A (Localization M) x) y := by sorry

lemma IsTest.localization (h : IsTest A) : IsTest (Localization M) := by sorry

lemma IsTest.quotient (h : IsTest A) {J : Ideal A} (hJ : J.IsRadical) : IsTest (A ⧸ J) := by sorry

lemma IsTest.exists_valuationSubring_atPrime (h : IsTest A) (p : Ideal A) [p.IsPrime] :
    let L := Localization.AtPrime p
    IsAbsIntegrallyClosedLocal L ∧ PreValuationRing L ∧
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (O : ValuationSubring K) (_ : Algebra A O),
      IsLocalization.AtPrime O p := by sorry

instance [IsAbsIntegrallyClosedLocal A] : IsAlgClosed (ResidueField A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.Cohomology.Etale.Basic.2640032408._hygCtx._hyg.4", "inst._@.Lib.Cohomology.Etale.Basic.2640032408._hygCtx._hyg.24"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end TestRings

section Functoriality

open CategoryTheory Limits Abelian.Ext Functor Function H ShortComplex ShortExact

variable {D : Type _}
  {C C' C'' : Type 1} [Category D] [Category C] [Category C'] [Category C'']
  {F G N M K : AbFunctor C} {F' G' N' M' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n : ℕ}
  (c : Comparison F F') (c' : Comparison F' F'') (a' : M' ⟶ N') (a : N' ⟶ c.functor ⋙ N)
  (α' : K ⟶ M) (α : M ⟶ N) (β : F ⟶ G) (β' : G ⟶ K) (Ξ : (D ⥤ Ab) ⥤ AbFunctor C')
  {R : Type _} [Ring R]

class abbrev IsExactFunctor :=
  Additive Ξ, PreservesFiniteLimits Ξ, PreservesFiniteColimits Ξ

lemma H.smul_eq_push [CoeffAction R F] (r : R) (x : H N F n) : r • x = push N
  (CoeffAction.act r : End F).asHom n x := by sorry

variable (R)
  {Φ Ψ : (C ⥤ Ab) ⥤ AbFunctor C'} [IsExactFunctor (D := C) (C' := C') Φ] [IsExactFunctor Ψ]
  {Θ : (C' ⥤ Ab) ⥤ AbFunctor C''} [IsExactFunctor (D := C') (C' := C'') Θ] (η : Φ ⟶ Ψ) (x : H N F n)

instance : IsGrothendieckAbelian.{1} (AbFunctor C) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.Basic.709886542._hygCtx._hyg.9"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[induction_eliminator]
lemma H.dimension_shift_induction {P : ∀ {F : AbFunctor C} {n : ℕ}, H N F n → Prop}
    (h₀ : ∀ (F : AbFunctor C) (f : N ⟶ F), P (F := F) (n := 0) (mk₀ f))
    (h : ∀ (S : ShortComplex (AbFunctor C)) (hS : ShortExact S) (n : ℕ) (y : H N S.X₃ n),
      P y → P (y.comp hS.extClass rfl)) :
    P x := by sorry

set_option backward.isDefEq.respectTransparency false

lemma mapExactFunctor_mapExactFunctor :
    (x.mapExactFunctor Φ).mapExactFunctor Θ = x.mapExactFunctor (Φ ⋙ Θ) := by sorry

lemma mapExactFunctor_naturality :
    push (Φ.obj N) (η F) n (x.mapExactFunctor Φ) =
      H.map (Ψ.obj F) (η N) n (x.mapExactFunctor Ψ) := by sorry

namespace H

@[simp]
lemma map_id : map F (𝟙 N) n x = x := by sorry

lemma map_comp : map F (α' ≫ α) n x = map F α' n (map F α n x) := by sorry

lemma push_comp : push N (β ≫ β') n x = push N β' n (push N β n x) := by sorry

def mapHom (F M N : AbFunctor C) (n : ℕ) : (M ⟶ N) →+ H N F n →+ H M F n :=
  AddMonoidHom.mk' (fun α : M ⟶ N ↦ map F α n) (by simp [map, mk₀_add])

lemma map_push : map G α n (push N β n x) = push M β n (map F α n x) := by sorry

def mapₗ (F : AbFunctor C) [CoeffAction R F] (α : M ⟶ N) (n : ℕ) : H N F n →ₗ[R] H M F n :=
  { map F α n with map_smul' r := map_push α (CoeffAction.act r : End F).asHom }

lemma mapExactFunctor_restrictAlong_id : x.mapExactFunctor (restrictAlong (𝟭 C)) = x := by sorry

end H

lemma IsCohomEquiv.of_isIso [IsIso α] : IsCohomEquiv F α := by sorry

lemma Comparison.pull_push (β : c.functor ⋙ G ⟶ G') (γ : F ⟶ G) (γ' : F' ⟶ G')
    (h : whiskerLeft c.functor γ ≫ β = c.coeffHom ≫ γ')
    (α : N' ⟶ { functor := c.functor, coeffHom := β : Comparison G G' }.functor ⋙ N) (x : H N F n) :
    pull ⟨c.functor, β⟩ α n (push N γ n x) = push N' γ' n (c.pull α n x) := by sorry

@[simp]
lemma Comparison.id_pull : (id F).pull α = H.map F α := by sorry

abbrev Comparison.trans : Comparison F F'' where
  functor := c'.functor ⋙ c.functor
  coeffHom := c'.functor.whiskerLeft c.coeffHom ≫ c'.coeffHom

variable {c c' a a' α' α}

lemma IsCohomEquiv.comp_iff (h' : IsCohomEquiv F α') :
    IsCohomEquiv F (α' ≫ α) ↔ IsCohomEquiv F α := by sorry

namespace Comparison

lemma pull_id_eq_push : pull ⟨𝟭 C, β⟩ (𝟙 N) n = push N β n := by sorry

lemma pull_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ { functor := φ, coeffHom := whiskerRight η F ≫ β : Comparison F F' }.functor ⋙ N) :
    pull ⟨φ, whiskerRight η F ≫ β⟩ α n = pull ⟨ψ, β⟩ (α ≫ whiskerRight η N) n := by sorry

lemma map_pull_eq_pull_map {a' : M' ⟶ N'} {a : N' ⟶ c.functor ⋙ N} {α : M ⟶ N}
    {b : M' ⟶ c.functor ⋙ M} (h_comm : a' ≫ a = b ≫ whiskerLeft c.functor α) (n : ℕ) (x : H N F n) :
    H.map F' a' n (c.pull a n x) = c.pull b n (H.map F α n x) := by sorry

lemma pull_trans {α' : N'' ⟶ c'.functor ⋙ N'} (x : H N F n) :
    c'.pull α' n (c.pull a n x) = (c.trans c').pull (α' ≫ whiskerLeft c'.functor a) n x := by sorry

end Comparison

end Functoriality

end New.Variety

section AlgebraPoints

open CategoryTheory AlgebraicGeometry CommRingCat Functor

namespace New.Variety

variable {k : Type} [CommRing k] {C : Type 1} [Category C] (F : C ⥤ ModuleCat k)

def moduleCoeff : AbFunctor C := liftCoeff (F ⋙ forget₂ (ModuleCat k) Ab)

instance : CoeffAction k (moduleCoeff F) where
  act :=
    .comp ⟨((whiskeringRight ..) (forget₂ .. ⋙ AddCommGrpCat.uliftFunctor)).mapEnd F, rfl, by tauto⟩
      (algebraMap ..)

abbrev CommAlg (k : Type) [CommRing k] : Type 1 := CommAlgCat.{0, 0} k

abbrev CommAlg.homOfRingHom {A T : CommAlg k} (f : A →+* T)
    (e : ∀ (r : k), f.toFun ((algebraMap k A) r) = (algebraMap k T) r) : A ⟶ T :=
  (ConcreteCategory.ofHom ⟨f, e⟩ : A ⟶ T)

variable (k) (k' : Type) [CommRing k'] [Algebra k k'] (R : CommRingCat.{0}) [Algebra R k]

def restrictAlg : CommAlg k' ⥤ CommAlg k :=
  CategoryTheory.Functor.mk
    (id (@CommAlgCat.of k _ · _ {Algebra.restrictScalars .. with smul := (algebraMap k k' · • ·)}))
    (@id _ fun f ↦ CommAlg.homOfRingHom f.hom'.toRingHom fun _ ↦ f.hom'.commutes' _)

def specAlg : CommAlg k ⥤ (Over (Spec R))ᵒᵖ :=
  { restrictAlg R k ⋙ (algSpec R).rightOp with
    obj A := ⟨Over.mk (Spec.map (ofHom ((algebraMap k A).comp (algebraMap R k))))⟩ }

def algPoints : Over (Spec R) ⥤ CommAlg k ⥤ Type 1 := uliftYoneda.{1} ⋙ restrictAlong (specAlg k R)

abbrev algPointsOf : Over (Spec R) → CommAlg k ⥤ Type 1 := (algPoints k R).obj

end New.Variety

end AlgebraPoints

section LocalTerms

open CategoryTheory AlgebraicGeometry CommAlgCat TrivSqZeroExt Module

namespace New.Variety

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] {R : CommRingCat} [Algebra R k]
  {Z W : Over (Spec R)} {A B : CommAlg k} (c : W ⟶ Z)

lemma fst_surjective_and_kerIdeal_sq_eq_bot :
    (fst (R := k) (M := M)).Surjective ∧ kerIdeal k M ^ 2 = ⊥ := by sorry

def SqZeroExt.fst : of k (TrivSqZeroExt k M) ⟶ of k k := ofHom (fstHom k k M)

abbrev PointsIn (X : Over (Spec R)) (A : CommAlg k) : Type 1 := algPointsOf k R X A

noncomputable abbrev PointsIn.map (φ : A ⟶ B) : PointsIn W A → PointsIn W B :=
  (algPointsOf k R W).map φ

def IsTangentPoly {W Z : CommAlg k ⥤ Type 1} (d : ℕ) (c u : W ⟶ Z) (y : W.obj (of k k))
    (P : Polynomial k) : Prop :=
  ∃ᵉ (T : FGModuleCat k) (v : W.obj (of k (TrivSqZeroExt k (Dual k T)))) (A : Module.End k T),

    let f (x : T) := W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T x))) v

    finrank k T = d ∧

    W.map SqZeroExt.fst v = y ∧

    (c (of k (TrivSqZeroExt k k)) ∘ f).Injective ∧

    (∀ φ : T, u (of k (TrivSqZeroExt k k)) (f φ) = c (of k (TrivSqZeroExt k k)) (f (A φ))) ∧

    ∀ t : k, Polynomial.eval t P = P.eval 0 * (1 - t • A).det

def IsNullFamily {k I : Type} [Field k] [Algebra R k] (u : I → (W ⟶ Z)) (a : I →₀ k) (d h : ℕ) :
    Prop :=
  ∀ c : W ⟶ Z,

    let S : Set (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) :=
      {y | y.snd.down ≫ c = y.snd.down ≫ u y.fst}
    ∀ P : (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) → Polynomial k,
      (∀ y ∈ S,
        IsTangentPoly d ((algPoints k R).map c) ((algPoints k R).map (u y.fst)) y.snd (P y) ∧
        (P y).eval 1 ≠ 0) →
      S.Finite ∧ ∑ᶠ y ∈ S, a y.fst * (P y).coeff h / (P y).eval 1 = 0

def CongruenceRelation {I : Type*} [Fintype I] (m : I → ℤ) (𝔭 : Set R) (p : ℕ) [Fact (Nat.Prime p)]
    (a : I → ℕ) (u : I → (W ⟶ Z)) : Prop :=
  ∀ (k : Type _) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
    (∀ r ∈ 𝔭, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
    Cancels m fun i ↦ Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left

structure IsGaloisCovering {Δ : FiniteGrp.{0}} (a : Δ →* CategoryTheory.End W) where

  comp_eq (δ : Δ) : (a δ).asHom ≫ c = c

  surjective : Surjective c.left

  torsor (k : Type*) [Field k] [CharZero k] (x y : Spec (CommRingCat.of k) ⟶ W.left) :
      x ≫ c.1 = y ≫ c.1 → ∃! g : Δ, x ≫ (a g).asHom.1 = y

end New.Variety

end LocalTerms

section Representable

open CategoryTheory NatTrans Function FreeAbelianGroup AddCommGrpCat ShortComplex QuotientAddGroup

namespace New.Variety

variable {C : Type _} [Category C]
  {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

def freeAb.desc (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A), s B (Y.map f y) = F.map f (s A y)) :
    freeAb.obj Y ⟶ F where
  app A := ofHom (FreeAbelianGroup.lift (s A))
  naturality := by aesop (add simp [freeAb, free])

@[simp]
lemma freeAb.desc_of (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A),
      s B ((ConcreteCategory.hom (Y.map f)) y) = (ConcreteCategory.hom (F.map f)) (s A y))
    (A : C) (y : Y.obj A) :
    desc (F := F) (Y := Y) s h A (FreeAbelianGroup.of y) = s A y := by sorry

lemma freeAb.hom_ext {z z' : freeAb Y ⟶ F}
    (h : ∀ (A : C) (y : Y.obj A), z A (.of y) = z' A (.of y) := by tauto) : z = z' := by sorry

@[simp]
lemma freeAb.map_of {E : C ⥤ Type 1} (u : E ⟶ Y) (A : C) (y : E.obj A) :
    freeAb.map u A (FreeAbelianGroup.of y) = FreeAbelianGroup.of (u A y) := by sorry

abbrev freeAb.homEquiv :
    (X : C ⥤ Type _) → (Y : C ⥤ AddCommGrpCat) →
      (((Functor.whiskeringRight C (Type _) AddCommGrpCat).obj free).obj X ⟶ Y) ≃
        (X ⟶ ((Functor.whiskeringRight C AddCommGrpCat (Type _)).obj (forget AddCommGrpCat)).obj
          Y) := (adj.whiskerRight C).homEquiv

def homReprEquiv (F : C ⥤ Ab) : (freeAb (reprBy A) ⟶ F) ≃+ F A :=

  ⟨(freeAb.homEquiv (reprBy A) F).trans uliftCoyonedaEquiv, by tauto⟩

private lemma homReprEquiv_comp {E : C ⥤ Ab} (f : freeAb (reprBy A) ⟶ E) (e : E ⟶ F) :
    homReprEquiv A F (f ≫ e) = e.app A (homReprEquiv A E f) := by sorry

instance : Projective (freeAb (reprBy A)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.Basic.3242587266._hygCtx._hyg.3", "A"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma sum_app_apply {ι : Type*} {A : C} {x : N.obj A} [Fintype ι] {g : ι → (N ⟶ F)} :
    (∑ i : ι, g i) A x = ∑ i : ι, g i A x := by sorry

def abCoker : C ⥤ Ab where
  obj A := AddCommGrpCat.of (N.obj A ⧸ (α A).hom.range)
  map f := ofHom (QuotientAddGroup.map _ _ (N.map f).hom (by simp [LE.le, ← naturality_apply]))

def abCoker.π : N ⟶ abCoker α where
  app A := ofHom (QuotientAddGroup.mk' (α A).hom.range)

instance : Epi (abCoker.π α) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.Basic.3022835233._hygCtx._hyg.3", "M", "N", "α"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def relFreeAb : C ⥤ Ab := abCoker (freeAb.map U.ι)

def relFreeAb.π : freeAb Y ⟶ relFreeAb U := abCoker.π (freeAb.map U.ι)

abbrev relFreeAb.mk {A : C} (x : Y.obj A) : (relFreeAb U).obj A := π U A (FreeAbelianGroup.of x)

variable {U α} {g : N ⟶ F}

lemma exact_of_app (h : ∀ A : C, Function.Exact (α A) (g A)) :
    ∃ w : α ≫ g = 0, ShortComplex.Exact ⟨α, g, w⟩ := by sorry

lemma shortExact_of_app (h_inj : ∀ A : C, Function.Injective (α A))
    (h_exact : ∀ A : C, Function.Exact (α A) (g A)) (h_surj : ∀ A : C, Surjective (g A)) :
    ∃ w : α ≫ g = 0, ShortExact ⟨α, g, w⟩ := by sorry

def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F where
  app A :=
    ofHom (QuotientAddGroup.lift (α A).hom.range (f A).hom (by simp [LE.le, ← comp_app_apply, h]))
  naturality := by aesop (add simp abCoker)

lemma relFreeAb.hom_ext {f g : relFreeAb U ⟶ F}
    (h : ∀ (A : C) (x : Y.obj A), f A (mk U x) = g A (mk U x) := by tauto) :
    f = g := by sorry

end New.Variety

end Representable

end
