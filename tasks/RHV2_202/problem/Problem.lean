import Lib.Cohomology.Etale.RelativeChains
import Lib.General.Algebra.PerfectAlgebras

noncomputable section

namespace New.Variety

section AlmostCoefficients

open CategoryTheory TensorProduct Period

variable {p : ℕ} [ThePrime p]

noncomputable abbrev tensorCoeff (M : ModuleCat OFlat) : CommAlg OFlat ⥤ ModuleCat OFlat :=
  asModules (𝟭 (CommAlg OFlat)) ⋙ MonoidalCategory.tensorRight M

noncomputable abbrev almostCoeff (N : Type) [AddCommGroup N] [Module OFlat N] :
    CommAlg OFlat ⥤ ModuleCat OFlat :=
  tensorCoeff (ModuleCat.of OFlat (N ⊗[OFlat] MaxIdealFlat))

lemma MaxIdealFlat.exists_smul_eq (m : MaxIdealFlat) {t : OFlat} (ht_ne : t ≠ 0) :
    ∃ (s : OFlat) (k : MaxIdealFlat), s • k = m ∧ ∃ n : ℕ, t ∣ s ^ n := by sorry

end AlmostCoefficients

section WittTensorRegular

open TensorProduct Period WittVector

variable {p : ℕ} [ThePrime p] (b : CommAlg OFlat)

noncomputable instance : Algebra Ainf b := .compHom _ constantCoeff

instance : IsScalarTower Ainf OFlat b := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.2226535848._hygCtx._hyg.5", "b"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def wittConstCoeff : wittFunctor.obj b →ₗ[Ainf] b :=
  AlgHom.toLinearMap { toRingHom := constantCoeff, commutes' _ := rfl }

lemma isSMulRegular_tensor_witt {𝒜 : Type} [AddCommGroup 𝒜] [Module Ainf 𝒜]
    (h𝒜_reg : IsSMulRegular 𝒜 p) {b : CommAlg OFlat} (hb : IsPerfectTorsionFree b) :
    IsSMulRegular (𝒜 ⊗[Ainf] wittFunctor.obj b) p := by sorry

end WittTensorRegular

section VDescent

open RingHom hiding mk
open LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open TensorProduct Ideal Quotient Function Period ValuationRing Module NeZero Algebra ULift
  IsLocalRing CategoryTheory Limits Functor AlgebraTensorModule ConcreteCategory ObjectProperty H
  Comparison HasBaseChange Filter Localization MonoidalCategory Flat WittVector AlgHom
open ModuleCat hiding ofHom

variable {p : ℕ} [ThePrime p] {S M : Type}
  {M' M'' V A : Type _} [CommRing S] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [CommRing V] [CommRing A]
  (N : Type) [AddCommGroup N] [Module OFlat N] [Algebra OFlat S] [Module S M] [Module S M']
  [Module S M''] {a b d : PerfectAlg S} (φ : b ⟶ d) {C : Type 1} [Category C]
  {K : AbFunctor C} {n : ℕ} {Φ : C ⥤ ModuleCat S} {z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n}
  {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

instance MaxIdealTensor.isTorsionFree_of_isReduced [IsReduced S] :
    IsTorsionFree OFlat (MaxIdealFlat ⊗[OFlat] S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.37862682._hygCtx._hyg.5", "S", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.37862682._hygCtx._hyg.14", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.37862682._hygCtx._hyg.40", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.37862682._hygCtx._hyg.115"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_faithfullyFlat_padicTest (V : CommAlg OFlat) [IsDomain V] [ValuationRing V]
    [PerfectRing V p] (h_ne : algebraMap OFlat V pFlat ≠ 0)
    (h_nonunit : ¬IsUnit (algebraMap OFlat V pFlat)) :
    ∃ (c : PadicTest) (φ : V →ₐ[OFlat] c.TiltRing),
      φ.kerLift.FaithfullyFlat ∧
      ∀ v : V, φ v = 0 → algebraMap OFlat V pFlat ∣ v := by sorry

local instance : IsScalarTower S S M := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "M", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.1836899891._hygCtx._hyg.14", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.1836899891._hygCtx._hyg.17", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.1836899891._hygCtx._hyg.44"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def tensorPush :
    (M →ₗ[S] M') →+ H K (moduleCoeff (Φ ⋙ tensorWith S M)) n →+
      H K (moduleCoeff (Φ ⋙ tensorWith S M')) n :=
  (pushHom K (moduleCoeff (Φ ⋙ tensorWith S M)) (moduleCoeff (Φ ⋙ tensorWith S M')) n).comp <|
    AddMonoidHom.mk'
      (fun f ↦ coeffMap (Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map (↟f)) :
        Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M'))
      (by aesop)

private lemma coeffMap_comp {Ψ Θ : C ⥤ ModuleCat S} (β : Φ ⟶ Ψ) (β' : Ψ ⟶ Θ) :
    coeffMap (β ≫ β') = coeffMap β ≫ coeffMap β' := by sorry

private lemma coeffMap_id : coeffMap (𝟙 Φ) = 𝟙 (moduleCoeff Φ) := by sorry

private def tensorCoeffMap (Φ : C ⥤ ModuleCat S) (f : M →ₗ[S] M') :
    Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M' :=
  Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map (↟f))

private lemma tensorCoeffMap_comp :
    tensorCoeffMap Φ (g ∘ₗ f) = tensorCoeffMap Φ f ≫ tensorCoeffMap Φ g := by sorry

private lemma tensorCoeffMap_id :
    tensorCoeffMap Φ (LinearMap.id : M →ₗ[S] M) = 𝟙 (Φ ⋙ tensorWith S M) := by sorry

lemma tensorPush_apply (f : M →ₗ[S] M') (x : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n) :
    tensorPush f x = push K (coeffMap (tensorCoeffMap Φ f)) n x := by sorry

@[simp]
lemma tensorPush_comp : tensorPush (g ∘ₗ f) z = tensorPush g (tensorPush f z) := by sorry

lemma eq_of_tensorPush_eq {y : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n} (h_exact : Exact f g)
    (h_surj : Surjective g) (h_inj : ∀ A : C, Function.Injective (f.rTensor (Φ A)))
    (h_vanish : ∀ m < n, Subsingleton (H K (moduleCoeff (Φ ⋙ tensorWith S M'')) m)) :
    tensorPush f z = tensorPush f y → z = y := by sorry

open WidePushout in

lemma exists_repr_cech (m : ℕ) :
    ∃ (D : PerfectAlg S) (z : cech (reprMap φ) m D),
      AllBijective fun A : PerfectAlg S ↦ pointMap z A := by sorry

abbrev relFreeAbOfHom : PerfectAlg S ⥤ Ab := relFreeAb (Subfunctor.range (reprMap φ))

lemma one_tmul_eq_zero_of_tensorPush {Φ : PerfectAlg S ⥤ ModuleCat S} [Algebra S V] [Algebra V A]
    [Algebra S A] [IsScalarTower S V A] [Flat V A]
    (x : H (relFreeAbOfHom φ) (moduleCoeff (Φ ⋙ tensorWith V V)) n)
    (hx : tensorPush (algHom S V A).toLinearMap x = 0) :
    (1 : A) ⊗ₜ[V] x = 0 := by sorry

instance (priority := low) [Algebra V S] : Algebra V a.obj := .compHom _ (algebraMap V S)

instance [Algebra V S] : IsScalarTower V S a.obj := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.207007276._hygCtx._hyg.5", "S", "V", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.207007276._hygCtx._hyg.14", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.207007276._hygCtx._hyg.26", "a", "inst._@.Lib.PadicComparison.Descent.AlmostDescent.207007276._hygCtx._hyg.115"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def perfectAlmostCoeff : PerfectAlg S ⥤ ModuleCat S where
  obj D := ModuleCat.of S (D.1 ⊗[OFlat] (N ⊗[OFlat] MaxIdealFlat))
  map f := ↟(rTensor OFlat (N ⊗[OFlat] MaxIdealFlat) f.1.1.toLinearMap)

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.obj)) n}

private lemma exists_tensorPush_ne_zero_of_isChain {c : Set (a.obj → a.obj → Prop)}
    (hc_chain : IsChain (· ≤ ·) c) (hc_nonempty : c.Nonempty) {B : c → PerfectAlg S}
    {ψ : ∀ t : c, a.obj →ₐ[S] (B t).obj} (h_ne : ∀ t : c, tensorPush (ψ t).toLinearMap z ≠ 0)
    (h_eq : ∀ t : c, (t : a.obj → a.obj → Prop) = fun f g : a.obj ↦ ψ t f ∣ ψ t g) :
    ∃ (L : PerfectAlg S) (χ : a.obj →ₐ[S] L.obj),
      tensorPush χ.toLinearMap z ≠ 0 ∧ ∀ s ∈ c, s ≤ fun f g : a.obj ↦ χ f ∣ χ g := by sorry

lemma exists_maximal_tensorPush_ne_zero (hz : z ≠ 0) :
    ∃ m : a.obj → a.obj → Prop,
      Maximal
        (fun s : a.obj → a.obj → Prop ↦
          ∃ (B : PerfectAlg S) (ψ : a.obj →ₐ[S] B.obj),
            tensorPush ψ.toLinearMap z ≠ 0 ∧ s = fun x y : a.obj ↦ ψ x ∣ ψ y)
        m := by sorry

lemma exists_perfect_valuationRing_factor {ψ : a.obj →ₐ[S] d.obj} {k : d.obj →ₐ[S] b.obj}
    (hk : k.toLinearMap ≠ 0) (hψ_total : ∀ x y : a.obj, ψ x ∣ ψ y ∨ ψ y ∣ ψ x)
    (hk_total : ∀ x y : d.obj, k x ∣ k y ∨ k y ∣ k x) :
    ∃ (V : PerfectAlg S) (α : a.obj →ₗ[S] V.obj) (β : V.obj →ₗ[S] b.obj),
      (k.comp ψ).toLinearMap = β ∘ₗ α ∧ ∃ _ : IsDomain V.obj, ValuationRing V.obj := by sorry

lemma tensorPush_quotient_ne_zero (hN : ∀ x : N, pFlat • x = 0) (hz : z ≠ 0) (I : Ideal a.obj)
    (hI : (∀ y ∈ I, algebraMap OFlat a.obj pFlat ∣ y) ∨ IsRadical (algebraMap OFlat a.obj pFlat)) :
    tensorPush (mkₐ S I).toLinearMap z ≠ 0 := by sorry

lemma faithfullyFlat_descent [hS : PerfectRing S p] [Algebra S V] (ρ : V →ₐ[S] a.obj)
    (h_flat : ρ.FaithfullyFlat) (i : { obj := CommAlgCat.of S S, property := hS } ⟶ d) (k : d ⟶ a)
    (x : H (relFreeAbOfHom i) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith V V)) n) :
    x = 0 := by sorry

def perfectAlgAlong {b d : PerfectAlg S} (φ : b ⟶ d) : PerfectAlg b.obj :=
  letI : Algebra b.obj d.obj := φ.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of b.obj d.obj, d.property⟩

lemma exists_tensorPush_ne_zero_and_dvd_total [PerfectRing S p]
    (h_below : ∀ m < n, ∀ E : PerfectAlg S,
      Subsingleton
        (H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S E.obj)) m))
    (hz : z ≠ 0) :
    ∃ (B : PerfectAlg S) (ψ : a.obj →ₐ[S] B.obj),
      tensorPush ψ.toLinearMap z ≠ 0 ∧ ∀ f g : a.obj, ψ f ∣ ψ g ∨ ψ g ∣ ψ f := by sorry

private lemma isCover_reprMap_of_forall_subsingleton {b b' : PerfectAlg OFlat} (y : b ⟶ b')
    (h_van : ∀ (n : ℕ) (E : PerfectAlg b.obj),
      Subsingleton
        (H (relFreeAbOfHom (⟨structureMap⟩ : perfectAlgAlong (𝟙 b) ⟶ perfectAlgAlong y))
          (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith b.obj E.obj)) n)) :
    IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y) := by sorry

lemma isCover_of_points (hN : ∀ x : N, pFlat • x = 0) {b b' : PerfectAlg OFlat} (y : b ⟶ b')
    (hy : IsPointwiseSurjective (PadicTest.perfectTilt.whiskerLeft (reprMap y))) :
    IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y) := by sorry

end VDescent

section AlmostAcyclic

open CategoryTheory ObjectProperty TensorProduct Function Period Comparison freeAb Category
  PadicTest IsCohomEquiv Eqv

variable {C C' D : Type 1} [Category C] [Category C'] [Category D]
  {F : AbFunctor C} {F' : AbFunctor C'} {G : AbFunctor D} {p : ℕ} [ThePrime p]
  {N : Type} [AddCommGroup N] [Module OFlat N]

lemma Comparison.IsBijective.transfer {Y : D ⥤ Type 1} {B : C} {B' : C'}
    {c : Comparison F G} {c' : Comparison F' G}
    {u : Y ⟶ c.functor ⋙ reprBy B} {v : Y ⟶ c'.functor ⋙ reprBy B'}
    (hc : c.IsBijective (freeAbMap u)) {γ : F.obj B → F'.obj B'} (hγ : Bijective γ)
    (h_compat : ∀ (A : D) (y : Y.obj A) (x : F.obj B),
      c.coeffHom A (F.map (u A y).down x) = c'.coeffHom A (F'.map (v A y).down (γ x))) :
    c'.IsBijective (freeAbMap v) := by sorry

abbrev IsAcyclicOnPerfect (F : AbFunctor (CommAlg OFlat)) : Prop :=
  ∀ (b : CommAlg OFlat) [PerfectRing b p], IsAcyclicAt tilt F b

private lemma exists_isPointwiseSurjective_and_isAcyclicAt (b : PerfectAlg OFlat) :
    ∃ (b' : PerfectAlg OFlat) (y : b ⟶ b'),
      IsPointwiseSurjective (perfectTilt.whiskerLeft (reprMap y)) ∧
      IsAcyclicAt perfectTilt (ι _ ⋙ moduleCoeff (almostCoeff N)) b' := by sorry

lemma isAcyclicAt_perfectTilt (hN : ∀ x : N, pFlat • x = 0) (b : PerfectAlg OFlat) :
    IsAcyclicAt perfectTilt (ObjectProperty.ι _ ⋙ moduleCoeff (almostCoeff N)) b := by sorry

lemma isAcyclicOnPerfect_almostCoeff (hN : ∀ x : N, pFlat • x = 0) :
    IsAcyclicOnPerfect (moduleCoeff (almostCoeff N)) := by sorry

end AlmostAcyclic

end New.Variety

end
