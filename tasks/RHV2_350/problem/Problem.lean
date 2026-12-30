import Lib.Cohomology.Etale.EllAdicCohomology
import Lib.PadicComparison.Primitive.PeriodCoefficients

namespace New.Variety

open CategoryTheory TensorProduct Functor Period PadicTest AlgebraTensorModule WittVector PadicInt
  ZMod Comparison

variable {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S] [Algebra ℤ_[p] S]
  [IsScalarTower ℤ_[p] Ainf S] (b : Type*) [CommRing b] [Algebra (ZMod p) b]
  (K : Type) [CommRing K] [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)

noncomputable local instance : Algebra ℤ_[p] b := .compHom _ (constantCoeff.comp (fromPadicInt p))

local instance : IsScalarTower ℤ_[p] (ZMod p) b := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Primitive.Periods.3749436666._hygCtx._hyg.5", "b", "inst._@.Lib.PadicComparison.Primitive.Periods.3749436666._hygCtx._hyg.32", "inst._@.Lib.PadicComparison.Primitive.Periods.3749436666._hygCtx._hyg.35"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma IsReductionMod.comp_of_exact_of_comp {W X Y Z : Type*} [SMul ℕ W] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] {m : ℕ} {q : X →+ Y} {π : X →+ Z} {j : W → X}
    (hq : IsReductionMod m q) (hπ : Function.Exact (fun x : X ↦ m • x) π)
    (hj : IsReductionMod m (π ∘ j)) :
    IsReductionMod m (q ∘ j) := by sorry

variable (p) in

noncomputable abbrev wittLocConst : TestRing ⥤ CommAlg ℤ_[p] :=
  (testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[p]

variable (S) in

noncomputable def wittIncludeRight (A : TestRing) :
    (wittLocConst p).obj A →ₐ[ℤ_[p]]
      (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S ⋙ restrictAlg ℤ_[p] S).obj A := by
  open Algebra.TensorProduct in
    refine ⟨includeRight.toRingHom.comp (map includeRight.toRingHom), fun z ↦ ?_⟩

    have h_coord :
        WittVector.map includeRight.toRingHom (algebraMap ℤ_[p] ((wittLocConst p).obj A) z) =
          algebraMap Ainf ((oFlatLocConst ⋙ wittFunctor).obj A) (algebraMap ℤ_[p] Ainf z) :=
      WittVector.ext fun _ ↦ (includeRight.commutes _).trans (congrArg _ (cast_id p _))
    refine .trans (congrArg (tmul _ 1) h_coord) ?_

    exact (includeRight.commutes _).trans
      (congrArg (fun s : S ↦ s ⊗ₜ 1) (IsScalarTower.algebraMap_apply ℤ_[p] Ainf S z)).symm

variable (S) in

noncomputable def wittLocConstBaseChange :
    wittLocConst p ⋙ algBaseChange S ⟶ oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S :=
  (baseChangeTranspose (wittLocConst p) (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S)).symm
    (.mk fun A ↦ ConcreteCategory.ofHom (wittIncludeRight S A))

variable (S) in

noncomputable def wittLocConstToPeriodAlg :
    asModules (wittLocConst p) ⋙ tensorWith S S ⟶ asModules (oFlatLocConst ⋙ periodAlg S) :=
  whiskerRight
    (wittLocConstBaseChange S ≫
      whiskerLeft (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S) (algCompletion.of S p))
    (asModules (𝟭 (CommAlg S)))

variable (p S) in

noncomputable def wittLocConstCancelIso :
    asModules (wittLocConst p) ⋙ tensorWith K K ≅
      (asModules (wittLocConst p) ⋙ tensorWith S S) ⋙ tensorWith K K :=
  NatIso.ofComponents
    (fun A ↦ (cancelBaseChange ℤ_[p] S K K ((wittLocConst p).obj A)).symm.toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (tmul_ext fun _ _ ↦ rfl)

variable (S) in

noncomputable abbrev wittToPeriodAlg (B : CommAlg OFlat) (w : WittVector p B) :
    (periodAlg S).obj B :=
  AdicCompletion.of (Ideal.span {(p : S ⊗[Ainf] wittFunctor.obj B)}) (S ⊗[Ainf] wittFunctor.obj B)
    (1 ⊗ₜ w)

noncomputable def primitivePeriodMap :
    genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ :=
  whiskerLeft genericTest
      ((wittLocConstCancelIso p S K).hom ≫
        whiskerRight (wittLocConstToPeriodAlg S) (tensorWith K K)) ≫
    whiskerRight primitiveMap (asModules (periodAlg S) ⋙ tensorWith K K) ≫ θ.hom

omit [Module.Flat S K] in

lemma primitivePeriodMap_app_tmul (c : PadicTest) (a : K)
    (x : (wittLocConst p).obj (genericTest.obj c)) :
    (primitivePeriodMap K θ).app c (a ⊗ₜ x) =
      θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
        (WittVector.map (locConstToTilt.app c).hom.toRingHom x)) := by sorry

lemma isPerfectTorsionFree_oFlatLocConst (A : TestRing) :
    IsPerfectTorsionFree (oFlatLocConst.obj A) := by sorry

lemma IsReductionMod.comp_wittLocConstBaseChange {p : ℕ} [ThePrime p] {S : Type} [CommRing S]
    [Algebra Ainf S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (A : TestRing)
    {Y : Type} [AddCommGroup Y]
    {q : (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S).obj A →+ Y} (hq : IsReductionMod p q) :
    IsReductionMod p (q ∘ (wittLocConstBaseChange S).app A) := by sorry

lemma primitivePeriodMap_isBijective {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S]
    [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K : Type) [CommRing K] [Algebra S K]
    [Module.Flat S K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
    (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (hS : IsPeriodRingPair p S K)
    {N : AbFunctor TestRing} {N' : AbFunctor PadicTest} {α : N' ⟶ genericTest ⋙ N}
    (hN : HasFlatBaseChange N) (hN' : HasFlatBaseChange N')
    (h_finite : ∀ n : ℕ, Module.Finite ℤ_[p] (H N ellAdicCoeff n))
    (h_primitive : CoeffCompBijective primitiveMap α (almostCoeff (OFlat ⊗[Ainf] S))) :
    (ofModuleHom genericTest (primitivePeriodMap K θ)).IsBijective α := by sorry

lemma exists_primitive_period_comparison {p : ℕ} [ThePrime p] {S : Type} [CommRing S]
    [Algebra Ainf S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K : Type) [CommRing K]
    [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] S K]
    {Ψ : PadicTest ⥤ ModuleCat K} (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)
    (hS : IsPeriodRingPair p S K) :
    ∃ γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ,
      (∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
        γ.app c (a ⊗ₜ x) =
          θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
            (WittVector.map (locConstToTilt.app c).hom.toRingHom x))) ∧
      ∀ {N : AbFunctor TestRing} {N' : AbFunctor PadicTest} {α : N' ⟶ genericTest ⋙ N},
        HasFlatBaseChange N → HasFlatBaseChange N' →
        (∀ n : ℕ, Module.Finite ℤ_[p] (H N ellAdicCoeff n)) →
        CoeffCompBijective primitiveMap α (almostCoeff (OFlat ⊗[Ainf] S)) →
        (ofModuleHom genericTest γ).IsBijective α := by sorry

end New.Variety
