import Lib.GaloisRep.Main.LocalConditions
import Lib.PadicComparison.HodgeTate.GaloisWeight
import Lib.PadicComparison.Primitive.ComparisonTheorem
import Lib.PadicComparison.Primitive.Periods

namespace New.Variety

open CategoryTheory TensorProduct Function AlgebraicGeometry Functor AlgebraTensorModule Period
  Comparison PadicTest ModuleCat.Algebra Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

noncomputable def toTwistAlg (g : Γ) :
    algFunctor ⋙ restrictAlg R OC ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R OC where

  app c := CommAlg.homOfRingHom (RingHom.id ((algFunctor ⋙ restrictAlg R OC).obj c)) fun z ↦
    congrArg c.structureMap (Subtype.ext (by simp [← he, hj]))

noncomputable def toTwistPoints (g : Γ) (Y : Over (Spec R)) :
    testPoints.obj Y ⟶ PadicTest.twist (j g) ⋙ testPoints.obj Y :=
  whiskerRight (toTwistAlg he hj g) (algPointsOf R R Y)

instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.HodgeTate.PeriodMap.1175389818._hygCtx._hyg.5", "K", "inst._@.Lib.PadicComparison.HodgeTate.PeriodMap.1175389818._hygCtx._hyg.61", "inst._@.Lib.PadicComparison.HodgeTate.PeriodMap.1175389818._hygCtx._hyg.68", "inst._@.Lib.PadicComparison.HodgeTate.PeriodMap.1175389818._hygCtx._hyg.75", "inst._@.Lib.PadicComparison.HodgeTate.PeriodMap.1175389818._hygCtx._hyg.82", "M"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section

variable {K n}

noncomputable abbrev periodTmul (c : PadicTest) (a : K) (w : WittVector p c.TiltRing) : Ψ.obj c :=
  θ.hom.app c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w))

def ActsAsOnFrobeniusFixed (g : Gp p) (β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (σ : K → K) : Prop :=
  ∀ (c : PadicTest) (a : K) (w : WittVector p c.TiltRing), (∀ i : ℕ, w.coeff i ^ p = w.coeff i) →
    β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w⟩ = ⟨periodTmul θ c (σ a) w⟩

structure IsPadicPeriodMap
    (J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n) : Prop where

  natural (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J W ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (J Y x)

  equivariant (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (J Y x)

  bijective (Y : Over (Spec R)) [IsCharted Y Ω] [IsProper Y.hom] : Bijective (J Y)

end

omit [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in

private lemma coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    {g : Gp p} {σ : K →ₗ[ℤ_[p]] K} {β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ}
    (hβ : ActsAsOnFrobeniusFixed θ g β σ) (a : K) :

    let cmp (b : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
      ⟨genericTest, whiskerLeft genericTest (tensorWith.mk K b _) ≫ coeffMap γ⟩
    (cmp (σ a)).coeffHom = ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom := by sorry

lemma exists_period_map [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] [IsScalarTower ℤ_[p] S K]
    [Flat S K] (hS : IsPeriodRingPair p S K) :
    ∃ J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n, IsPadicPeriodMap he θ hj J := by sorry

end New.Variety

section HodgeTateVectors

open CategoryTheory AlgebraicGeometry New Period IsScalarTower Variety PadicTest freeAb H
  PairRestrictBijective ModuleCat.Algebra
open scoped TensorProduct

lemma New.Variety.exists_hasHodgeTateWeight {p h : ℕ} {R : CommRingCat} {E k : Type} [Field k]
    [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E] [Algebra E k] [Algebra E Ω]
    [IsScalarTower R E Ω] {Y : Over (Spec R)} [IsCharted Y Ω] [IsProper Y.hom] {A : ClosurePlace}
    [I : GaloisRep.PadicPlaceEmbedding E A p] (hR : ∀ r : R, algebraMap R Ω r ∈ A)
    (he_compat : ∀ x : E, algebraMap k (PadicAlgCl p) (algebraMap E k x) = I.e (algebraMap E Ω x))
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom] (ε : PadicAlgCl p →+* k)
    (hε_section : ∀ z : PadicAlgCl p, algebraMap k (PadicAlgCl p) (ε z) = z)
    {W : Over (Spec R)} [IsProper W.hom] {q : ℕ}
    (x : HodgeH (freeAb.obj ((algPoints E R).obj Y)) q) :
    ∃ v : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Y⟩,
      ∃ Θ : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨W⟩ →ₛₗ[ε]
        PairH (restrictAlg E k ⋙ freeAb.obj (algPointsOf E R W)),

      HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h)) h v ∧

      ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
        Θ ((((ellAdicCohom R Ω (q + h)).map u.op).hom.restrictScalars ℤ_[p]).baseChange ℂ_[p]
          v) := by sorry

end HodgeTateVectors
