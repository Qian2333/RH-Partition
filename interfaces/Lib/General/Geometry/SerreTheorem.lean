import Lib.General.Algebra.MultivariatePolynomials
import Lib.Shimura.ThetaGroup
import Lib.Shimura.ThetaNormality.NormalGeneration

universe u v

namespace New.Variety

section AbsoluteFrobenius

open CategoryTheory AlgebraicGeometry CommRingCat LineBundle Spec

lemma natCast_eq_zero_of_over_charP {k : Type} [Field k] {l : ℕ} {B : CommRingCat} [CharP k l]
    (s : Spec B ⟶ Spec ⟨k⟩) : (l : B) = 0 := by sorry

variable {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime] (f : ℕ) (X Y : Over (Spec ⟨k⟩))

lemma exists_absFrobenius :
    ∃ F : X.left ⟶ X.left, ∀ (B : CommRingCat) (t : Spec B ⟶ X.left),
      t ≫ F =
        specMap (frobPow (natCast_eq_zero_of_over_charP (l := l) (B := B) (t ≫ X.hom)) f) ≫ t := by sorry

noncomputable def absFrobenius : X.left ⟶ X.left :=
  (exists_absFrobenius (l := l) f X).choose

lemma comp_absFrobenius {B : CommRingCat} (t : Spec B ⟶ X.left) :
    t ≫ absFrobenius f X =
      specMap (frobPow (natCast_eq_zero_of_over_charP (B := B) (t ≫ X.hom)) f) ≫ t := by sorry

lemma absFrobenius_comm (g : X.left ⟶ Y.left) : absFrobenius f X ≫ g = g ≫ absFrobenius f Y := by sorry

lemma absFrobenius_apply (x : X.left) : absFrobenius f X x = x := by sorry

lemma picClass_pull_absFrobenius {ι : Type} {L : LineBundle X.left ι} (hL : L.IsLinearSystem) :
    l ^ f • L.picClass = (L.pull (absFrobenius f X)).picClass := by sorry

end AbsoluteFrobenius

section SerreSaturation

open MvPolynomial AlgebraicGeometry Scheme CategoryTheory MorphismProperty Filter Set Submodule
  ThetaTori LineBundle Spec Limits.pullback

lemma mul_mem_formSpan_succ {k F : Type*} {ι : Type} [CommRing k] [CommRing F] [Algebra k F]
    {x : ι → F} (j : ι) {m : ℕ} {f : F} (hf : f ∈ formSpan k x m) :
    f * x j ∈ formSpan k x (m + 1) := by sorry

lemma eventually_mem_formSpan_of_mul {k F : Type*} {ι : Type} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ j : ι, f * x j ∈ formSpan k x (D + 1)) → f ∈ formSpan k x D := by sorry

lemma eventually_mem_formSpan_of_mul_pow {k F : Type*} {ι : Type} [CommRing k]
    [IsNoetherianRing k] [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ i : ι, ∃ N : ℕ, f * x i ^ N ∈ formSpan k x (D + N)) → f ∈ formSpan k x D := by sorry

lemma pow_transition_apply {X : Scheme} {ι : Type} (L : LineBundle X ι) {m : ℕ} (c d : Fin m → ι)
    {B : CommRingCat} (ξ : Spec B ⟶ X) :
    (L.pow m).transition c d B ξ = ∏ a : Fin m, L.transition (c a) (d a) B ξ := by sorry

lemma exists_mul_pow_mem_formSpan_of_isSection {k ι : Type} [CommRing k] [Finite ι]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} (hL : L.IsProjEmbedding X.hom)
    {m : ℕ} {t : (Fin m → ι) → PointFn X.left} (ht : (L.pow m).IsSection t)
    {B : CommRingCat} [Algebra k B] {ξ : Spec B ⟶ X.left}
    (h_alg : algebraMap k B = (Spec.preimage (ξ ≫ X.hom)).hom) {i j : ι}
    (hi : LandsIn ξ (L.opens i)) (hj : LandsIn ξ (L.opens j)) :
    ∃ N : ℕ, t (fun _ ↦ i) B ξ * L.transition i j B ξ ^ N ∈
      formSpan k (fun l : ι ↦ L.transition i l B ξ) (m + N) := by sorry

lemma eq_zero_of_apply_eq_zero_of_dominant {k ι : Type} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} {B : CommRingCat}
    (ξ : Spec B ⟶ X.left) [IsSchemeTheoreticallyDominant ξ] [QuasiCompact ξ] {i : ι}
    (hi : LandsIn ξ (L.opens i)) (s : L.H0 k) (hs : (s : ι → PointFn X.left) i B ξ = 0) :
    s = 0 := by sorry

lemma eventually_span_coordSection {k F ι : Type} [CommRing k] [IsNoetherianRing k] [Finite ι]
    [Field F] {A : Over (Spec (CommRingCat.of F))} [IsIntegral A.left] {N : LineBundle A.left ι}
    (A' : Over (Spec (CommRingCat.of k))) (hN : N.IsProjEmbedding A.hom) {p : A'.left ⟶ A.left}
    {b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)} (h_pb : IsPullback p A'.hom A.hom b) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ((N.pull p).pow m).IsLinearSystem,
      span k (range (coordSection h)) = ⊤ := by sorry

end SerreSaturation

end New.Variety

section ProperProduct

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

instance New.isProper_pi {S : Scheme} {J : Type*} [Finite J] {A : J → Over S}
    [h : ∀ l : J, IsProper (A l).hom] : IsProper (∏ᶜ A).hom := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "J", "inst._@.Lib.General.Geometry.SerreTheorem.3977540283._hygCtx._hyg.4", "A", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end ProperProduct

namespace New.Variety

open CategoryTheory AlgebraicGeometry LineBundle Limits

instance {X S : Scheme} {s : X ⟶ S} {A : Over X} [hA : HasProjEmbedding A.hom]
    [hs : HasProjEmbedding (X := X) (S := S) s] :
    HasProjEmbedding ((Over.map s).obj A).hom := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "S", "s", "A", "hA", "hs"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma HasProjEmbedding.of_isClosedImmersion_pi {S : Scheme} {ι : Type} {W : Over S} [Finite ι]
    {A : ι → Over S}
    (i : W ⟶ ∏ᶜ A) [IsClosedImmersion i.left] [h : ∀ l : ι, HasProjEmbedding (A l).hom] :
    HasProjEmbedding W.hom := by sorry

end New.Variety
