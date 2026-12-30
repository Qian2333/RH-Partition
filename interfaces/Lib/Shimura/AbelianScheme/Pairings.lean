import Lib.Adelic.Unitary.Defs
import Lib.Cohomology.Etale.Basic
import Lib.General.Geometry.ProjectiveSpace
import Lib.General.NumberTheory.EmbeddingsAndDifferent
import Lib.Shimura.AbelianScheme.Basic

namespace New

open CategoryTheory Over AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory AffineSpace
  LineBundle Pic IsFinite MorphismProperty

variable {S : Scheme} {A B T : Over S}

lemma Variety.locallyQuasiFinite_of_pull_picClass [IsSeparated B.hom] {ι : Type} {c : Pic B.left}
    {m : ℕ} {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom) {f : A ⟶ B} (hm : m ≠ 0)
    (hf : Pic.pull f.left c = m • N.picClass) :
    LocallyQuasiFinite f.left := by sorry

variable [AddObj A]
  {c : Pic A.left} {S' : Scheme} (b : S' ⟶ S)
  {O : Type} [CommRing O] [ModuleObj O A] (x y z : T ⟶ A) (m : ℕ)

lemma Pic.ParallelogramLaw.pairing_add_add_pairing_sub (hc : c.ParallelogramLaw) (x y z : T ⟶ A) :
    c.pairing (x + y) z + c.pairing (x - y) z = 2 • c.pairing x z := by sorry

lemma Pic.ParallelogramLaw.pairing_nsmul_left (hc : c.ParallelogramLaw) (x y : T ⟶ A) (m : ℕ) :
    c.pairing (m • x) y = m • c.pairing x y := by sorry

lemma Pic.ParallelogramLaw.nsmul_pairing_eq_pairing_nsmul (hc : c.ParallelogramLaw) (x y : T ⟶ A)
    (m : ℕ) :
    (m • c).pairing x y = c.pairing (m • x) y := by sorry

namespace Variety

lemma isGroupBaseChange_counit :
    IsGroupBaseChange b (A := A) ((mapPullbackAdj b).counit A) := by sorry

lemma pairing_comm : c.pairing x y = c.pairing y x := by sorry

lemma pairing_comp [AddObj B] (f : B ⟶ A) [IsAdditive f] (x y : T ⟶ B) :
    (c.pull f.left).pairing x y = c.pairing (x ≫ f) (y ≫ f) := by sorry

instance [IsProper A.hom] [IsProper B.hom] : IsProper (A ⊗ B).hom := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "A", "B", "inst._@.Lib.Shimura.AbelianScheme.Pairings.847593339._hygCtx._hyg.46", "inst._@.Lib.Shimura.AbelianScheme.Pairings.847593339._hygCtx._hyg.49"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable instance [i : IsAbelianScheme B] : IsAbelianScheme (pullback b B) :=

  have h := isGroupBaseChange_counit b

  IsAbelianScheme.mk (toSmooth := of_isPullback h.isPullback i.toSmooth)
    (toIsProper := of_isPullback h.isPullback i.toIsProper) fun m hm ↦
      of_isPullback (.of_bot (by simp_rw [w, h.isPullback]) (h.nsmul_id_comp m).symm h.isPullback)
        (i.nsmul_surjective m hm)

variable {R : CommRingCat} {A : Over (Spec R)} [IsLocalRing R] [AddObj A] {c : Pic A.left}

omit [AddObj A] in

@[simp]
lemma atPoint_toUnit_comp_eq_zero {T : Over (Spec R)} (z : 𝟙_ (Over (Spec R)) ⟶ A) :
    c.atPoint (toUnit T ≫ z) = 0 := by sorry

@[simp]
lemma atPoint_zero {T : Over (Spec R)} : c.atPoint (T := T) 0 = 0 := by sorry

lemma pull_nsmul_eq_sq_smul (hc : c.ParallelogramLaw) (m : ℕ) :
    Pic.pull (m • 𝟙 A).left c = m ^ 2 • c := by sorry

end Variety

end New

section PairingDescent

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Over New LineBundle
  Pic

lemma New.Variety.lift_left_comp_whiskerRight_left {S : Scheme.{0}} {A A₁ T A' : Over S}
    (x : T ⟶ A) (a : T ⟶ A') (f : A ⟶ A₁) :
    (lift x a).left ≫ (f ▷ A').left = (lift (x ≫ f) a).left := by sorry

lemma New.Variety.exists_eq_lift_of_comp_whiskerRight_eq {S : Scheme.{0}} {A A₁ A' : Over S}
    (f : A ⟶ A₁) {Y : Scheme}
    {t t' : Y ⟶ (A ⊗ A').left} (same_image : t ≫ (f ▷ A').left = t' ≫ (f ▷ A').left) :
    ∃ (s : Y ⟶ S) (x y : Over.mk s ⟶ A) (z : Over.mk s ⟶ A'),
      x ≫ f = y ≫ f ∧ (lift x z).left = t ∧ (lift y z).left = t' := by sorry

variable {k : Type} [Field k]
  {A₀ : Over (Spec ⟨k⟩)} [IsAbelianScheme A₀] [IsIntegral A₀.left] {S : Scheme}
  {A A₁ A' B B' : Over S} [AddObj A'] [AddObj B] [AddObj B']
  {p : A'.left ⟶ A₀.left} {q : S ⟶ Spec (CommRingCat.of k)}

lemma New.Variety.exists_apply_lift_eq_mul_of_isFrame (hp : IsPullback p A'.hom A₀.hom q)
    {f : A ⟶ A₁} {ι : Type} {L : LineBundle (A₁ ⊗ A').left ι} {u : ι → PointFn (A ⊗ A').left}
    (hu : (L.pull (f ▷ A').left).IsFrame u) {R : CommRingCat} {s : Spec R ⟶ S} {x y : Over.mk s ⟶ A}
    (hxy : x ≫ f = y ≫ f) :
    ∃ r : R, ∀ (j : ι) (a : Over.mk s ⟶ A'), LandsIn (lift (y ≫ f) a).left (L.opens j) →
      u j R (lift x a).left = r * u j R (lift y a).left := by sorry

lemma New.Variety.eq_pull_zero_section (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (c : Pic (A₁ ⊗ A').left) (hc : Pic.pull (f ▷ A').left c = 0) :
    c = Pic.pull (A₁ ◁ 0).left c := by sorry

lemma New.Variety.pairing_eq_of_fpqc_cover (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] {c : Pic B.left} {c' : Pic B'.left}
    (a : A₁ ⟶ B) (b : A' ⟶ B) [IsAdditive b] (a' : A₁ ⟶ B') (b' : A' ⟶ B') [IsAdditive b']
    (h_cover : ∀ ⦃T : Over S⦄ (x : T ⟶ A) (y : T ⟶ A'),
      Pic.pairing c (x ≫ f ≫ a) (y ≫ b) = Pic.pairing c' (x ≫ f ≫ a') (y ≫ b'))
    ⦃T : Over S⦄ (x : T ⟶ A₁) (y : T ⟶ A') :
    c.pairing (x ≫ a) (y ≫ b) = c'.pairing (x ≫ a') (y ≫ b') := by sorry

end PairingDescent
