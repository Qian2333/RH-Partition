import Lib.Cohomology.Etale.Basic
import Lib.General.Geometry.DenseComplexPoints
import Lib.Shimura.AbelianScheme.Basic

section GeometricPoints

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Over Limits.pullback Pullback Set

namespace New

lemma exists_section_mem {k : Type*} {X : Scheme} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {S : Set X} (hS : IsLocallyClosed S)
    (hS_ne : S.Nonempty) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ s = 𝟙 (Spec (.of k)) ∧ x (default : Spec (.of k)) ∈ S := by sorry

lemma exists_point_mem {k : Type*} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] {S : Set X.left} (hS : IsLocallyClosed S) (hS_ne : S.Nonempty) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, x.left (default : Spec (.of k)) ∈ S := by sorry

lemma exists_point_over {k : Type*} {X : Scheme} [Field k] [IsAlgClosed k] {S : Scheme}
    (f : X ⟶ S) [LocallyOfFiniteType f] {t : Spec (.of k) ⟶ S}
    (ht : t (IsLocalRing.closedPoint k) ∈ range f) : ∃ y : Spec (.of k) ⟶ X, y ≫ f = t := by sorry

lemma IsDenseFamily.of_fibres {A S : Scheme} {κ Z : Type} {η : κ → (Spec (.of ℂ) ⟶ S)}
    (hη : IsDenseFamily η) (f : A ⟶ S) [s : Smooth f] {ξ : Z → (Spec (.of ℂ) ⟶ A)}
    (h_all : ∀ (i : κ) (y : Spec (.of ℂ) ⟶ A), y ≫ f = η i → ∃ z : Z, ξ z = y) :
    IsDenseFamily ξ := by sorry

lemma AddObj.property_of_isOpenImmersion {k : Type} {X : Scheme} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {P : MorphismProperty Scheme}
    {Q : {R S : Type} → [CommRing R] → [CommRing S] → (R →+* S) → Prop} [HasRingHomProperty P Q]
    (grp : AddObj (Over.mk s)) {Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i] (hY : Nonempty Y)
    (hP : P (i ≫ s)) : P s := by sorry

lemma exists_isStandardSmoothOfRelativeDimension {R T : Type} [CommRing R] [CommRing T]
    {φ : R →+* T} (hφ : φ.IsStandardSmooth) : ∃ n : ℕ, φ.IsStandardSmoothOfRelativeDimension n := by sorry

lemma smoothOfRelativeDimension_fromSpec_comp {X S : Scheme} {f : X ⟶ S} {U : S.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {n : ℕ}
    (hn : (f.appLE U V hVU).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (hV.fromSpec ≫ f) := by sorry

lemma AddObj.smoothOfRelativeDimension_of_fibres {S : Scheme} {κ : Type} {g : ℕ} {A : Over S}
    [IsAbelianScheme A] {η : κ → (Spec (.of ℂ) ⟶ S)} {y : ∀ i : κ, Over.mk (η i) ⟶ A}
    (hy : IsDenseFamily fun i : κ ↦ (y i).left)
    (h_dim : ∀ (i : κ) (n : ℕ), SmoothOfRelativeDimension n (snd A.hom (η i)) → n = g) :
    SmoothOfRelativeDimension g A.hom := by sorry

end New

end GeometricPoints

section AbelianIntegral

open CategoryTheory AlgebraicGeometry Algebra MorphismProperty TensorProduct Set LocallyOfFiniteType

namespace New.Variety

lemma isReduced_of_algebra_etale (A B : Type*) [CommRing A] [CommRing B] [IsDomain A]
    [Algebra A B] [Algebra.Etale A B] : IsReduced B := by sorry

lemma isReduced_of_etale {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] {alg : Algebra A B}
    (h_etale : Algebra.Etale A B) : IsReduced B := by sorry

instance {X Y : Scheme.{0}} (s : X ⟶ Y) [hs : Smooth s] : GeometricallyReduced s := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "Y", "s", "hs"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {k : Type} [Field k] [IsAlgClosed k] (A : Over (Spec ⟨k⟩)) [hA : IsAbelianScheme A] :
    AlgebraicGeometry.IsIntegral A.left := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.GeometricPoints.1114972533._hygCtx._hyg.3", "inst._@.Lib.General.Geometry.GeometricPoints.1114972533._hygCtx._hyg.6", "A", "hA"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Variety

end AbelianIntegral

section Specialisation

open AlgebraicGeometry Scheme RingHom.FaithfullyFlat Flat

def New.Variety.AllSpecializeTo (S : Scheme)
    (Q : ∀ {k : Type} [Field k], (Spec ⟨k⟩ ⟶ S) → Prop) : Prop :=
  ∀ s : S, ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (t : Spec ⟨k⟩ ⟶ S),
    s ⤳ t (IsLocalRing.closedPoint k) ∧ Q t

instance {Z : Scheme} (s : Z) : Flat (fromSpecStalk Z s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Z", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma New.stalkMap_injective_of_flat {X Y : Scheme} (q : X ⟶ Y) [Flat q] (x : X) :
    Function.Injective (q.stalkMap x) := by sorry

end Specialisation

namespace New

open CategoryTheory AlgebraicGeometry Limits pullback Set Scheme Spec Pullback Over PointFn Filter

lemma eventually_specializes_of_finite {T : Type*} [TopologicalSpace T] {C : Set T}
    (hC : C.Finite) (s : T) : ∀ᶠ t in nhds s, t ∈ C → t ⤳ s := by sorry

lemma isSeparatingFamily_stalk {S : Scheme} [IsReduced S] {W : Type} {A : Scheme} {z : A ⟶ S}
    {x : W → (Spec (.of ℂ) ⟶ A)} [IsReduced A] (h_dense : IsDenseFamily x)
    (h_finite : (range fun w : W ↦ x w ≫ z).Finite) (s : S) :
    IsSeparatingFamily
      (Z := Σ' (w : W) (ψ : S.presheaf.stalk s ⟶ .of ℂ), Spec.map ψ ≫ S.fromSpecStalk s = x w ≫ z)
      fun ⟨w, ψ, h_factor⟩ ↦ (pullback.lift (x w) (Spec.map ψ) h_factor.symm :
        Spec (.of ℂ) ⟶ pullback z (S.fromSpecStalk s)) := by sorry

lemma stalk_eq_zero_of_forall_factor {S : Scheme} [IsReduced S] {J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {x : S} (a : S.presheaf.stalk x)
    (h_vanish : ∀ (i : J) (ψ : S.presheaf.stalk x ⟶ .of ℂ),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i → ψ a = 0) :
    a = 0 := by sorry

lemma stalk_eq_zero_of_dense {S : Scheme} [IsReduced S] {J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {x : S} (a : S.presheaf.stalk x)
    (h_vanish : ∀ p : Σ' (i : J) (ψ : S.presheaf.stalk x ⟶ .of ℂ),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i, p.snd.fst a = 0) : a = 0 := by sorry

open MonoidalCategory IsSchemeTheoreticallyDominant LocallyOfFiniteType CartesianMonoidalCategory

lemma dense_smoothLocus_of_isDenseFamily {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
    {J : Type} [Finite J] {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {X : Scheme}
    (f : X ⟶ S) [LocallyOfFiniteType f] [Flat f] [IsReduced X] [IsLocallyNoetherian X] :
    Dense (f.smoothLocus : Set X) := by sorry

lemma IsSeparatingFamily.prod {S : Scheme} [IsReduced S] {A B : Over S} {V W J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} {η : W → (Spec (.of ℂ) ⟶ S)} [LocallyOfFiniteType A.hom]
    [LocallyOfFiniteType B.hom] [IsLocallyNoetherian S] [Flat A.hom] [Flat B.hom]
    {y : ∀ w : W, Over.mk (η w) ⟶ B} {e : ∀ w : W, V → (Over.mk (η w) ⟶ A)}
    (hy : IsSeparatingFamily fun w : W ↦ (y w).left) (hξ : IsDenseFamily ξ)
    (h_red : IsReduced A.left)
    (he : ∀ w : W, IsDenseFamily fun v : V ↦
      (pullback.lift (e w v).left (𝟙 (Spec (.of ℂ))) (e w v).w :
        Spec (.of ℂ) ⟶ pullback A.hom (η w))) :
    IsSeparatingFamily fun ((w, v) : W × V) ↦
      ((CartesianMonoidalCategory.lift (e w v) (y w)).left : Spec (.of ℂ) ⟶ (A ⊗ B).left) := by sorry

end New
