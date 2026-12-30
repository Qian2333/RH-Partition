import Lib.General.Geometry.LineBundles
import Lib.General.Groups.CongruenceSubgroups

noncomputable section

section AbelianScheme

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Adjunction
  CommRingCat Over Equiv Obj AddMonObj AddGrpObj Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

class abbrev AddObj :=
  AddGrpObj A, IsCommAddMonObj A

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

class ModuleObj [AddObj A] where

  [homModule (T : Over S) : Module O (T ⟶ A)]

  comp_smul {T' T : Over S} (a : T' ⟶ T) (c : O) (x : T ⟶ A) : a ≫ (c • x : T ⟶ A) = c • a ≫ x

attribute [reducible, instance] ModuleObj.homModule

class IsAbelianScheme extends AddObj A, Smooth A.hom, IsProper A.hom where

  nsmul_surjective : ∀ m ≠ (0 : ℕ), Surjective (m • 𝟙 A).left

variable {A B T X Y : Over S} [AddObj A] [AddObj B]
  {R : outParam Type} [CommRing R] [ModuleObj R A] [ModuleObj R B] (c : R) (f : A ⟶ B)

structure IsGroupBaseChange {B : Over S'} [AddObj B] [ModuleObj R B]
    (p : (Over.map b).obj B ⟶ A) where

  isPullback : IsPullback p.left B.hom A.hom b

  linear {U : Over S'} : IsLinearMap R (@(Over.map b).map U B · ≫ p)

abbrev IsAdditive : Prop := IsAddMonHom f

class abbrev IsIsogeny :=
  IsAddMonHom f, IsFinite f.left, Flat f.left, Surjective f.left

class IsLinear extends IsAddMonHom f where

  smul_id_comp (c : R) : (c • 𝟙 A) ≫ f = c • f

variable {f}

@[simp]
lemma IsLinear.smul_comp [hf : IsLinear f] (t : T ⟶ A) : (c • t : T ⟶ A) ≫ f = c • t ≫ f := by sorry

attribute [simp] ModuleObj.comp_smul

lemma isAdditive_of_universal (h_univ : (fst A A + snd A A) ≫ f = fst A A ≫ f + snd A A ≫ f) :
    IsAdditive f := by sorry

instance (priority := low) : ModuleObj ℤ A := ⟨by simp [comp_zsmul]⟩

omit [ModuleObj R A] in

instance [IsAdditive f] : IsAdditive (c • f) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "A", "B", "inst._@.Lib.Shimura.AbelianScheme.Basic.2142511254._hygCtx._hyg.26", "inst._@.Lib.Shimura.AbelianScheme.Basic.2142511254._hygCtx._hyg.29", "R", "inst._@.Lib.Shimura.AbelianScheme.Basic.2142511254._hygCtx._hyg.34", "inst._@.Lib.Shimura.AbelianScheme.Basic.2142511254._hygCtx._hyg.41", "c", "f", "inst._@.Lib.Shimura.AbelianScheme.Basic.2142511254._hygCtx._hyg.51"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[irreducible]
instance pullbackAddObj : AddObj ((pullback b).obj A) where

  add_comm := by simp [← LaxBraided.braided_assoc, ↓← map_comp, IsCommAddMonObj.add_comm]

instance : ModuleObj R ((pullback b).obj A) where

  homModule _ :=
    AddEquiv.module _
      (.symm ⟨(mapPullbackAdj b).homEquiv .., by
        delta pullbackAddObj
        simp [homEquiv, Functor.map_add', comp_add]⟩)
  comp_smul := by simp [smul_def, ← homEquiv_naturality_left, homEquiv_counit]

variable (c : Pic A.left) (x y : T ⟶ A) (f : X ⟶ Y) (z : 𝟙_ (Over S) ⟶ A)

instance [IsIso f] : IsIso f.left := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "X", "Y", "f", "inst._@.Lib.Shimura.AbelianScheme.Basic.2327979353._hygCtx._hyg.79"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "X", "Y", "f", "inst._@.Lib.Shimura.AbelianScheme.Basic.520819405._hygCtx._hyg.79", "inst._@.Lib.Shimura.AbelianScheme.Basic.520819405._hygCtx._hyg.82"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {X Y S : Scheme} {d : ℕ} (f : X ⟶ S) (g : Y ⟶ S) [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d (Limits.pullback.snd f g) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "Y", "S", "d", "f", "g", "inst._@.Lib.Shimura.AbelianScheme.Basic.1307552669._hygCtx._hyg.95"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev specOver (R B : Type) [CommRing.{0} R] [CommRing B] [Algebra R B] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (ofHom (algebraMap R B)))

@[simp]
abbrev translation : A ⟶ A := 𝟙 A + toUnit A ≫ z

instance : IsIso (translation z) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "A", "inst._@.Lib.Shimura.AbelianScheme.Basic.960978459._hygCtx._hyg.26", "z"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace Pic

def atPoint : Pic T.left := c.pull x.left

def pairing : Pic T.left := c.atPoint (x + y) - c.atPoint x - c.atPoint y + c.atPoint 0

def ParallelogramLaw : Prop :=
  ∀ ⦃T : Over S⦄ (x y : T ⟶ A),
    c.atPoint (x + y) + c.atPoint (x - y) + 2 • c.atPoint 0 = 2 • (c.atPoint x + c.atPoint y)

end Pic

end New

end AbelianScheme

open CategoryTheory in

private lemma CategoryTheory.Over.left_comp_left_eq_of_map_comp_eq {C : Type*} [Category C]
    {X Y : C} {b : X ⟶ Y} {U : Over X} {V : Over Y} {p : (Over.map b).obj U ⟶ V} {u : U ⟶ U}
    {v : V ⟶ V} (h_comm : (Over.map b).map u ≫ p = p ≫ v) : u.left ≫ p.left = p.left ≫ v.left := by sorry

namespace New.IsGroupBaseChange

open CategoryTheory MonoidalCategory Over CartesianMonoidalCategory

variable {S S' : AlgebraicGeometry.Scheme} {b : S' ⟶ S} {O : Type} [CommRing O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (A := A) (B := A') b p)

@[simps! -isSimp apply]
def pointEquiv {T : Over S'} : (T ⟶ A') ≃ₗ[O] ((Over.map b).obj T ⟶ A) :=

  LinearEquiv.mk (h.linear (U := T)).mk' (fun u ↦ homMk (h.isPullback.lift u.left T.hom u.w))
    (by

      have h_ext : ∀ (W : AlgebraicGeometry.Scheme) (k l : W ⟶ A'.left),
          k ≫ p.left = l ≫ p.left → k ≫ A'.hom = l ≫ A'.hom → k = l :=
        fun W k l ↦ h.isPullback.hom_ext
      cat_disch)
    (by cat_disch)

def pullSection : (𝟙_ (Over S) ⟶ A) →ₗ[O] 𝟙_ (Over S') ⟶ A' :=
  h.pointEquiv.symm.toLinearMap ∘ₗ
    ⟨⟨fun z ↦ toUnit ((Over.map b).obj (𝟙_ (Over S'))) ≫ z,
        comp_add (toUnit ((Over.map b).obj (𝟙_ (Over S'))))⟩,
      by simp⟩

@[reassoc]
lemma pullSection_comp (z : 𝟙_ (Over S) ⟶ A) : (h.pullSection z).left ≫ p.left = b ≫ z.left := by sorry

lemma atPoint_picClass_pull {T : Over S'} {ι : Type} {N : LineBundle A.left ι} (x : T ⟶ A') :
    Pic.atPoint (A := A') (T := T) (N.pull p.left).picClass x =
      (LineBundle.picClass (ι := ι) N).atPoint (h.pointEquiv x) := by sorry

lemma smul_id_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (m : O) :
    (m • 𝟙 A').left ≫ p.left = p.left ≫ (m • 𝟙 A).left := by sorry

lemma nsmul_id_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (m : ℕ) :
    (m • 𝟙 A').left ≫ p.left = p.left ≫ (m • 𝟙 A).left := by sorry

lemma translation_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (z : 𝟙_ (Over S) ⟶ A) :
    (translation (h.pullSection z)).left ≫ p.left = p.left ≫ (translation z).left := by sorry

lemma exists_hom_baseChange (h : IsGroupBaseChange (A := A) (B := A') b p) {c : S' ⟶ S}
    {B' : Over S'} {B : Over S} [AddObj B'] [AddObj B] [ModuleObj O B'] [ModuleObj O B]
    {q : (Over.map c).obj B' ⟶ B} (hB : IsGroupBaseChange c q)
    (F : Over.map c ⟶ Over.map b) (χ : A ⟶ B) [IsLinear χ] :
    ∃ ψ : A' ⟶ B',
      (∀ {T : Over S'} (u : T ⟶ A'), hB.pointEquiv (u ≫ ψ) = F.app T ≫ h.pointEquiv u ≫ χ) ∧
      IsLinear ψ ∧
      ∀ z : 𝟙_ (Over S) ⟶ A, h.pullSection z ≫ ψ = hB.pullSection (z ≫ χ) := by sorry

end New.IsGroupBaseChange

section KernelRing

open CategoryTheory AlgebraicGeometry Spec Over MorphismProperty AddMonObj

namespace New.Variety

variable {R : Type} [CommRing R] {A B : Over (Spec ⟨R⟩)} [AddObj B] {f : A ⟶ B}

omit [AddObj B] in

lemma locallyOfFinitePresentation_left [hB : LocallyOfFiniteType B.hom]
    [h : LocallyOfFinitePresentation A.hom] :
    LocallyOfFinitePresentation f.left := by sorry

lemma exists_isPullback_SpecMap {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom.{0} f] {C : CommRingCat}
    (i : Spec C ⟶ Y) :
    ∃ (P : CommRingCat) (φ : C ⟶ P) (j : Spec P ⟶ X),
      IsPullback j (Spec.map (R := C) (S := P) φ) f i := by sorry

open MonoidalCategory in

lemma eq_zero_iff_factors_zero_section :
    f = 0 ↔ ∃ l : A.left ⟶ (𝟙_ (Over (Spec (CommRingCat.of R)))).left, l ≫ ζ[B].left = f.left := by sorry

structure IsFiniteKernelRing (f : A ⟶ B) (S : CommAlgCat R) (ι : specOver R S ⟶ A) : Prop where

  finite : Module.Finite R S

  flat : ∀ [Flat f.left], Module.Flat R S

  isClosedImmersion : IsClosedImmersion ι.left

  comp_eq_zero : ι ≫ f = 0

  exists_comp_eq : ∀ ⦃T : Over (Spec (CommRingCat.of R))⦄ (y : T ⟶ A),
    y ≫ f = 0 → ∃ z : T ⟶ specOver R S, z ≫ ι = y

variable [IsSeparated B.hom]

instance : IsClosedImmersion ζ[B].left := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.Lib.Shimura.AbelianScheme.Basic.1638820321._hygCtx._hyg.3", "B", "inst._@.Lib.Shimura.AbelianScheme.Basic.1638820321._hygCtx._hyg.20", "inst._@.Lib.Shimura.AbelianScheme.Basic.1638820321._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_finite_kernel_ring (hf : IsFinite f.left) :
    ∃ (S : CommAlgCat R) (ι : specOver R S ⟶ A), IsFiniteKernelRing f S ι := by sorry

end New.Variety

end KernelRing

section ConstantFunctions

open CategoryTheory AlgebraicGeometry New.PointFn Scheme.Hom AddMonObj

def New.HasConstFunctions {X S : Scheme} (s : X ⟶ S) : Prop :=
  ∀ (c : Γ(X, ⊤)) (B : CommRingCat) (x y : Spec B ⟶ X),
    x ≫ s = y ≫ s → ofSection c B x = ofSection c B y

lemma New.Variety.hasConstFunctions_of_isPullback {k : Type} [Field k]
    {A : Over (Spec (CommRingCat.of k))}
    [IsAbelianScheme A] [IsIntegral A.left] {X : Scheme} {C : CommRingCat} {p : X ⟶ A.left}
    {s : X ⟶ Spec C} {q : Spec C ⟶ Spec (CommRingCat.of k)}
    (h_pullback : IsPullback (P := X) (Y := Spec C) p s A.hom q) :
    HasConstFunctions s := by sorry

end ConstantFunctions

end
