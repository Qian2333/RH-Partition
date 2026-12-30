import Lib.General.Geometry.PointsOfProperSchemes

noncomputable section

section TangentCoords

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Spec Over Matrix IsLocalRing

namespace New

section Definitions

variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  (f : X ⟶ S) [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V))
  (y : Over.mk t ⟶ A) [CommRing O] [ModuleObj O A] [Fintype ι] [DecidableEq ι] [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

lemma exists_isAffineOpen_landsIn [IsLocalRing B] (t : Spec B ⟶ X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ LandsIn t V := by sorry

class IsSqZeroExt (ψ : C ⟶ C') where

  coe_surjective : Function.Surjective ψ

  mul_eq_zero : ∀ {a b : C}, ψ a = 0 → ψ b = 0 → a * b = 0

def IsInfinitesimal : Prop := (homMk (Spec.map ψ) : mk (Spec.map ψ ≫ t) ⟶ mk t) ≫ y = 0

def tangentCoords (i : ι) : C :=
  PointFn.ofSection (z i) C y.1 - PointFn.ofSection (z i) C (0 : mk t ⟶ A).1

def IsEtaleChart (V : X.Opens) (z : ι → Γ(X, V)) : Prop :=
  ∀ ⦃C D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ S⦄ (x : Spec D ⟶ X) (l : ι → C),
    LandsIn x V → x ≫ f = Spec.map ψ ≫ t →
    ψ ∘ l = (fun s ↦ PointFn.ofSection s D x) ∘ z →
    ∃! y : mk t ⟶ mk f, Spec.map ψ ≫ y.1 = x ∧ (fun s ↦ PointFn.ofSection s C y.1) ∘ z = l

variable (R M) in

abbrev Variety.sqZeroReduction :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (TrivSqZeroExt R M)) :=
  specMap (fstHom R R M).toRingHom

instance isSqZeroExt_fstHom : IsSqZeroExt (ofHom (fstHom R R M).toRingHom) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "M", "inst._@.Lib.Shimura.AbelianScheme.TangentCoordinates.1261376299._hygCtx._hyg.91", "inst._@.Lib.Shimura.AbelianScheme.TangentCoordinates.1261376299._hygCtx._hyg.94", "inst._@.Lib.Shimura.AbelianScheme.TangentCoordinates.1261376299._hygCtx._hyg.97", "inst._@.Lib.Shimura.AbelianScheme.TangentCoordinates.1261376299._hygCtx._hyg.101", "inst._@.Lib.Shimura.AbelianScheme.TangentCoordinates.1261376299._hygCtx._hyg.108"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (A) in

def IsLieChart (s : Spec B ⟶ S) (V : A.left.Opens) (z : ι → Γ(A.left, V)) (m : O → Matrix ι ι B) :
    Prop :=
  IsEtaleChart A.hom V z ∧
  ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
    LandsIn (0 : mk t ⟶ A).left V ∧
    ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      (∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y) ∧
      ∀ x : mk t ⟶ A, IsInfinitesimal ψ x →
        tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x

def HasSignature (ρ : O →+* R) (b b' : O) (m : O → Matrix ι ι R) : Prop :=
  ∃ (X ξ : ι → R) (k : ι),
    IsUnit (X k) ∧ (∀ a : O, m a *ᵥ X = ρ a • X) ∧ m b - ρ b' • 1 = vecMulVec X ξ

end Definitions

variable {S X : Scheme} {A : Over S} {ι O : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  {f : X ⟶ S} [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} {ψ : C ⟶ C'} {z : ι → Γ(A.1, V)}
  {y : Over.mk t ⟶ A} [CommRing O] [ModuleObj O A]

lemma IsSqZeroExt.surjective_and_mul_eq_zero (hψ : IsSqZeroExt ψ) :
    (⇑ψ).Surjective ∧ ∀ a b : C, ψ a = 0 → ψ b = 0 → a * b = 0 := by sorry

lemma IsSqZeroExt.isNilpotent_ker (hψ : IsSqZeroExt ψ) : IsNilpotent (RingHom.ker ψ.hom) := by sorry

lemma IsSqZeroExt.surjective_specMap (hψ : IsSqZeroExt ψ) : Surjective (Spec.map ψ) := by sorry

lemma IsSqZeroExt.landsIn_of_comp (hψ : IsSqZeroExt ψ) {y : Spec C ⟶ X} {V : X.Opens}
    (h_in : LandsIn (Spec.map ψ ≫ y) V) : LandsIn y V := by sorry

open MvPolynomial Algebra FormallySmooth FormallyUnramified RingHom in

lemma exists_isEtaleChart (x : X) {d : ℕ} (hf : SmoothOfRelativeDimension d f) :
    ∃ V : X.Opens, ∃ z : Fin d → Γ(X, V), x ∈ V ∧ IsEtaleChart f V z := by sorry

@[simp]
lemma tangentCoords_zero : tangentCoords z (0 : mk t ⟶ A) = 0 := by sorry

lemma HasSignature.of_points [Fintype ι] [DecidableEq ι]
    {ρ : O →+* B} {b b' : O} {N : Sort*} {m : O → Matrix ι ι B}
    {σ : N → (B ⟶ D)} (h_inj : ∀ r : B, (∀ n : N, σ n r = 0) → r = 0)
    (h_points : ∀ n : N, HasSignature ((σ n).hom.comp ρ) b b' fun a : O ↦ (m a).map (σ n))
    (φ : B ⟶ C) [IsLocalRing C] (h_unit : IsUnit (φ (ρ b - ρ b'))) :
    HasSignature (φ.hom.comp ρ) b b' fun a : O ↦ (m a).map φ := by sorry

lemma IsInfinitesimal.smul (hy : IsInfinitesimal ψ y) (c : O) : IsInfinitesimal ψ (c • y) := by sorry

lemma IsInfinitesimal.map_comp_left (hy : IsInfinitesimal ψ y) :
    Spec.map ψ ≫ y.left = (0 : mk (Spec.map ψ ≫ t) ⟶ A).left := by sorry

lemma IsInfinitesimal.precomp (hy : IsInfinitesimal ψ y) {χ : C ⟶ D} {t' : Spec D ⟶ S}
    (a : mk t' ⟶ mk t) (ha_left : a.left = Spec.map χ) {φ : D ⟶ B} (κ : C' ⟶ B)
    (h_comm : χ ≫ φ = ψ ≫ κ) : IsInfinitesimal φ (a ≫ y) := by sorry

namespace IsEtaleChart

lemma existsUnique_tangentCoords_eq (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hψ : IsSqZeroExt ψ) (l : ι → C)
    (hl : ∀ k : ι, ψ (l k) = 0) :
    ∃! y : mk t ⟶ A, IsInfinitesimal ψ y ∧ tangentCoords z y = l := by sorry

lemma tangentCoords_comp (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y)
    {χ : C ⟶ D} {t' : Spec D ⟶ S} (a : mk t' ⟶ mk t)
    (ha_left : a.left = Spec.map χ) [hψ : IsSqZeroExt ψ] :
    tangentCoords z (a ≫ y) = χ ∘ tangentCoords z y := by sorry

lemma map_tangentCoords_eq_zero (_hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ]
    (k : ι) :
    ψ (tangentCoords z y k) = 0 := by sorry

lemma eq_zero_of_tangentCoords_eq_zero (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ]
    (h_dv : tangentCoords z y = 0) : y = 0 := by sorry

end IsEtaleChart

variable [Fintype ι]

lemma IsLieChart.isEtaleChart {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) : IsEtaleChart A.hom V z := by sorry

lemma IsLieChart.zero_landsIn {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t) :
    LandsIn (0 : mk t ⟶ A).left V := by sorry

lemma IsLieChart.tangentCoords_smul {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t)
    {ψ : C ⟶ C'} [IsSqZeroExt ψ] {y : mk t ⟶ A} (hy : IsInfinitesimal ψ y) (a : O) :
    tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y := by sorry

lemma IsLieChart.tangentCoords_add {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t)
    {ψ : C ⟶ C'} [IsSqZeroExt ψ] {y x : mk t ⟶ A} (hy : IsInfinitesimal ψ y)
    (hx : IsInfinitesimal ψ x) :
    tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x := by sorry

lemma IsLieChart.of_isEtaleChart {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_chart : IsEtaleChart A.hom V z)
    (h_zero : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : mk t ⟶ A).left V)
    (h_smul : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      ∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y)
    (h_add : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y x : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      IsInfinitesimal ψ x → tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x) :
    IsLieChart A s V z m := by sorry

lemma exists_isLieChart {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B]
    (s : Spec B ⟶ S) :
    ∃ (V : A.left.Opens) (z : Fin g → Γ(A.left, V)), ∃ m : O → Matrix (Fin g) (Fin g) B,
      ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      IsLieChart A t V z fun a : O ↦ (m a).map φ := by sorry

lemma IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (hy : IsInfinitesimal ψ y)
    [h : IsSqZeroExt ψ]
    {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s) (m : ℕ) :
    (IsUnit (m : C) → m • y = 0 → y = 0) ∧ ((m : C) = 0 → m • y = 0) := by sorry

lemma IsInfinitesimal.eq_zero_of_nsmul_eq_zero (hy : IsInfinitesimal ψ y) [IsSqZeroExt ψ] {g : ℕ}
    (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s) {m : ℕ}
    (hm : IsUnit (m : C)) (hmy : m • y = 0) : y = 0 := by sorry

lemma IsInfinitesimal.nsmul_eq_zero (hy : IsInfinitesimal ψ y) [IsSqZeroExt ψ] {g : ℕ}
    (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s) {m : ℕ}
    (hm : (m : C) = 0) : m • y = 0 := by sorry

end New

end TangentCoords

section TorsionUnramified

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory IsLocalRing Ideal Ideal.Quotient
  Spec AddMonObj

lemma New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero {R K : Type} {g : ℕ} [CommRing R]
    [IsLocalRing R]
    {B : Over (Spec ⟨R⟩)} [IsAbelianScheme B] (hd : SmoothOfRelativeDimension g B.hom) {m : ℕ}
    (h_unit : IsUnit (m : R)) {x : MonoidalCategoryStruct.tensorUnit (Over (Spec ⟨R⟩)) ⟶ B}
    (h_torsion : m • x = 0) [CommRing K] [Nontrivial K] {s : Spec ⟨K⟩ ⟶ Spec ⟨R⟩}
    (h_vanish : toUnit (Over.mk s) ≫ x = 0) : x = 0 := by sorry

end TorsionUnramified

end
