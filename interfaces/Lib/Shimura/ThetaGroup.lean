import Lib.Shimura.AbelianScheme.Pairings

namespace New.Variety

section SectionLifts

open CategoryTheory AlgebraicGeometry LineBundle PointFn Spec AddMonObj

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {X : Over (Spec (CommRingCat.of R))} {X' : Over (Spec (CommRingCat.of R'))} {ι κ : Type}
  (L' : LineBundle X'.left κ) (L : LineBundle X.left ι) (f : X'.left ⟶ X.left)
  (Φ : L.H0 R → L'.H0 R') {Y : Over (Spec (CommRingCat.of R))} (F : Y ⟶ X) (h : L.IsLinearSystem)
  {N : LineBundle Y.1 κ} (φ : R →+* R') (hf : f ≫ X.hom = X'.hom ≫ Spec.map (CommRingCat.ofHom φ))
  {M : LineBundle X'.left ι} (e : M = L.pull f)

@[simp]
def IsPullbackVia (u : κ × ι → PointFn X'.left) : Prop :=

  (L'.mul (L.pull f).inv).IsFrame u ∧

  ∀ (s : L.H0 R) (i : κ) (a : ι) (B : CommRingCat) (t : Spec B ⟶ X'.left), LandsIn t (L'.opens i) →
    LandsIn (t ≫ f) (L.opens a) → (Φ s).val i B t = u (i, a) B t * s.val a B (t ≫ f)

def IsSectionLift : Prop := ∃ u : κ × ι → PointFn X'.left, IsPullbackVia L' L f Φ u

abbrev IsTranslationLift [AddObj X]
    (z : MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of R))) ⟶ X)
    (Φ : Module.End R (L.H0 R)) : Prop :=
  IsSectionLift L L (translation z).left Φ

variable {L' L f Φ}

def coordSection (j : ι) : L.H0 R :=
  ⟨fun i ↦ L.transition i j, h.isSection j, fun _ _ _ ht ↦ h.transition_eq_zero j ht⟩

lemma coordSection_val (i j : ι) : (coordSection h j).val i = L.transition i j := by sorry

lemma isSection_val (s : L.H0 R) : L.IsSection s.val := by sorry

lemma H0_ext {r s : L.H0 R}
    (h_agree : ∀ {i : ι}, (r.val i).IsRegularOn (L.opens i) → (s.val i).IsRegularOn (L.opens i) →
      ∀ (B : CommRingCat) (t : Spec B ⟶ X.left), LandsIn t (L.opens i) →
        r.val i B t = s.val i B t) :
    r = s := by sorry

@[local simp]
lemma H0_smul (a : R) (s : L.H0 R) (i : ι) (B : CommRingCat) (t : Spec B ⟶ X.left) :
    (a • s).val i B t = (preimage (t ≫ X.hom)).hom a * s.val i B t := by sorry

lemma IsSectionLift.picClass_eq : IsSectionLift L' L f Φ → L'.picClass = L.picClass.pull f := by sorry

@[simps! apply_coe]
noncomputable def pullSections : L.H0 R →ₛₗ[φ] M.H0 R' where
  toFun s :=
    ⟨fun i ↦ PointFn.pull f (s.1 i), by
      subst e
      exact ⟨s.2.1.pull f, fun i A t ht ↦ s.2.2 i A (t ≫ f) ht⟩⟩
  map_add' s s' := by
    ext
    simp
  map_smul' a s := by
    ext i A t

    rw [H0_smul]
    simp [hf]
    simp [← Category.assoc]

lemma exists_isPullbackVia (u : κ × ι → PointFn Y.left)
    (hu : (N.mul (L.pull F.left).inv).IsFrame u) :
    ∃ Φ : ↥(L.H0 R) →ₗ[R] ↥(N.H0 R), IsPullbackVia N L F.left Φ u := by sorry

lemma exists_isSectionLift (h_cls : N.picClass = L.picClass.pull F.left) :
    ∃ Φ : L.H0 R →ₗ[R] N.H0 R, IsSectionLift N L F.left Φ := by sorry

lemma IsSectionLift.pull_eq_of_coordSection {L' : LineBundle X'.left ι}
    (h' : L'.IsLinearSystem) {Φ : ↥(L.H0 R) → ↥(L'.H0 R')} {a : R'}
    (hΦ_lift : IsSectionLift L' L f Φ)
    (h_coord : ∀ j : ι, Φ (coordSection h j) = a • coordSection h' j) :
    L.pull f = L' := by sorry

lemma exists_isSectionLift_coordSection {s : ι → N.H0 R}
    (hs : ∀ (i : κ) (a : ι) (B : CommRingCat) (t : Spec B ⟶ Y.left), LandsIn t (N.opens i) →
      LandsIn (t ≫ F.left) (L.opens a) →
      (∃ j : ι, IsUnit ((s j).val i B t)) ∧
      ∀ j : ι, (s j).val i B t = (s a).val i B t * L.transition a j B (t ≫ F.left)) :
    ∃ Φ : L.H0 R →ₗ[R] N.H0 R,
      IsSectionLift N L F.left Φ ∧ ∀ j : ι, Φ (coordSection h j) = s j := by sorry

lemma isSectionLift_pullSections : IsSectionLift M L f (pullSections φ hf e) := by sorry

lemma pullSections_coordSection (i : ι) :
    pullSections φ hf e (coordSection h i) = coordSection (e ▸ h.pull f) i := by sorry

lemma IsSectionLift.comp {X'' : Over (Spec (CommRingCat.of R''))} {μ : Type}
    {L'' : LineBundle X''.left μ} {g : X''.left ⟶ X'.left} {Θ : ↥(L'.H0 R') → ↥(L''.H0 R'')}
    (hΘ : IsSectionLift (R' := R'') (X' := X'') (κ := μ) L'' L' g Θ)
    (hΦ : IsSectionLift L' L f Φ) :
    IsSectionLift L'' L (g ≫ f) (Θ ∘ Φ) := by sorry

lemma IsSectionLift.exists_eq_smul {Ψ : L.H0 R → L'.H0 R'} [AddObj X']
    (hX : HasConstFunctions X'.hom) (hΦ_lift : IsSectionLift L' L f Φ)
    (hΨ_lift : IsSectionLift L' L f Ψ) :
    ∃ c : R', ∀ s : L.H0 R, Φ s = c • Ψ s := by sorry

lemma IsSectionLift.injective [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (hΦ : IsSectionLift L' L f Φ) :
    Φ.Injective := by sorry

end SectionLifts

section ThetaStructure

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over Submodule Module Set AddChar
open scoped MonoidalCategory

attribute [local instance low] Fintype.ofFinite
open Nat (card)

variable {R : Type} [CommRing R] {A : Over (Spec ⟨R⟩)} {ι : Type}
  {L : LineBundle A.1 ι} [AddObj A] {z : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A}
  {Φ : Module.End R ↥(L.H0 R)} {H : Type} [AddCommGroup H]

lemma IsTranslationLift.mul {w : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A}
    {Ψ : Module.End R ↥(L.H0 R)} (hΦ : IsTranslationLift L z Φ) (hΨ : IsTranslationLift L w Ψ) :
    IsTranslationLift L (z + w) (Φ * Ψ) := by sorry

lemma IsTranslationLift.pow (hΦ : IsTranslationLift L z Φ) (k : ℕ) :
    IsTranslationLift L (k • z) (Φ ^ k) := by sorry

lemma exists_isTranslationLift_iff [IsLocalRing R] :
    (∃ Φ : Module.End R ↥(L.H0 R), IsTranslationLift L z Φ) ↔
      L.picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0 := by sorry

structure IsThetaStructure (Lg : AddSubgroup H)
    (η : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A))
    {N : LineBundle A.left H} (hN : N.IsLinearSystem) (c : H → AddChar H R) where

  neg_eq_swap (s t : H) : c s (-t) = c t s

  theta_law (m : ℤˣ) (s : H) : ∃ Φ : Module.End R (N.H0 R),
    IsSectionLift N N (((m : ℤ) • 𝟙 A) ≫ translation (η s)).left Φ ∧
    ∀ t : H, Φ (coordSection hN t) = c s t • coordSection hN ((m : ℤ) • (s + t))

  coordSection_eq_of_mem : ∀ s ∈ Lg, coordSection hN s = coordSection hN 0

  isUnit_card : IsUnit (card H : R)

  sum_sq_eq_zero [Fintype Lg] : ∀ s ∉ Lg, ∑ l : Lg, c s l ^ 2 = 0

variable {Lg : AddSubgroup H} {η : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)}
  {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c : H → AddChar H R}

lemma IsThetaStructure.pull_eq_of_intertwines (h : IsThetaStructure Lg η hN c) [Finite H]
    (h_span : span R (range (coordSection hN)) = ⊤)
    {A' : Over (Spec (CommRingCat.of R))} [AddObj A']
    {η' : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A')}
    {N' : LineBundle A'.left H} {hN' : N'.IsLinearSystem} {c' : H → AddChar H R}
    (h' : IsThetaStructure Lg η' hN' c') {f : A.left ⟶ A'.left}
    {T : ↥(N'.H0 R) → ↥(N.H0 R)} {U : H → Module.End R (N.H0 R)}
    (hU : ∀ s t : H, U s (coordSection hN t) = c s t • coordSection hN (s + t))
    (hT : IsSectionLift N N' f T)
    (h_intertwine : ∀ s : H, T (coordSection hN' s) = U s (T (coordSection hN' 0))) :
    N'.pull f = N := by sorry

lemma IsThetaStructure.pull_eq_of_picClass_eq (h : IsThetaStructure Lg η hN c) [Finite H]
    (h_const : HasConstFunctions A.hom) (h_span : span R (range (coordSection hN)) = ⊤)
    {A' : Over (Spec (CommRingCat.of R))} [AddObj A']
    {η' : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A')}
    {N' : LineBundle A'.left H} {hN' : N'.IsLinearSystem} {c' : H → AddChar H R}
    (h' : IsThetaStructure Lg η' hN' c') (h_odd : Odd (card H)) (f : A ⟶ A') [IsAdditive f]
    (hη : ∀ s : H, η s ≫ f = η' s) (h_cls : N.picClass = N'.picClass.pull f.left) :
    N'.pull f.left = N := by sorry

lemma IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift (h : IsThetaStructure Lg η hN c)
    [Finite H] (h_const : HasConstFunctions A.hom) (h_span : span R (range (coordSection hN)) = ⊤)
    (hE : N.IsProjEmbedding A.hom) {y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A}
    {Ψ : Module.End R ↥(N.H0 R)} (hΨ : IsTranslationLift N y Ψ) :
    card H • y = 0 := by sorry

end ThetaStructure

end New.Variety
