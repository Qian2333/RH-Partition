import Lib.Cohomology.ProjectiveLine.ConstantLineFormula
import Lib.PadicComparison.Duality.GoodPairs

namespace New.Variety

open CategoryTheory AlgebraicGeometry ObjectProperty Function Ideal nonZeroDivisors Algebra
  PrimeSpectrum CommRingCat Set Localization TensorProduct IsSmoothAt Comparison

set_option backward.isDefEq.respectTransparency false

section BaseChange

variable {R : CommRingCat} (A : Type) [CommRing A] [Algebra R A] (Y : Over (Spec R))

noncomputable def algToBaseChange :
    algPointsOf A R Y ⟶ forget₂ (CommAlg A) CommRingCat ⋙ geomPoints R A Y where

  app c :=
    ↾fun y ↦ ⟨(⟨y.1.1⟩, ⟨ofHom (algebraMap A c)⟩), congr(⟨$(Spec.homEquiv.eq_symm_apply.1 y.1.w)⟩)⟩
  naturality _ _ f := by
    ext
    exact baseChangeOf.ext rfl fun a ↦ (f.hom.commutes a).symm

lemma isBijective_algToBaseChange (F : AbFunctor TestRing) :
    (Comparison.restrict (TestOver.toTest A) F).IsBijective
      (freeAbMap (Y := testIncl ⋙ (geomPoints R A).obj Y)
        ((ι _).whiskerLeft (algToBaseChange A Y))) := by sorry

end BaseChange

variable {C : Type _} [Category C] {ℓ : ℕ} {R : CommRingCat} {A : Type} [CommRing A]
  [Algebra R A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (D : ComparedTheory g)

lemma ComparedTheory.mem_of_isClosedClass_of_isCharting [PreValuationRing A]
    {P : TestOver A ⥤ Ab → Prop} (hP : IsClosedClass P)
    (h_iff : ∀ {X : TestOver A ⥤ Type 1},
      P (freeAb X) ↔ D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre X)))
    {k : Type} [CommRing k] [Algebra k A] {X : CommAlg k ⥤ Type 1}
    (hV : ∃ V : Subfunctor X, IsCharting (k := k) V)
    (h_pt : P (freeAb (reprBy (TestOver.ofSelf A)))) :
    P (freeAb ((ι _ ⋙ restrictAlg k A) ⋙ X)) := by sorry

private lemma maximalIdeal_le_radical_span {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) (a : A⁰) : IsLocalRing.maximalIdeal A ≤ radical (span {(a : A)}) := by sorry

private lemma isBijective_restrict_restrictScalars_iff {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) [InvertsPrime A ℓ] {X : TestOver A ⥤ Type 1} :
    (Comparison.restrict (TestOver.restrictScalars A Ω)
      (locConstAlong (𝟭 (TestOver A)))).IsBijective
        (𝟙 (TestOver.restrictScalars A Ω ⋙ freeAb X)) ↔
      ∀ n : ℕ,
        Subsingleton (H (relFreeAb (offClosedFibre X)) (locConstAlong (𝟭 (TestOver A))) n) := by sorry

lemma isTestCohomEquiv_baseChangeTransition [ThePrime ℓ]
    {A : ClosurePlace} {p : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
    (hℓ : IsUnit (ℓ : A)) [Algebra R A] (Y : Over (Spec R)) [IsCharted Y R] :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (Y := geomPoints R A Y)
      (baseChangeTransition (pointsToBase Y.hom) (ofHom A.subtype) rfl) := by sorry

end New.Variety
