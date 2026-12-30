import Lib.General.Geometry.GeometricPoints
import Lib.General.Geometry.PointsOfProperSchemes

open CategoryTheory Category AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  Algebra TensorProduct HasRingHomProperty MorphismProperty RingHom Module Flat LinearMap
  IsLocalRing Over CommRingCat Ideal Scheme Spec IsLocalization AtPrime AddMonObj

lemma Ideal.map_maximalIdeal_eq_maximalIdeal_of_mem_minimalPrimes {R L : Type} [CommRing R]
    [IsLocalRing R] [CommRing L] [Algebra R L] {q : Ideal L} [q.IsPrime]
    (hq : q ∈ ((maximalIdeal R).map (algebraMap R L)).minimalPrimes)
    (h_red : IsReduced (L ⧸ (maximalIdeal R).map (algebraMap R L))) :
    (maximalIdeal R).map (algebraMap R (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by sorry

lemma rTensor_subtype_maximalIdeal_injective_of_map_eq_of_flat {R D P : Type} [CommRing R]
    [IsLocalRing R] [CommRing D] [IsLocalRing D] [CommRing P] [Algebra R D] [Algebra D P]
    [Algebra R P] [IsScalarTower R D P]
    (max_eq : (maximalIdeal R).map (algebraMap R D) = maximalIdeal D) (h_flat : Module.Flat R P) :
    Function.Injective ((maximalIdeal D).subtype.rTensor P) := by sorry

namespace New.Variety

lemma exists_isAdditive_comp_eq_of_isIsogeny {k : Type} [CommRing k] [IsArtinianRing k]
    {A B C : Over (Spec (of k))} [AddObj A] [IsAbelianScheme B] [IsAbelianScheme C] (f : A ⟶ B)
    [f_isog : IsIsogeny f] (g : A ⟶ C) [IsAdditive g]
    (h_loc : ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k S] [Module.Finite k S]
      [IsNoetherianRing S] (y : specOver k S ⟶ A), y ≫ f = 0 → y ≫ g = 0) :
    ∃ j : B ⟶ C, IsAdditive j ∧ f ≫ j = g := by sorry

lemma fst_comp_add_snd_comp_left_mem {S : Scheme.{0}} {B T Y : Over S} [AddObj B]
    {Q : MorphismProperty Scheme}
    [IsMultiplicative Q] [Q.IsStableUnderBaseChange] {x : T ⟶ B} (y : Y ⟶ B) (hx : Q x.left)
    (hY : Q Y.hom) :
    Q (SemiCartesianMonoidalCategory.fst T Y ≫ x +
      SemiCartesianMonoidalCategory.snd T Y ≫ y).left := by sorry

lemma isPullback_fst_comp_add {S : Scheme.{0}} {A B Z : Over S} [AddObj A] [AddObj B] (f : A ⟶ B)
    [IsAdditive f] (v : A ⊗ Z ⟶ B) :
    IsPullback (pullback.snd f v) (pullback.snd f v ≫ fst A Z + pullback.fst f v)
      (fst A Z ≫ f + v) f := by sorry

lemma flat_descendsAlong_fpqc :
    DescendsAlong (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @QuasiCompact) := by sorry

lemma flat_left_of_isPullback_flat {R : Type} [CommRing R] {A B : Over (Spec ⟨R⟩)}
    [IsAbelianScheme A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f]
    (hf_surj : Surjective f.left) (hf_qc : QuasiCompact f.left) {D : Type} [CommRing D]
    [Algebra R D] (u : specOver R D ⟶ B) (u_flat : Flat u.left)
    (D_surj : Surjective (specOver R D).hom) {X : Scheme.{0}} {j : X ⟶ A.left}
    {g : X ⟶ (specOver R D).left} (h_pb : IsPullback j g f.left u.left) (hg : Flat g) :
    Flat f.left := by sorry

lemma flat_of_isPullback_of_map_maximalIdeal_eq {R D : Type} [CommRing R] [IsLocalRing R]
    [CommRing D] [IsLocalRing D] [Algebra R D] {A B : Over (Spec ⟨R⟩)} [IsAbelianScheme A]
    [IsAbelianScheme B] (f : A ⟶ B) (f_fin : IsFinite f.left) (u : specOver R D ⟶ B)
    (u_flat : Flat u.left) (max_eq : (maximalIdeal R).map (algebraMap R D) = maximalIdeal D)
    {P : CommRingCat} {φ : of D ⟶ P} {j : Spec P ⟶ A.left}
    (h_pb : IsPullback j (Spec.map φ) f.left u.left) : φ.hom.Flat := by sorry

lemma isIsogeny_of_locallyQuasiFinite {R : Type} [CommRing R] [IsLocalRing R]
    {A B : Over (Spec ⟨R⟩)} [IsAbelianScheme A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f]
    (hf_quasi : LocallyQuasiFinite f.left) (hf_surj : Surjective f.left) :
    IsIsogeny f := by sorry

end New.Variety
