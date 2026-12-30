import Lib.Cohomology.Etale.FilteredLimits

noncomputable section

open Pi CategoryTheory CommRingCat IsLocalRing RingHom Ideal ResidueField Set algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

structure IsProperOver (s : Z ⟶ reprBy D) where

  diagonal_closed (C : CommRingCat) (x y : Z.obj C) :
    ∃ I : Ideal C, ∀ (C' : CommRingCat) (f : C ⟶ C'),
    Z.map f x = Z.map f y ↔ I ≤ ker f.hom

  valuative_cover : ∃ (T : CommRingCat) (a : Z.obj T),
    ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (z : Z.obj (of K)),
    (∀ d : D, baseRingMap (B := of K) s z d ∈ O) →
      ∃ u : T ⟶ of O, Z.map (u ≫ ofHom O.subtype) a = z

lemma IsProperOver.ext_of_jointly_injective (hs : IsProperOver s) {J : Sort*} {K : J → CommRingCat}
    (π : ∀ j : J, C ⟶ K j) (hπ : ∀ c : C, (∀ j : J, π j c = 0) → c = 0) {x y : Z.obj C}
    (h_eq : ∀ j : J, Z.map (π j) x = Z.map (π j) y) :
    x = y := by sorry

lemma IsProperOver.injective_map_valuationSubring (hs : IsProperOver s) (U : ValuationSubring F) :
    (Z.map (ofHom U.subtype) ·).Injective := by sorry

structure ResiduePlace where

  prime : PrimeSpectrum P

  valuationSubring : ValuationSubring prime.asIdeal.ResidueField

  base_mem (d : D) : ↑(α d) ∈ valuationSubring

namespace ResiduePlace

abbrev prodValuationRing : CommRingCat := of (∀ j : ResiduePlace α, j.valuationSubring)

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

abbrev projHom : prodValuationRing α ⟶ of j.valuationSubring :=
  ofHom (evalRingHom (fun j ↦ j.valuationSubring) j)

abbrev PlaceField : Type := j.prime.asIdeal.ResidueField

abbrev toFieldProd : prodValuationRing α ⟶ ⟨∀ j : ResiduePlace α, j.PlaceField⟩ :=
  ofHom (algebraMap ..)

lemma ne_zero_of_notMem_valuationSubring (h_notMem : ↑t ∉ j.valuationSubring) :
    ↑t ≠ (0 : j.PlaceField) := by sorry

open scoped Classical in

def denominator : j.valuationSubring :=
  if h : ↑t ∈ j.valuationSubring then 1 else
    ⟨t⁻¹, (j.valuationSubring.mem_or_inv_mem' t).resolve_left h⟩

def numerator : j.valuationSubring :=
  ⟨t * j.denominator t, by

    by_cases h_mem : ↑t ∈ j.valuationSubring
    · simp [denominator, h_mem]
    · simp [denominator, h_mem, mul_inv_cancel₀ (ne_zero_of_notMem_valuationSubring t j h_mem)]⟩

lemma isCoprime_denominator_numerator : IsCoprime (f (denominator t)) (f (numerator t)) := by sorry

def fractionGraph : Subring (P × C) :=
  letI : Algebra (prodValuationRing α) C := f.hom.toAlgebra
  ((⊥ : Subalgebra (prodValuationRing α) _).saturation
    (_ ⊓ (IsUnit.submonoid C).comap (snd ((j : ResiduePlace α) → j.PlaceField) C))
      inf_le_left).toSubring.comap
    ((algebraMap P (∀ j : ResiduePlace α, j.PlaceField)).prodMap (RingHom.id C))

structure ValuativeLift (ξ : Z P) where

  point : Z (prodValuationRing (baseRingMap s ξ))

  map_point_eq : Z.map toFieldProd point = Z.map (ofHom (algebraMap ..)) ξ

  isProperOver : IsProperOver s

  absolutely_flat (a : P) : ∃ y : P, y * a * a = a

  isAlgClosed_residueField (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

lemma mem_fractionGraph {c : C} :
    (t, c) ∈ fractionGraph f ↔ f (numerator t) = f (denominator t) * c := by sorry

def placeSpace : PointFunctor where
  obj C := ULift <| Quotient
    { r (f g : prodValuationRing (baseRingMap s ξ) ⟶ C) :=
        Z.map f z.point = Z.map g z.point ∧
        ∀ t : P, f (numerator t) * g (denominator t) = g (numerator t) * f (denominator t)
      iseqv := by

        constructor <;> intros <;> grind [!isCoprime_denominator_numerator, IsCoprime] }
  map k := ↾fun x ↦ ULift.up (x.1.map' (· ≫ k) (by simp_all [← map_mul]))
  map_id C := by
    ext ⟨⟨f⟩⟩
    rfl
  map_comp k k' := by
    ext ⟨⟨f⟩⟩
    rfl

def placeSpaceMap : placeSpace z ⟶ Z where
  app _ := ↾fun x ↦ x.1.lift (fun f ↦ Z.map f z.point) fun _ _ ↦ And.left
  naturality _ _ _ := by
    ext ⟨⟨f⟩⟩
    apply Z.map_comp_apply

variable {z} {R : Type} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal]
  (x : placeSpace z C)

lemma exists_algebraMap_residueField_comp_eq (g : P ⟶ of F) :
    ∃ᵉ (q : PrimeSpectrum P) (l : of q.asIdeal.ResidueField ⟶ of F),
      ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l = g := by sorry

def placeGraph : Subring (P × C) :=
  x.1.lift fractionGraph (by

    rintro _ _ ⟨⟩
    grind +extAll [mem_fractionGraph, isCoprime_denominator_numerator, IsCoprime])

lemma placeGraph_map {k : C ⟶ C'} {c : C} :
    ∀ {x : (placeSpace z).obj C}, (t, c) ∈ placeGraph x →
      (t, k c) ∈ placeGraph ((placeSpace z).map k x) := by sorry

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

def killingPlaces (I : Ideal P) : Subfunctor (placeSpace z) where
  obj _ := {x | ∀ t ∈ I, (t, 0) ∈ placeGraph x}
  map k x hx t ht := by simpa using placeGraph_map (k := k) (hx t ht)

def finiteValueSubring (y : killingPlaces z q C) : Subring q.ResidueField :=
  (((algebraMap P q.ResidueField).comp (fst P C)).domRestrict (placeGraph y.val)).range

def placesFiniteOn : Subfunctor (killingPlaces z q).toFunctor :=
  zeroPoints ((killingPlaces z q).ι ≫ placeSpaceMap z ≫ s) J ⊓
    { obj _ := {y | B ≤ finiteValueSubring z y}
      map k y hy u hb := by

        obtain ⟨⟨⟨t, c⟩, htc⟩, ht⟩ := hy hb
        exact ⟨⟨(t, k c), placeGraph_map htc⟩, ht⟩ }

variable {z J B x}

lemma placeGraph_unique {c d : C} (hc : (t, c) ∈ placeGraph x) (hd : (t, d) ∈ placeGraph x) :
    c = d := by sorry

lemma isRelAffine_killingPlaces (I : Ideal P) : IsRelAffine (killingPlaces z I).ι := by sorry

lemma mem_finiteValueSubring_iff {f : prodValuationRing (baseRingMap s ξ) ⟶ C}
    (h_kill : { down := ⟦f⟧ } ∈ (killingPlaces z q).obj C) :
    ↑t ∈ finiteValueSubring z (⟨⟨⟦f⟧⟩, h_kill⟩ : killingPlaces z q C) ↔
      IsUnit (f (denominator t)) := by sorry

lemma mem_fractionGraph_projHom {φ : of j.valuationSubring ⟶ C} (t : P)
    (h_mem : ↑t ∈ j.valuationSubring) :
    (t, φ ⟨t, h_mem⟩) ∈ fractionGraph (j.projHom ≫ φ) := by sorry

lemma projHom_mem_killingPlaces {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} (j : ResiduePlace (baseRingMap s ξ))
    (φ : of j.valuationSubring ⟶ C) :
    ⟨⟦projHom j ≫ φ⟧⟩ ∈ killingPlaces z j.prime.asIdeal C := by sorry

lemma isRelAffine_placesFiniteOn : IsRelAffine (placesFiniteOn z J B).ι := by sorry

lemma baseRingMap_mem_placeGraph {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {x : placeSpace z C} (d : D) :
    (baseRingMap s ξ d, baseRingMap (placeSpaceMap z ≫ s) x d) ∈ placeGraph x := by sorry

lemma exists_isLocalHom_eq_projHom_comp {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {R : Type} [CommRing R] [IsLocalRing R]
    (x : (placeSpace z).obj (of R)) :
    ∃ (j : ResiduePlace (baseRingMap s ξ)) (φ : j.valuationSubring →+* R),
      IsLocalHom φ ∧

      ∀ (O : ValuationSubring j.prime.asIdeal.ResidueField)
        (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O ≤ j.valuationSubring),
        x = ⟨⟦projHom ⟨j.prime, O, hO⟩ ≫ ofHom
          (φ.comp (O.inclusion j.valuationSubring h_le))⟧⟩ := by sorry

lemma isProperOver_placeSpace {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat} {s : Z ⟶ reprBy D}
    {ξ : Z P} {z : ValuativeLift s ξ} : IsProperOver (placeSpaceMap z ≫ s) := by sorry

private lemma exists_valuationSubring_eq_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) :
    ∃ (V : ValuationSubring q.ResidueField) (_ : ∀ d : D, ↑(baseRingMap s ξ d) ∈ V) (φ : V →+* R),
      finiteValueSubring z ⟨x, hq⟩ = V.toSubring ∧
      ∀ (O : ValuationSubring q.ResidueField) (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O)
        (h_le : O ≤ V),
        x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ ofHom (φ.comp (O.inclusion V h_le))⟧⟩ := by sorry

lemma finiteValueSubring_mem_or_inv_mem {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (t : q.ResidueField) :
    t ∈ finiteValueSubring z ⟨x, hq⟩ ∨ t⁻¹ ∈ finiteValueSubring z ⟨x, hq⟩ := by sorry

lemma exists_eq_projHom_comp_of_le_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (O : ValuationSubring q.ResidueField)
    (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O.toSubring ≤ finiteValueSubring z ⟨x, hq⟩) :
    ∃ φ : of O ⟶ ⟨R⟩, x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ φ⟧⟩ := by sorry

end ResiduePlace

end New.Variety

end
