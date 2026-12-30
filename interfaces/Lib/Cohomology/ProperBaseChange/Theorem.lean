import Lib.Cohomology.Etale.ProperFunctors
import Lib.Cohomology.ProjectiveLine.ChernClass
import Lib.Cohomology.ProperBaseChange.SubringSplitting

noncomputable section

section ProperBaseChange2

open CategoryTheory CommRingCat Subfunctor IsLocalRing Ideal Quotient New.Variety ResiduePlace
  absIntegrallyClosedSubrings Filter Comparison ULift Functor Subring RingHom

lemma New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup {Λ : Ab} {F : Type} [Field F]
    {D : CommRingCat} [PreValuationRing D] (J : Ideal D) {γ : D →+* F}
    (c : Set (absIntegrallyClosedSubrings γ)) [hc : IsDirectedOrder c] [hne : Nonempty c] :
    ∃ m : Limits.Cocone (Subtype.mono_coe fun B : absIntegrallyClosedSubrings γ ↦ B ∈ c).functor,

      m.pt.val = ⨆ B : c, B.val.val ∧

      IsFilteredColimit ((quotientFunctor J γ ⋙ locConstSpec Λ).mapCocone m) := by sorry

section ValueMap

variable {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

private def New.Variety.ResiduePlace.residueValue {C : CommRingCat} (y : killingPlaces z q C) :
    finiteValueSubring z y →+* C :=
  .liftOfSurjective _ (rangeRestrict_surjective _)
    ⟨(snd P C).domRestrict (placeGraph y.val), fun w hw ↦
      placeGraph_unique w.prop
        (y.prop w.val.1 ((ker_algebraMap_residueField q).le
          (congrArg Subtype.val (RingHom.mem_ker.mp hw))))⟩

private lemma New.Variety.ResiduePlace.residueValue_apply {C : CommRingCat}
    {y : killingPlaces z q C} {t : P} {c : C} (h_graph : (t, c) ∈ placeGraph y.val) :
    residueValue y ⟨_, ⟨(t, c), h_graph⟩, rfl⟩ = c := by sorry

private lemma New.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    {C : CommRingCat} (x : (placesFiniteOn z J B.val).toFunctor.obj C) :
    extendedIdeal J ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom) B ≤
      RingHom.ker ((residueValue x.val).comp (B.val.inclusion x.prop.right)) := by sorry

def New.Variety.ResiduePlace.valueMap {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D}
    {ξ : Y.obj P} {q : Ideal P} [q.IsMaximal] (z : ValuativeLift s ξ) (J : Ideal D)
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B) where
  app C := ↾fun x ↦ ⟨ofHom (lift _ ((residueValue x.val).comp (B.val.inclusion x.prop.right))
    (extendedIdeal_le_ker_residueValue_comp x))⟩
  naturality C C' k := by

    ext x
    congrm ⟨?_⟩
    ext ⟨u, ht⟩
    obtain ⟨w, rfl⟩ := x.prop.2 ht

    have h_mem :
        (w.val.1, residueValue x.val ⟨_, ⟨w.val, w.prop⟩, rfl⟩) ∈ placeGraph x.val.val := by
      simpa only [residueValue_apply w.prop] using w.prop
    exact residueValue_apply (placeGraph_map h_mem)

lemma New.Variety.ResiduePlace.baseRingMap_valueMap_mk {Y : PointFunctor} {D P : CommRingCat}
    {s : Y ⟶ reprBy D} {ξ : Y.obj P} {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal]
    {J : Ideal D}
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
    {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
    (ht : algebraMap P q.ResidueField t ∈ B.val) (h_graph : (t, c) ∈ placeGraph x.val.val) :
    baseRingMap (B := C) (valueMap z J B) x
      (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c := by sorry

end ValueMap

lemma New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem {Λ : Ab} {Y : PointFunctor}
    {D P : CommRingCat}
    [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D} {ξ : Y.obj P}
    {z : ValuativeLift s ξ} {q : Ideal P} [hq : q.IsMaximal] {J : Ideal D} [hJ : J.IsPrime]
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val)
    {v : (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) v x (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c) :
    IsAcyclicOver (mapOnTests v) Λ := by sorry

section ValueMaps

variable {Λ : Ab} {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

private lemma New.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq
    {v : ∀ B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom),
      (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
      {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) (v B) x
          (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c)
    (h_anti : Antitone fun B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom) ↦ placesFiniteOn z J B.val)
    (n : ℕ) {B B' : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (l : B ⟶ B') (f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B) :
    (TestCohomology.antitoneFamily h_anti Λ n).map l (locConstClass (mapOnTests (v B)) n f) =
      locConstClass (mapOnTests (v B')) n ((quotientFunctor J _ ⋙ locConstSpec Λ).map l f) := by sorry

private lemma New.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting
    [IsAlgClosed q.ResidueField]
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    placesFiniteOn z J B₃.val = placesFiniteOn z J B₁.val ⊓ placesFiniteOn z J B₂.val := by sorry

private lemma New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting
    [IsAlgClosed q.ResidueField]
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    IsCohomDense (locConstCoeff Λ)
      (((placesFiniteOn z J B₁.val ⊔ placesFiniteOn z J B₂.val).preimage
        (placesFiniteOn z J B.val).ι).whisker testIncl) := by sorry

private lemma New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting
    [IsAlgClosed q.ResidueField]
    {v : ∀ B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom),
      (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
      {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) (v B) x
          (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c)
    (h_anti : Antitone fun B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom) ↦ placesFiniteOn z J B.val)
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃)
    (h_exact : IsMayerVietorisExact (quotientFunctor J _ ⋙ locConstSpec Λ)
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le)
    (n : ℕ) (h_inj₃ : Function.Injective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) 0))
    (h_surj₃ : ∀ m < n, Function.Surjective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) m))
    (y : (TestCohomology.antitoneFamily h_anti Λ n).obj B)
    (h_above₁ : ∃ f₁ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₁,
      locConstClass (mapOnTests (v B₁)) n f₁ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_left.le.hom y)
    (h_above₂ : ∃ f₂ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₂,
      locConstClass (mapOnTests (v B₂)) n f₂ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_right.le.hom y) :
    ∃ f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B,
      locConstClass (mapOnTests (v B)) n f = y := by sorry

end ValueMaps

lemma New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn {ℓ : ℕ} [ThePrime ℓ]
  {Y : PointFunctor}
    {D P : CommRingCat} [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D}
      {ξ : Y.obj P}
    (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : D)) {q : Ideal P} [q.IsMaximal] (J : Ideal D)
    [J.IsPrime] (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    ∃ σ : ((placesFiniteOn z J B.val).whisker testIncl).toFunctor ⟶
        testIncl ⋙ reprBy ((quotientFunctor J _).obj B),
      IsAcyclicOver σ ⟨ZMod ℓ⟩ := by sorry

lemma New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces {ℓ : ℕ} [ThePrime ℓ]
    {A : Type} [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩}
    {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) (q : Ideal P) [q.IsMaximal] :
    IsTestCohomEquiv ⟨ZMod ℓ⟩
      ((killingPlaces z q).fromPreimage
        ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι) := by sorry

lemma New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces {Y : PointFunctor}
    {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P} (z : ValuativeLift s ξ) :
    IsZeroLocusFamily (killingPlaces z) := by sorry

lemma New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre {ℓ : ℕ} [ThePrime ℓ] {A : Type}
    [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩} {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι := by sorry

lemma New.Variety.IsProperOver.proper_base_change {ℓ : ℕ} [ThePrime ℓ] {Y : CommRingCat ⥤ Type 1}
    {A : Type} [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {s : Y ⟶ reprBy ⟨A⟩}
    (hs : IsProperOver s) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (zeroPoints s (maximalIdeal A)).ι := by sorry

end ProperBaseChange2

namespace New.Variety

section FieldExtension

open CategoryTheory RingHom CommRingCat Ideal TestCohomology Subfunctor IsLocalRing Algebra
  PrimeSpectrum Set

lemma TestCohomology.map_eq_zero_of_factors {n : ℕ} {W : CommRingCat ⥤ Type 1} {Λ : Ab}
    {X Z : PointFunctor} {v : W ⟶ X} {v' : Z ⟶ X}
    {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {w : Z ⟶ W} (h_fac : w ≫ v = v') :
    map Λ (X := W) (Y := X) v n x = 0 → map Λ (X := Z) (Y := X) v' n x = 0 := by sorry

private lemma TestCohomology.map_id_apply {n : ℕ} {Λ : Ab} {X : PointFunctor}
    (x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n) : map Λ (𝟙 X) n x = x := by sorry

lemma IsProperOver.injective_map_residue {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ]
    {R : CommRingCat} {s : W ⟶ reprBy R} (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R)) {A : Type}
    [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {a : R ⟶ of A} :
    Function.Injective
      (TestCohomology.map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (residue A)) (a := a) rfl)
        n) := by sorry

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

lemma IsProperOver.isTestCohomEquiv_field_extension (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    {a : R ⟶ S} {b : R ⟶ T} {φ : S ⟶ T} (h_comp : a ≫ φ = b) (hS : IsField S) (hT : IsField T)
    (hS_aic : IsAbsIntegrallyClosed S) (hT_aic : IsAbsIntegrallyClosed T) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (baseChangeTransition s φ h_comp) := by sorry

private lemma unitPoints_singleton_le_of_forall_dvd {X : PointFunctor} {B : CommRingCat}
    (p : X ⟶ reprBy B) {I : Set B} {b : B} (hb : ∀ c ∈ I, c ∣ b) :
    unitPoints p {b} ≤ unitPoints p I := by sorry

private lemma map_unitPoints_ι_eq_zero_of_forall_dvd {Λ : Ab} {X : PointFunctor} {B : CommRingCat}
    {p : X ⟶ reprBy B} {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {I : Set B} {d : B}
    (hd : ∀ c ∈ I, c ∣ d) (hI : map Λ (unitPoints p I).ι n x = 0) :
    map Λ (unitPoints p {d}).ι n x = 0 := by sorry

private lemma map_unitPoints_ι_add_eq_zero {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} {b c : T.obj}
    (hb : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0)
    (hc : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {c}).ι n x = 0) :
    map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b + c}).ι n x = 0 := by sorry

private def unitVanishingIdeal (T : TestRing) (a : R ⟶ of T.obj)
    (x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n) :
    Ideal T.obj where
  carrier := {b : T.obj | map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0}
  add_mem' hb hc := map_unitPoints_ι_add_eq_zero hb hc

  zero_mem' := hasPartitions_locConstCoeff.eq_zero_of_zero_ring (by simp [unitPoints]) ..
  smul_mem' _ _ hb := map_unitPoints_ι_eq_zero_of_forall_dvd (by simp) hb

private lemma exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero (hs : IsProperOver s)
    (hℓ : IsUnit (ℓ : R)) {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n}
    (P : PrimeSpectrum T.obj)
    (hP : map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
      x = 0) :
    ∃ b ∉ P.asIdeal, map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0 := by sorry

lemma IsProperOver.isOpen_zero_set_and_eq_zero (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    (T : TestRing) {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} :
    let z := {P : PrimeSpectrum T.obj | TestCohomology.map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
        x = 0}
    IsOpen z ∧ (z = univ → x = 0) := by sorry

end FieldExtension

section ProperBaseChange

open CategoryTheory MonoidalCategory CommRingCat Function projLine Ideal AddEquiv Functor
  InvertsPrime

variable {ℓ : ℕ} {A : Type} [CommRing A] {X : CommRingCat ⥤ Type 1} {D : Type _} [Category D]
  (g : D ⥤ TestOver A) (I : IdealFamily (elementsProj (X ⊗ reprBy (CommRingCat.of A))))
  (c : TestOver A)

lemma isProperOver_projLinePow (ι : Type) :
    IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda (Opposite.op (CommRingCat.of ℤ))).from
      (projLinePow ι)) := by sorry

def residueTest (P : PrimeSpectrum c.1) : Under c :=

  have := (c.2.exists_valuationSubring_atPrime P).1
  Under.mk (Y := ⟨CommAlgCat.of A P.1.ResidueField, isTest_of_preValuationRing⟩)
    ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

structure IsDetectedAtPoints (F : AbFunctor D) : Prop where

  isOpen_zero_set_and_eq_zero (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n) :
    let z := {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}
    IsOpen z ∧ (z = Set.univ → x = 0)

  isCohomEquiv_map_of_isField (V k : TestOver A) (φ : V ⟶ k) (hV : IsField V.obj)
    (hk : IsField k.obj) :
    IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=

  I.whisker
    (sectionLift (ringOf (testOfPoint A X))
      ⟨fun a ↦ (a.2, ⟨ofHom (algebraMap A a.1.1)⟩), fun f ↦
        congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)

private def botLocusBaseChange (p : X ⟶ reprBy (CommRingCat.of ℤ)) :
    Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
  ⟨fun C ↦ {x : (baseChangeOf p (zIsInitial.to (CommRingCat.of A))).obj C | I.ideal
    (Functor.elementsMk _ C x.1) = ⊥},
    fun {C C'} f x ↦ @I.botLocus.map (Functor.elementsMk _ C x.1)
      (Functor.elementsMk _ C' ((baseChangeOf p (zIsInitial.to (of A))).map f x).1) ⟨f, rfl⟩ ⟨⟩⟩

private lemma isProperOver_botLocusBaseChange {p : X ⟶ reprBy (CommRingCat.of ℤ)}
    (hX : IsProperOver p) :
    IsProperOver ((botLocusBaseChange I p).ι ≫
      fibreProd.snd p (reprMap (zIsInitial.to (of A)))) := by sorry

lemma IdealFamily.isDetectedAtPoints_of_proper [InvertsPrime A ℓ]
    {p : X ⟶ reprBy (CommRingCat.of ℤ)} (hX : IsProperOver p)
    {F : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements ⥤ AddCommGrpCat}
    (β : locConstAlong (testOfPoint A X) ⟶ F)
    (hβ : ∀ a : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements, I.pullToTests.ideal a = ⊥ → Bijective (β a))
    (h_dense : IsCohomDense F I.pullToTests.botLocus) :
    IsDetectedAtPoints (testOfPoint A X) F := by sorry

end ProperBaseChange

end New.Variety

end
