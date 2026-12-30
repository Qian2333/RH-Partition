import Lib.Cohomology.Etale.BijectiveComparisons

namespace New.Variety

open CategoryTheory Limits Subfunctor IsCohomEquiv Comparison Types biprod ShortComplex IsPushout

variable {C : Type _} [Category C] {F} {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

lemma mono_of_app_injective (h : ∀ A : C, Function.Injective (g A)) : Mono g := by sorry

lemma mayer_vietoris_shortExact :
    ∃ w : biprod.lift (freeAb.map ((U ⊓ V).homOfLe inf_le_left))
          (-freeAb.map (homOfLe inf_le_right)) ≫
        biprod.desc (freeAb.map (homOfLe le_sup_left)) (freeAb.map (homOfLe le_sup_right)) = 0,
      ShortExact
        ⟨biprod.lift (freeAb.map ((U ⊓ V).homOfLe inf_le_left))
            (-freeAb.map (homOfLe inf_le_right)),
          biprod.desc (freeAb.map (homOfLe le_sup_left)) (freeAb.map (homOfLe le_sup_right)),
          w⟩ := by sorry

lemma isCohomEquiv_iff_range [hg : Mono g] (h : range g = U) :
    IsCohomEquiv F (freeAb.map g) ↔ IsCohomEquiv F (freeAb.map U.ι) := by sorry

namespace IsCohomDense

lemma isCohomEquiv (h : IsCohomDense F U) : IsCohomEquiv F (freeAb.map U.ι) := by sorry

lemma preimage (h : IsCohomDense F U) (p : E ⟶ Y) : IsCohomDense (Y := E) F (U.preimage p) := by sorry

lemma of_top_le (h : ⊤ ≤ U) : IsCohomDense F U := by sorry

lemma trans (h : IsCohomDense F V) (k : IsCohomDense F (U.preimage V.ι)) : IsCohomDense F U := by sorry

lemma mono (h : IsCohomDense F U) (hU : U ≤ V) : IsCohomDense F V := by sorry

lemma of_preimage_le (h : IsCohomDense F U) (p : E ⟶ Y) {W : Subfunctor E}
    (hW : U.preimage p ≤ W) : IsCohomDense F W := by sorry

lemma inf (h : IsCohomDense F U) (hV : IsCohomDense F V) : IsCohomDense F (U ⊓ V) := by sorry

end IsCohomDense

end New.Variety

section ClosedClasses

open CategoryTheory ShortComplex Subfunctor Splitting Equiv

namespace New.Variety

variable {C : Type 1}
  {D : Type _} [Category C] [Category D]
  {P : AbFunctor C → Prop} {E Y : C ⥤ Type 1}

lemma IsClosedClass.freeAb_of_bijective (hP : IsClosedClass P) (g : E ⟶ Y)
    (h : AllBijective fun A : C ↦ g.app A) (h_E : P (freeAb E)) :
    P (freeAb Y) := by sorry

lemma IsClosedClass.freeAb_iSup (hP : IsClosedClass P) (S : Set (Subfunctor Y))
    (hPS : ∀ V ∈ S, P (freeAb V.toFunctor)) (hS : ∀ V ∈ S, ∀ W ∈ S, V ⊓ W ∈ S) {ι : Type}
    [Finite ι] {U : ι → Subfunctor Y} (hU : ∀ i : ι, U i ∈ S) :
    P (freeAb (iSup U).toFunctor) := by sorry

lemma IsClosedClass.comap (h : IsClosedClass P) (Φ : AbFunctor D ⥤ AbFunctor C) [IsExactFunctor Φ] :
    IsClosedClass fun N : D ⥤ Ab ↦ P (Φ N) := by sorry

end New.Variety

end ClosedClasses

namespace New.Variety

section Relations

open CategoryTheory Preadditive Subfunctor

variable {C : Type _} [Category C] {Y W : C ⥤ Type 1} {F} {n : ℕ} {ι : Type _} [Fintype ι]
  (c : ι → ℤ) (f : ι → (W ⟶ Y))

def relationLocus : Subfunctor W :=
  Subfunctor.mk (fun A ↦ {x : W.obj A | Cancels c fun i ↦ f i A x}) fun _ _ hx ↦
    hx.mono fun _ ↦ by simp_all

lemma relationLocus_sum_eq_zero :
    freeAb.map (relationLocus c f).ι ≫ ∑ i : ι, c i • freeAb.map (f i) = 0 := by sorry

private lemma H.mapHom_apply {M N : AbFunctor C} (α : M ⟶ N) : H.mapHom F M N n α = H.map F α n := by sorry

lemma H.sum_map_eq_zero_of_relationLocus {C : Type 1} [Category C] {Y W : C ⥤ Type 1}
    {F : AbFunctor C} {n : ℕ} {ι : Type _} [Fintype ι] (c : ι → ℤ) (f : ι → (W ⟶ Y))
    (h : IsCohomEquiv F (freeAb.map (relationLocus c f).ι)) (x : H (freeAb.obj Y) F n) :
    ∑ i : ι, c i • map F (freeAb.map (f i)) n x = 0 := by sorry

end Relations

section Partitions

open CategoryTheory Function Comparison Ideal IsCohomDense RingHom Limits H

variable {C : Type 1} [Category C]
  {Y : C ⥤ Type 1} {ι : C ⥤ CommRingCat} {F : AbFunctor C} {A : C} (hF : HasPartitions ι F)
  (e : ι A)

lemma H.push_bijective_of_points {G : AbFunctor C} (β : F ⟶ G)
    (hβ_bij : ∀ A : C, Y A → Bijective (β A)) (n : ℕ) :
    Bijective (push (freeAb Y) β n) := by sorry

lemma pointMap_bijective_of_existsUnique {L : C} (U : Subfunctor (reprBy A)) (z : U.toFunctor L)
    (h_unique : ∀ (D : C) (y : A ⟶ D), .up y ∈ U D → ∃! a : L ⟶ D, z.val.down ≫ a = y) :
    AllBijective fun D : C ↦ pointMap z D := by sorry

lemma exists_dvd_idempotent_of_notMem {E B : Type*} [Mul E] [CommRing B] {f : E → B}
    (h_compare : IsComparableRing f) {m : Ideal B} {g : B} (hm : IsMaximal m) (hg : g ∉ m) :
    ∃ e : E, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by sorry

abbrev elemKillingMaps : Subfunctor (reprBy A) where
  obj _ := {f | ι.map f.down e = 0}
  map := by
    delta reprBy reprFunctor
    simp_all

lemma preimage_pointMap_elemKillingMaps_sup {B : C} (k : A ⟶ B) :
    (elemKillingMaps e ⊔ elemKillingMaps (1 - e)).preimage (pointMap (⟨k⟩ : (reprBy A).obj B)) =
      elemKillingMaps (ι.map k e) ⊔ elemKillingMaps (1 - ι.map k e) := by sorry

lemma HasPartitions.eq_zero_of_zero_ring (hF : HasPartitions ι F)
    (h_zero_ring : ∀ B : C, Y B → (0 : ι B) = 1) (n : ℕ) (x : H (freeAb Y) F n) :
    x = 0 := by sorry

lemma bijective_map_prod_map_of_idempotent {B E : C} {π : A ⟶ B} {ρ : A ⟶ E}
    (he : IsIdempotentElem e) (π_kill : ι.map π e = 0) (π_surj : Surjective (ι.map π))
    (π_ker : RingHom.ker (ι.map π).hom ≤ Ideal.span {e}) (ρ_kill : ι.map ρ (1 - e) = 0)
    (ρ_surj : Surjective (ι.map ρ)) (ρ_ker : RingHom.ker (ι.map ρ).hom ≤ Ideal.span {1 - e}) :
    Bijective fun x : ι.obj A ↦ (ι.map π x, ι.map ρ x) := by sorry

lemma HasPartitions.isCohomDense_partition (hF : HasPartitions ι F) (e : ι A)
    (he : IsIdempotentElem e) :
    IsCohomDense F (elemKillingMaps e ⊔ elemKillingMaps (1 - e)) := by sorry

lemma HasPartitions.hasZariskiDescent (hF : HasPartitions ι F) {κ : C ⥤ CommRingCat} (η : ι ⟶ κ)
    (hη_inj : ∀ (A : C) (x : ι.obj A), η A x = 0 → x = 0)
    (h_compare : ∀ A : C, IsComparableRing (η A)) :
    HasZariskiDescent κ F := by sorry

end Partitions

section DenseRestriction

open CategoryTheory

variable {C : Type 1} [Category C] {F : AbFunctor C} {Y : C ⥤ Type 1} {n : ℕ} {X K : C ⥤ Type 1}
  {W : Subfunctor Y}

lemma H.map_map (u : X ⟶ Y) (v : Y ⟶ K) (x : H (freeAb.obj K) F n) :
    map F (freeAb.map u) n (map F (freeAb.map v) n x) = map F (freeAb.map (u ≫ v)) n x := by sorry

lemma IsCohomDense.isCohomEquiv_of_fromPreimage {u : X ⟶ Y} (hd : IsCohomDense F W)
    (h : IsCohomEquiv F (freeAb.map (W.fromPreimage u))) :
    IsCohomEquiv F (freeAb.map u) := by sorry

end DenseRestriction

end New.Variety

section LocConstPartitions

open PrimeSpectrum ULift CommRingCat Ideal Quotient

namespace New.Variety

lemma IsTest.isRadical_span_idempotent {A : Type*} [CommRing A] (h : IsTest A) {e : A}
    (he : IsIdempotentElem e) :
    (span {e}).IsRadical := by sorry

lemma hasPartitions_locConstCoeff {Λ : Ab} : HasPartitions testIncl (locConstCoeff Λ) := by sorry

end New.Variety

end LocConstPartitions
