import Lib.Cohomology.Etale.EllAdicCohomology
import Lib.Cohomology.Etale.RelativeChains
import Lib.General.Geometry.GeometricPoints
import Lib.General.Geometry.PointsOfProperSchemes

namespace New.Variety

open CategoryTheory Subfunctor Function Ideal Abelian.Ext LongExactSeq

variable {Λ : Ab.{0}} {R : Type} [CommRing R] {X Y : PointFunctor} {U V W : Subfunctor Y}

lemma IsRelAffine.preimage (h : IsRelAffine U.ι) (f : X ⟶ Y) : IsRelAffine (U.preimage f).ι := by sorry

private lemma map_biprod_lift_neg_biprodAddEquiv_symm {F M N N' : AbFunctor TestRing} (f : M ⟶ N)
    (g : M ⟶ N') {n : ℕ} (x : H N F n) (y : H N' F n) :
    H.map F (Limits.biprod.lift f (-g)) n (biprodAddEquiv.symm (x, y)) =
      H.map F f n x - H.map F g n y := by sorry

lemma TestCohomology.isCohomEquiv_sup_of_isCohomDense
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl))
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) :
    IsCohomEquiv (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) := by sorry

private lemma TestCohomology.prod_map_homOfLe_eq_comp (hUW : U ≤ W) (hVW : V ≤ W)
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) (n : ℕ) :
    ⇑((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) =
      biprodAddEquiv ∘
        H.map (locConstCoeff Λ) (Limits.biprod.desc (freeAb.map (homOfLe le_sup_left))
          (freeAb.map (homOfLe le_sup_right))) n ∘
        H.map (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) n := by sorry

lemma TestCohomology.mayer_vietoris_injective_of_sub_surjective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_surj : ∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ (U ⊓ V).toFunctor)) (locConstCoeff Λ) m,
      ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
        (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
        map Λ (homOfLe inf_le_left) m x - map Λ (homOfLe inf_le_right) m y = z) :
    Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by sorry

lemma TestCohomology.mayer_vietoris_bijective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_zero : ∀ B : CommRingCat, (U ⊓ V).toFunctor.obj B → (0 : B) = 1) :
    Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by sorry

lemma TestCohomology.mayer_vietoris_injective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    {T : Subfunctor Y} (hT : T = U ⊓ V) :
    ((∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ T.toFunctor)) (locConstCoeff Λ) m,
        ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
          (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
          map Λ (homOfLe (hT.le.trans inf_le_left)) m x -
            map Λ (homOfLe (hT.le.trans inf_le_right)) m y = z) →
      Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) ∧
    ((∀ B : CommRingCat, T.toFunctor.obj B → (0 : B) = 1) →
      Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) := by sorry

lemma forall_gt_of_chain_counterexample {α : Type*} [PartialOrder α] {a : α}
    {P : ∀ b : α, a < b → Prop}
    (h_chain : ∀ c : Set α,
      (∀ b ∈ c, ∃ h : a < b, ¬P b h) →
      IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (m : α) (h : a < m), ¬P m h ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ (m : α) (h : a < m), (∀ (b : α) (hb : m < b), P b (h.trans hb)) → P m h) (b : α)
    (hb : a < b) :
    P b hb := by sorry

lemma injective_of_isFilteredColimit_of_map_eq_zero {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (x : G.obj a), π a x = 0 →
      (∀ (b : α) (hab : a < b), G.map hab.le.hom x = 0) → x = 0)
    (a : α) :
    Injective (π a) := by sorry

lemma surjective_of_isFilteredColimit_of_exists_lift {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (y : K.obj a),
      (∀ (b : α) (hab : a < b), ∃ x : G.obj b, π b x = K.map hab.le.hom y) →
      ∃ x : G.obj a, π a x = y)
    (a : α) :
    Surjective (π a) := by sorry

structure IsZeroLocusFamily (U : Ideal R → Subfunctor Y) : Prop where

  isRelAffine (a : Ideal R) : IsRelAffine (U a).ι

  mem_sSup_iff {A : CommRingCat} {x : Y.obj A} {c : Set (Ideal R)} :
    x ∈ (U (sSup c)).obj A ↔ ∀ a ∈ c, x ∈ (U a).obj A

  subsingleton_of_mem_top {A : CommRingCat} {x : Y.obj A} (hx : x ∈ (U ⊤).obj A) : Subsingleton A

namespace IsZeroLocusFamily

variable {U : Ideal R → Subfunctor Y} {A : CommRingCat} {x : Y.obj A}

lemma mem_bot (hU : IsZeroLocusFamily U) : x ∈ (U ⊥).obj A := by sorry

lemma mem_sup_iff (hU : IsZeroLocusFamily U) {a b : Ideal R} :
    x ∈ (U (a ⊔ b)).obj A ↔ x ∈ (U a).obj A ∧ x ∈ (U b).obj A := by sorry

lemma antitone (hU : IsZeroLocusFamily U) : Antitone U := by sorry

lemma antitone_preimage (hU : IsZeroLocusFamily U) {Z : PointFunctor} (p : Z ⟶ Y) :
    Antitone fun a : Ideal R ↦ (U a).preimage p := by sorry

lemma subsingleton_of_mem_span_of_mem_span_one_sub (hU : IsZeroLocusFamily U) {e : R}
    (hx : x ∈ (U (span {e})).obj A) (hx' : x ∈ (U (span {1 - e})).obj A) : Subsingleton A := by sorry

end IsZeroLocusFamily

lemma isZeroLocusFamily_zeroPoints {S : CommRingCat} (s : X ⟶ reprBy S) :
    IsZeroLocusFamily fun J : Ideal S ↦ zeroPoints s J := by sorry

private lemma bijective_prod_map_sup_span_of_isCohomDense {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) {e : R}
    (h_dense : IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    {Z : PointFunctor} (p : Z ⟶ Y) (a : Ideal R) (n : ℕ) :
    Bijective
      ((TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {e}))) n).prod
        (TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {1 - e}))) n)) := by sorry

private lemma bijective_map_fromPreimage_or_exists_isIdempotentElem {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) (u : X ⟶ Y)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u))
    (a : Ideal R) (n : ℕ) :
    Bijective (TestCohomology.map Λ (fromPreimage (U a) u) n) ∨
      ∃ e : R, IsIdempotentElem e ∧ e ∉ a ∧ 1 - e ∉ a := by sorry

lemma IsTestCohomEquiv.of_connected (hX : IsCohomContinuous Λ X)
    (hY : IsCohomContinuous Λ Y) (u : X ⟶ Y) {U : Ideal R → Subfunctor Y} (hU : IsZeroLocusFamily U)
    (h_dense : ∀ e : R, IsIdempotentElem e →
      IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u)) :
    IsTestCohomEquiv Λ u := by sorry

end New.Variety

section ValuativeDensity

open CategoryTheory CommRingCat Ideal Subfunctor Function Pi RingHom

namespace New.Variety

lemma IsRelAffine.hasCohomDenseImage_of_lifts {X Y : PointFunctor} {p : X ⟶ Y} {Λ : Ab}
    (hp : IsRelAffine p)
    (h_lift : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K),
      Surjective (p.app (of O))) :
    HasCohomDenseImage Λ p := by sorry

lemma IsCohomDense.of_affine_cover {Y : CommRingCat ⥤ Type 1} {Λ : Ab}
    {U : Subfunctor (testIncl ⋙ Y)} {J : Type} [Finite J] {V : J → Subfunctor Y}
    (hV_rep : ∀ i : J, IsRelAffine (V i).ι)
    (h_cover : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (y : Y.obj (of O)),
      ∃ i : J, (V i).whisker testIncl ≤ U ∧ y ∈ (V i).obj (of O)) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by sorry

end New.Variety

end ValuativeDensity

namespace New.Variety.IsProperOver

open CategoryTheory CartesianMonoidalCategory CommRingCat Functor ResiduePlace Pi Limits

variable {Y Z : PointFunctor} {D T : CommRingCat.{0}} {s : Z ⟶ reprBy D} {Λ : Ab.{0}} {c : Y ⟶ Z}

lemma isRelAffine_pointMap (h : IsProperOver s) (y : Z.obj T) :
    IsRelAffine (pointMap y : reprBy T ⟶ Z) := by sorry

lemma of_isPullback (h : IsProperOver s) {V W : PointFunctor} {b : W ⟶ reprBy T} {v : V ⟶ Y}
    {q : V ⟶ Z} {p : Y ⟶ W} {u : Z ⟶ W} (hW : IsProperOver b) (h_pb : IsPullback q v u p)
    (hY : IsProperOver (p ≫ b)) (ψ : T ⟶ D) (hψ : u ≫ b = s ≫ reprMap ψ) :
    IsProperOver (q ≫ s) := by sorry

lemma _root_.New.Variety.isProperOver_id_reprBy {R : CommRingCat.{0}} :
    IsProperOver (𝟙 (reprBy R)) := by sorry

lemma baseChange (h : IsProperOver s) (φ : D ⟶ T) : IsProperOver (fibreProd.snd s (reprMap φ)) := by sorry

lemma hasCohomDenseImage_of_surjective (h : IsProperOver s) (hY : IsProperOver (c ≫ s))
    (h_surj : ∀ (k : Type) [Field k] [IsAlgClosed k], Function.Surjective (c.app (of k))) :
    HasCohomDenseImage Λ c := by sorry

lemma exists_valuativeLift_hasCohomDenseImage (h : IsProperOver s) :
    ∃ (P : CommRingCat) (ξ : Z.obj P) (z : ValuativeLift s ξ),
      HasCohomDenseImage Λ (placeSpaceMap z) := by sorry

lemma isCohomContinuous (h : IsProperOver s) : IsCohomContinuous Λ Z := by sorry

end New.Variety.IsProperOver

open CategoryTheory in

lemma New.Variety.IsProperOver.isCohomDense_of_coincidences {Λ : Ab}
    {Y Z : CommRingCat ⥤ Type 1} {D : CommRingCat} {s : Z ⟶ reprBy D}
    (h : IsProperOver s) {U : Subfunctor (testIncl ⋙ Y)}
    {J : Type} [Finite J] (P : J → (Y ⟶ Z))
    (h_pattern :
      ∀ {k : Type} [Field k] [IsAlgClosed k] (z : Y.obj (CommRingCat.of k)) (B : TestRing)
        (x : (testIncl ⋙ Y).obj B),
        (∀ i j : J, (P i).app (CommRingCat.of k) z = (P j).app (CommRingCat.of k) z →
          (P i).app B.obj x = (P j).app B.obj x) →
        x ∈ U.obj B) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by sorry

section Transfer

open CategoryTheory AlgebraicGeometry Fintype Set

attribute [local instance low] Fintype.ofFinite

lemma New.Variety.IsGaloisCovering.hasCohomDenseImage_geomPoints {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] [IsProper Y.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    HasCohomDenseImage Λ ((geomPoints R Ω).map c) := by sorry

lemma New.Variety.IsGaloisCovering.isCohomDense_permutedPairs {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    IsCohomDense (locConstCoeff Λ)
      (permutedPairs (fun g : Δ ↦ mapOnTests ((geomPoints R Ω).map (a g).asHom))
        (mapOnTests ((geomPoints R Ω).map c))) := by sorry

open TensorProduct in

lemma New.Variety.ellAdicCohom.transfer {R : CommRingCat} [Algebra R.carrier Ω]
    {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* End W} [IsProper W.hom]
    [IsProper Y.hom] (h : IsGaloisCovering c a) (ℓ : ℕ) [ThePrime ℓ] (n : ℕ) :
    Function.Injective ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) ∧
    ∀ y : (ellAdicCohom (ℓ := ℓ) R Ω n).obj (Opposite.op W),
      (∀ g : Δ.toGrp, (ellAdicCohom (ℓ := ℓ) R Ω n).map (a g).asHom.op y = y) →
        y ∈ range ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) := by sorry

end Transfer
