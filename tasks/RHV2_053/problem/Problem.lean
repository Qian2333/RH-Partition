import Lib.General.Geometry.ProjectiveSpace

section ReducedClosure

open CategoryTheory AlgebraicGeometry Scheme IdealSheafData IsLocalRing

lemma New.exists_lift_of_dense_preimage {X Y Z : Scheme} [IsReduced X] (i : Y ⟶ Z)
    [IsClosedImmersion i] (f : X ⟶ Z) (h_dense : Dense (f ⁻¹' Set.range i)) :
    ∃ g : X ⟶ Y, g ≫ i = f := by sorry

abbrev New.IsDenseFamily {Z : Type} {X : Scheme} (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) : Prop :=
  DenseRange fun z : Z ↦ ξ z (closedPoint ℂ)

def New.IsSeparatingFamily {Z : Type} {X : Scheme} (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) :
    Prop := AlgebraicGeometry.IsReduced X ∧ IsDenseFamily ξ

lemma New.exists_reduced_closure {Z : Type} {X : Scheme}
    (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) :
    ∃ (Y : Scheme) (i : Y ⟶ X) (e : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)),
      IsClosedImmersion i ∧ (∀ z : Z, e z ≫ i = ξ z) ∧ IsSeparatingFamily e := by sorry

end ReducedClosure

namespace New

open CategoryTheory AlgebraicGeometry Limits Set Over LineBundle PointFn

lemma IsDenseFamily.surjective {Z : Type} {X Y : Scheme}
    {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)} (hξ : IsDenseFamily ξ) (f : Y ⟶ X) [UniversallyClosed f]
    (y : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)) (h_lift : ∀ z : Z, y z ≫ f = ξ z) :
    Surjective f := by sorry

namespace IsSeparatingFamily

lemma pointFn_ext {Z : Type} {X : Scheme} {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hξ : IsSeparatingFamily ξ) {U : X.Opens} {f g : PointFn X} (hf : IsRegularOn f U)
    (hg : IsRegularOn g U)
    (h_agree : ∀ z : Z, LandsIn (ξ z) U → f (CommRingCat.of ℂ) (ξ z) = g (CommRingCat.of ℂ) (ξ z))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) :
    f A t = g A t := by sorry

lemma hom_ext {Z : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)} {X G : Over S}
    {e : ∀ z : Z, Over.mk (η z) ⟶ X} (he : IsSeparatingFamily fun z : Z ↦ (e z).left)
    [IsSeparated G.hom] {f g : X ⟶ G} (h_agree : ∀ z : Z, e z ≫ f = e z ≫ g) :
    f = g := by sorry

lemma exists_map_of_coords {Z ι : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)}
    [Finite ι] {v : Z → ι → ℂ} {X G : Over S} {e : ∀ z : Z, Over.mk (η z) ⟶ X}
    (he : IsSeparatingFamily fun z : Z ↦ (e z).left) {p : ∀ z : Z, Over.mk (η z) ⟶ G}
    {W : LineBundle X.left ι} {M : LineBundle G.left ι}
    (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom)
    (he_coords : ∀ z : Z, W.IsHomogeneousCoords (e z).left (v z))
    (hp_coords : ∀ z : Z, M.IsHomogeneousCoords (p z).left (v z)) :
    ∃ d : X ⟶ G, (∀ z : Z, e z ≫ d = p z) ∧ M.pull d.left = W := by sorry

end IsSeparatingFamily

end New

section ArcExistence

open CategoryTheory AlgebraicGeometry Spec Scheme Set Ideal IsLocalRing MvPolynomial
  IsLocalization.AtPrime CommRingCat ValuativeRel Valuation IsIntegrallyClosed LocalSubring

lemma New.isPrime_map_C_mvPolynomial {A σ : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] :
    (p.map (C : A →+* MvPolynomial σ A)).IsPrime := by sorry

lemma New.height_map_C_le_one {A σ : Type*} [CommRing A] [IsNoetherianRing A] [Finite σ] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    (p.map (C : A →+* MvPolynomial σ A)).height ≤ 1 := by sorry

lemma New.eq_map_C_of_ne_bot_of_le_map_C {A σ : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {x : A} {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes)
    {J : Ideal (MvPolynomial σ A)} [J.IsPrime] (hJ_ne : J ≠ ⊥) (hJ_le : J ≤ p.map C) :
    J = p.map C := by sorry

lemma New.exists_valuation_le_pow_of_maximalIdeal_le {K : Type*} [Field K] (V : ValuationSubring K)
    (hV : ∀ J : Ideal V, J.IsPrime → J ≠ ⊥ → maximalIdeal V ≤ J) (z : K)
    {y : K} (hy : 1 < V.valuation y) :
    ∃ n : ℕ, V.valuation z ≤ V.valuation y ^ n := by sorry

lemma New.exists_nnreal_valuation {K : Type*} [Field K] (V : ValuationSubring K)
    (hV : ∀ J : Ideal V, J.IsPrime → ∀ c ∈ nonZeroDivisors V, c ∈ J → maximalIdeal V ≤ J) :
    ∃ v : Valuation K NNReal, v.valuationSubring = V := by sorry

lemma New.exists_subalgebra_minimalPrimes_span_singleton (O W : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CommRing W] [IsDomain W] [ValuationRing W] [Algebra O W]
    [IsLocalHom (algebraMap O W)] :
    ∃ (A : Subalgebra O W) (x : A) (p : Ideal A), IsNoetherianRing A ∧
      p ∈ (span {x} : Ideal A).minimalPrimes ∧ maximalIdeal O ≤ p.comap (algebraMap O A) := by sorry

lemma New.exists_valuationSubring_comap_maximalIdeal_eq {R K : Type*} [CommRing R] [Field K]
    {B : Subring K} (e : R ≃+* B) (P : Ideal R) [P.IsPrime] :
    ∃ (U : ValuationSubring K) (f : R →+* U),
      (∀ a : R, (f a : K) = e a) ∧ (maximalIdeal U).comap f = P := by sorry

lemma New.exists_nnreal_valuation_le_comap_maximalIdeal {A : Type*} (K : Type*) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K] [FaithfulSMul A K] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    ∃ (v : Valuation K NNReal) (ψ : A →+* v.valuationSubring),
      (∀ a : A, (ψ a : K) = algebraMap A K a) ∧ p ≤ (maximalIdeal v.valuationSubring).comap ψ := by sorry

lemma New.exists_valuative_arc_of_isDenseFamily {S : Scheme} {ι : Type} [IsLocallyNoetherian S]
    [Finite ι] (η : ι → (Spec (of ℂ) ⟶ S)) (hη : IsDenseFamily η) (s : S) :
    ∃ (i : ι) (v : Valuation ℂ NNReal) (a : Spec (of v.valuationSubring) ⟶ S),
      specMap v.valuationSubring.subtype ≫ a = η i ∧
      a (closedPoint (of v.valuationSubring)) = s := by sorry

end ArcExistence
