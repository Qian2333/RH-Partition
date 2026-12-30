import Lib.Adelic.Adeles.AdditiveCharacter

namespace New

open NumberField Polynomial Fintype Ideal Module Algebra Real InfinitePlace

variable (K : Type*) {L A : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

lemma differentIdeal_eq_span_of_dvd [Algebra K L] [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L}
    (hx : K[(x : L)] = ⊤) (f : A[X]) (hf : aeval x f = 0) (hy : aeval x f.derivative = y)
    (h_dvd : span {y} ∣ differentIdeal A (𝓞 L)) :
    differentIdeal A (𝓞 L) = span {y} ∧ A[x] = ⊤ := by sorry

lemma ne_zero_of_differentIdeal_eq_span {x : 𝓞 L} (hx : differentIdeal ℤ (𝓞 L) = span {x}) :
    x ≠ 0 := by sorry

lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p : ℕ} [Fact p.Prime]
    (hp : (p : 𝓞 L) ∈ P ^ 2) : P ∣ differentIdeal ℤ (𝓞 L) := by sorry

noncomputable abbrev Core.numInfPlaces : ℕ := card (InfinitePlace K)

lemma finrank_eq_two_mul_card_infinitePlace [IsTotallyComplex K] :
    finrank ℚ K = 2 * Core.numInfPlaces K := by sorry

lemma rootDiscr_pos [IsTotallyComplex K] : 0 < rootDiscr K := by sorry

lemma abs_discr_eq_rootDiscr_pow [IsTotallyComplex K] :
    (|NumberField.discr K| : ℝ) = (rootDiscr K ^ Core.numInfPlaces K) ^ 2 := by sorry

end New

section RealSubfield

open NumberField MeasureTheory Algebra InfinitePlace IsCMField IsTotallyReal Submodule Finset

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

lemma mem_maximalRealSubfield_iff_star_eq {x : E} : x ∈ maximalRealSubfield E ↔ star x = x := by sorry

open scoped Classical in

lemma pair_complexConj_eq_univ :
    ({1, complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) = univ := by sorry

lemma complexConj_apply_eq_star (x : E) : complexConj E x = star x := by sorry

lemma trace_maximalRealSubfield_eq_add_star (x : E) :
    (trace (maximalRealSubfield E) E x : E) = x + star x := by sorry

lemma norm_maximalRealSubfield_eq_mul_star (x : E) :
    (Algebra.norm (maximalRealSubfield E) x : E) = x * star x := by sorry

lemma isIntegral_sub_star_mul_of_mem_traceDual (y : 𝓞 E) {x : E}
    (hx : x ∈ traceDual (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
      (1 : Submodule (𝓞 E) E)) :
    IsIntegral ℤ ((y - star y : 𝓞 E) * x) := by sorry

lemma differentIdeal_eq_top_of_add_star_eq_one {i β : 𝓞 E} (hi_sq : i * i = -1)
    (hi_star : star i = -i) (hβ : β + star β = 1) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by sorry

@[simp]
lemma differentIdeal_eq_top [HasPrimitiveRoot5040 E] :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by sorry

lemma abs_discr_eq_discr_maximalRealSubfield_sq [HasPrimitiveRoot5040 E] :
    |NumberField.discr E| = NumberField.discr (maximalRealSubfield E) ^ 2 := by sorry

lemma volÔ_eq : (volÔ E : ℝ) = ((rootDiscr E / 2) ^ Core.numInfPlaces E)⁻¹ := by sorry

open scoped Classical in

lemma exists_mixedEquiv_maximalRealSubfield {E : Type*} [Field E] [CMType E] :
    ∃ e : mixedEmbedding.mixedSpace (maximalRealSubfield E) ≃ₗ[ℝ] InfinitePlace E → ℝ,
      MeasurePreserving e ∧
      ∀ a : maximalRealSubfield E,
        e (mixedEmbedding (maximalRealSubfield E) a) =
          fun v : InfinitePlace E ↦ (Φ v (a : E)).re := by sorry

end New

end RealSubfield

section Embeddings

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex

namespace New.Variety

@[simp, grind]
lemma conjugate_ne_self {E : Type*} [Field E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    conjugate σ ≠ σ := by sorry

@[to_additive]
lemma prod_embeddings_eq_prod_pairs {E : Type*} [Field E] [IsTotallyComplex E] [NumberField E]
    [PlaceEmbedding E] {M : Type*} [CommMonoid M] (F : (E →+* ℂ) → M) :
    ∏ σ : E →+* ℂ, F σ = ∏ v : InfinitePlace E, F (Φ v) * F (conjugate (Φ v)) := by sorry

lemma roots_map_conjugate {E : Type*} [Field E] [IsTotallyComplex E] (P : E[X]) (σ : E →+* ℂ) :
    (P.map (conjugate σ)).roots = (P.map σ).roots.map star := by sorry

end New.Variety

end Embeddings
