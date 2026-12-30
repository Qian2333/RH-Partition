import Lib.CM.Sigma.Basic
import Lib.ClassField.Places.Ideles

open NumberField in

lemma New.exists_ideal_pow_eq_span_singleton {F : Type*} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) : ∃ n ≠ (0 : ℕ), ∃ y : 𝓞 F, I ^ n = Ideal.span {y} := by sorry

open NumberField mixedEmbedding fundamentalCone Ideal Algebra in

lemma New.ThetaTori.exists_pow_eq_span_inv_lt {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {r : ℝ} (hI : 1 < absNorm I) (hr : 0 < r) :
    ∃ a : 𝓞 K, (∃ k : ℕ, I ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : K →+* ℂ, ‖σ a‖⁻¹ < r := by sorry

namespace New

lemma conj_quadGen {d : ℕ} : starRingEnd ℂ (quadGen d) = 1 - quadGen d := by sorry

variable {d : ℕ} [PrimeSevenModEight d]

lemma CMLattice.quadGen_mem_quadInt : quadGen d ∈ quadInt d := by sorry

lemma conj_mem_quadInt {x : ℂ} (hx : x ∈ quadInt d) : starRingEnd ℂ x ∈ quadInt d := by sorry

end New

namespace New

open NumberField IsDedekindDomain Module WithZero Algebra Units Subgroup

variable {K : Type*} [Field K] [NumberField K] {S : Set (FinPlace K)}

lemma exists_valuation_eq_exp_mul (hS : S.Finite) :
    ∃ n ≠ (0 : ℕ), ∀ e : S → ℤ, ∃ x : S.unit K, ∀ v : S,
      (v : FinPlace K).valuation K ((x : Kˣ) : K) = exp (n * e v) := by sorry

lemma SUnit.dirichlet_unit_theorem (hS : S.Finite) :
    Module.Finite ℤ (Additive (S.unit K)) ∧
    finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K) := by sorry

end New

open NumberField in

lemma New.eq_zero_of_forall_norm_lt_one {E : Type*} [Field E] [NumberField E] [PlaceEmbedding E]
    {x : E} (hx_int : IsIntegral ℤ x) (h_small : ∀ v : InfinitePlace E, ‖Φ v x‖ < 1) : x = 0 := by sorry

section ClassNumberBound

open NumberField Ideal Module Set Real Nat

lemma New.minkowski_bound_le_two_pow_mul_discr (F : Type*) [Field F] [NumberField F] :
    (4 / π) ^ InfinitePlace.nrComplexPlaces F *
        ((finrank ℚ F) ! / (finrank ℚ F : ℝ) ^ finrank ℚ F * √|(discr F : ℝ)|) ≤
      2 ^ finrank ℚ F * |(discr F : ℝ)| := by sorry

lemma New.classNumber_le (F : Type*) [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1) := by sorry

end ClassNumberBound
