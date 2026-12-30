import Lib.Adelic.QuotientMeasure.Basic

section PeriodicFourier

open MeasureTheory ContinuousMap Set Submodule Complex QuotientAddGroup DFunLike

namespace New

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]

class IsDualFamily {I : outParam Type*} [AddCommGroup I] (B₀ : AddSubgroup B)
    (χ : outParam (I → B → ℂ)) : Prop where

  periodic (i : I) : IsContPeriodic B₀ (χ i)

  add_left (i j : I) (x : B) : χ (i + j) x = χ i x * χ j x

  add_right (i : I) (x y : B) : χ i (x + y) = χ i x * χ i y

  norm_eq_one (i : I) (x : B) : ‖χ i x‖ = 1

  mem_of_forall_eq_one (x : B) : (∀ i : I, χ i x = 1) → x ∈ B₀

  eq_zero_of_forall_eq_one (i : I) : (∀ x : B, χ i x = 1) → i = 0

def RespectsQuasiPeriods (ψ F : B → ℂ) : Prop :=
  ∀ (a : B) (c : ℂ), (∀ x : B, c * F (x + a) = F x) → ψ a = c

lemma stone_weierstrass_span {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (M : Submonoid C(K, ℂ)) (h_star : ∀ f ∈ M, star f ∈ M)
    (h_sep : ∀ x y : K, (∀ f ∈ M, f x = f y) → x = y) :
    Dense (span ℂ (M : Set C(K, ℂ)) : Set C(K, ℂ)) := by sorry

variable {I : Type*} [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ} {χ : I → B → ℂ}

namespace IsDualFamily

lemma apply_ne_zero [hχ : IsDualFamily B₀ χ] (i : I) (x : B) : χ i x ≠ 0 := by sorry

lemma zero_apply [hχ : IsDualFamily B₀ χ] (x : B) : χ 0 x = 1 := by sorry

lemma conj_apply [hχ : IsDualFamily B₀ χ] (i : I) (x : B) :
    starRingEnd ℂ (χ i x) = χ (-i) x := by sorry

lemma isContPeriodic_mul [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) :
    IsContPeriodic B₀ fun x : B ↦ χ i x * F x := by sorry

lemma eq_of_forall_apply_out_eq [hχ : IsDualFamily B₀ χ] {p q : B ⧸ B₀}
    (hpq : ∀ i : I, χ i p.out = χ i q.out) : p = q := by sorry

variable [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)]

lemma quotMean_eq_ite [hχ : IsDualFamily B₀ χ] [DecidableEq I] (i : I) :
    quotMean B₀ (χ i) = if i = 0 then 1 else 0 := by sorry

lemma tsum_coeff_eq_quotMean [hχ : IsDualFamily B₀ χ] {ι : Type*} {c : ι → ℂ} [Countable ι]
    (ξ : ι → I) {S : Set ι} (hS : ∀ i : ι, ξ i = 0 ↔ i ∈ S) (hc : Summable c) :
    ∑' i : S, c i = quotMean B₀ fun x : B ↦ ∑' i : ι, χ (ξ i) x * c i := by sorry

lemma mul_quotMean_translate [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) (a : B) :
    χ i a * quotMean B₀ (fun x : B ↦ χ i x * F (x + a)) = quotMean B₀ fun x : B ↦ χ i x * F x := by sorry

lemma fourier_inversion [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) {a : I → ℂ}
    (ha : Summable a) (h_coef : ∀ i : I, a i = quotMean B₀ fun y : B ↦ χ i y * F y) (x : B) :
    HasSum (fun i : I ↦ χ (-i) x * a i) (F x) := by sorry

lemma eq_zero_of_quotMean_mul_eq_zero [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F)
    (h_mean : ∀ i : I, RespectsQuasiPeriods (χ i) F → quotMean B₀ (fun y : B ↦ χ i y * F y) = 0)
    (x : B) : F x = 0 := by sorry

end IsDualFamily

end New

end PeriodicFourier

section NonstationaryPhase

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv

lemma New.one_add_norm_le_norm_I_add_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : V) :
    1 + ‖b‖ ≤ ‖(Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ)‖ := by sorry

lemma fderiv_mul_exp_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : ℂ)
    (v : E) :
    fderiv ℝ (fun y : E ↦ g y * Complex.exp (h y / a)) x v =
      fderiv ℝ g x v * Complex.exp (h x / a) +
        g x * (Complex.exp (h x / a) * (fderiv ℝ h x v / a)) := by sorry

lemma New.exists_pow_mul_norm_fourier_le {n T : Type} [Fintype n] [NormedAddCommGroup T]
    [NormedSpace ℝ T] [ProperSpace T] {K : Set (EuclideanSpace ℂ n)} (hK : IsCompact K) (M : ℕ)
    {c q : T × EuclideanSpace ℂ n → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ (s : T) (x : EuclideanSpace ℂ n), x ∉ K → c (s, x) = 0) :
    ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ n) (s : T) (a : ℂ) (D : ℝ), ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 →
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : EuclideanSpace ℂ n ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by sorry

end NonstationaryPhase
