import Lib.General.Measure.IntegralOperators

section Packing

open Module MeasureTheory Measure Metric

namespace New

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ}

lemma encard_le_of_separated (hm : 0 < m) (hR : 0 ≤ R) {S : Set I}
    (hf : S.Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) (hf_le : ∀ i ∈ S, ‖f i‖ ≤ R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) := by sorry

lemma tsum_le_of_separated (hm : 0 < m) (hR : 0 ≤ R)
    (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) {u : I → ℝ} (hu_one : ∀ i : I, 1 ≤ u i)
    (hu : ∀ i : I, ‖f i‖ ≤ R * u i) (hA : finrank ℝ V < A) (hc : A ≤ c * (A - finrank ℝ V)) :
    Summable (fun i : I ↦ u i ^ (-A)) ∧
    ∑' i : I, u i ^ (-A) ≤ (1 + 2 * R / m) ^ finrank ℝ V * c := by sorry

lemma tsum_inv_pow_le_of_separated (hm : 0 < m) (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖)
    (hf_ge : ∀ i : I, m ≤ ‖f i‖) {n : ℕ} (hn : finrank ℝ V + 2 ≤ n) :
    Summable (fun i : I ↦ ‖f i‖⁻¹ ^ n) ∧ ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by sorry

end New

end Packing

section SobolevChain

open MeasureTheory Function Set ENNReal Fintype Measure

lemma New.sobolev_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E}
    {b : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ t ∈ Icc 0 ε, ∃ c : E, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by sorry

lemma New.lintegral_sobolev_trace {Ω I L : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] {g : ℝ → Ω → EuclideanSpace ℂ I}
    {h : L → ℝ → Ω → EuclideanSpace ℂ I} (hg : Measurable ↿g) (hh : ∀ l : L, Measurable ↿(h l))
    {ε Λ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ t ∈ Icc 0 ε, ∃ c : EuclideanSpace ℂ I,
      HasDerivAt (fun s : ℝ ↦ g s ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖h l t ω‖) :
    ∫⁻ ω : Ω, ‖g 0 ω‖ₑ ^ 2 ∂σ ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε) *
      (∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ +
        ENNReal.ofReal (card L * Λ ^ 2) * ∑ l : L, ∫⁻ ω : Ω, ‖h l t ω‖ₑ ^ 2 ∂σ) := by sorry

lemma New.sobolev_trace_cube {Ω I L D : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → EuclideanSpace ℂ I) (h_meas : ∀ i : List L, Measurable ↿(f i))
    {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L) (d : D) (x : D → ℝ) (t : ℝ),
      update x d t ∈ Icc 0 (fun _ : D ↦ ε) →
      ∃ f' : EuclideanSpace ℂ I,
        HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    (h_cube : ∀ i : List L, i.length ≤ card D →
      ∫⁻ x : D → ℝ in Icc 0 fun _ : D ↦ ε, ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] 0 ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by sorry

end SobolevChain
