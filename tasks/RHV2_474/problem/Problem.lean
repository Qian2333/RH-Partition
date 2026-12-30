import Lib.Cohomology.Etale.Basic
import New.Spanning.Frames.RealShells

noncomputable section

namespace New.Floors

section BandLimits

open Matrix MeasureTheory Measure Fintype RealPlace Real ENNReal InnerProductSpace Finset
  FloorGroups IsCutBessel Function Norms.L2Operator PlaceData Gauge

variable {𝔰 : Shape} {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {ρ b : ℝ} {f : ℕ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}

variable (F) in

noncomputable def normalizedCellIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  normalizedOrbitalIntegral (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

lemma IsCutBessel.continuous_normalizedCellIntegral (hF : IsCutBessel F rep ρ s b W f) :
    Continuous (normalizedCellIntegral F) := by sorry

lemma IsCutBessel.inner_embedH_mul (hF : IsCutBessel F rep ρ s b W f)
    (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x y : 𝔰.G₁) :
    ⟪F (embedH k * x), F (embedH k * y)⟫_ℂ = ⟪F x, F y⟫_ℂ := by sorry

seal Finset.sum in

lemma IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    {p q : ℕ → ℂˣ} (hp : realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (hq : q 𝔰.ϱ = p 𝔰.ϱ) :
    ⟪normalizedCellIntegral F p, normalizedCellIntegral F q⟫_ℂ =
      ⟪normalizedOrbitalIntegral σ F p, normalizedOrbitalIntegral σ F q⟫_ℂ := by sorry

lemma IsCutBessel.partialCorrelationProduct_top_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (x y : (𝔰.middleGram (1 : ℂ)).G) :
    hF.complexData.partialCorrelationProduct (𝔰.ϱ + 1) F x ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
        (weylElem 𝔰.ϱ p * σ) y =
      ⟪F y, F (y * x)⟫_ℂ *
        ⟪F (σ⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * (y * x)), F (σ⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by sorry

lemma IsCutBessel.descent_last_entry_of_norm_le_one [Nonempty I] (hF : IsCutBessel F rep ρ s b W f)
    (p q : ℕ → ℂˣ) {φ : ℂ → ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : ℂ, ‖φ c‖ ≤ 1) :
    let Φ (c : ℂ) : ℂ := φ c *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ φ (realFrameGram x 𝔰.top 𝔰.top) := by sorry

lemma IsCutBessel.integrable_and_integral_wave_mul_inner_normalizedCellIntegral [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ wave (ξ * realFrameGram x 𝔰.top 𝔰.top) := by sorry

noncomputable def quotientPairing (A B : 𝔰.G₁ → EuclideanSpace ℂ I) (x : 𝔰.G₁) : ℂ :=
  ∫ y, ⟪A y, B (y * x)⟫_ℂ ∂besselQuotMeasure

lemma sq_lintegral_enorm_inner_le {A B : 𝔰.G₁ → EuclideanSpace ℂ I} (hA : StronglyMeasurable A)
    (hB : IsBesselFunction rep B) (x : 𝔰.G₁) :
    (∫⁻ y, ‖⟪A y, B (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure) ^ 2 ≤
      (∫⁻ y, ‖A y‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ y, ‖B y‖ₑ ^ 2 ∂besselQuotMeasure := by sorry

lemma isBesselFunction_sub {A B : 𝔰.G₁ → EuclideanSpace ℂ I} (hA : IsBesselFunction rep A)
    (hB : IsBesselFunction rep B) : IsBesselFunction rep fun y : 𝔰.G₁ ↦ A y - B y := by sorry

lemma IsCutBessel.enorm_quotientPairing_sub_le (hF : IsCutBessel F rep ρ s b W f) (x : 𝔰.G₁) :
    ‖quotientPairing F F x - quotientPairing W W x‖ₑ ≤
      2 * (.ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) * card I) := by sorry

lemma IsCutBessel.formIntegrandL1Norm_zero_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    (x : 𝔰.G₁) :
    hF.complexData.formIntegrandL1Norm 0 p q F x 1 = hF.haarRatio ^ 2 * ‖quotientPairing F F x‖ₑ ^
      2 := by sorry

lemma lintegral_add_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h : X → ℝ≥0∞}
    {α β : ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hα : ∫⁻ x : X, g x ^ 2 ∂μ ≤ α ^ 2) (hβ : ∫⁻ x : X, h x ^ 2 ∂μ ≤ β ^ 2) :
    ∫⁻ x : X, (g x + h x) ^ 2 ∂μ ≤ (α + β) ^ 2 := by sorry

lemma IsCutBessel.rho_le_pow (hF : IsCutBessel F rep ρ s b W f) : ρ ≤ b ^ (7 * 𝔰.n) := by sorry

lemma IsCutBessel.r_eq_add (hF : IsCutBessel F rep ρ s b W f) : 𝔰.r = s + 5 * 𝔰.n + 5 := by sorry

lemma IsCutBessel.norm_le_of_mem_positionBall (hF : IsCutBessel F rep ρ s b W f) {x : 𝔰.G₁}
    (hx : x ∈ positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))) :
    ‖(x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ b ^ (700 * 𝔰.n * 𝔰.r) := by sorry

lemma sq_error_mul_ballBound_le {n r : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h_degree : 4000 * n ≤ f) :
    (2 * b⁻¹ ^ (r ^ 3 * f)) ^ 2 * ((b ^ (700 * n * r)) ^ (9 * r ^ 2) * b ^ (99 * r ^ 2)) ≤
      (b⁻¹ ^ 12) ^ 2 := by sorry

lemma IsCutBessel.setLIntegral_quotientPairing_sq_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∫⁻ x : 𝔰.G₁ in positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)),
        ‖quotientPairing F F x‖ₑ ^ 2 ≤
      .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2 := by sorry

lemma IsCutBessel.scaledVolumeRatio_mul_pow_div_pow_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg) (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2)) :
    𝔰.scaledVolumeRatio * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      (b ^ (6 * 𝔰.r)) ^ (10 ^ 8 * 𝔰.n ^ 4) / (b ^ (6 * 𝔰.r)) ^ s ≤ b⁻¹ ^ 12 / deg := by sorry

variable [Nonempty I]

lemma one_add_inv_pow_twelve_sq_add_le (hb : 2 ≤ b) :
    (1 + b⁻¹ ^ 12) ^ 2 + b⁻¹ ^ 12 ≤ 1 + b⁻¹ ^ 10 := by sorry

lemma IsCutBessel.enorm_formConst_mul_le_one (hF : IsCutBessel F rep ρ s b W f) :
    ‖(hF.formConst : ℂ)‖ₑ * hF.haarRatio * (hF.haarRatio * card I) ^ 2 ≤ 1 := by sorry

lemma IsCutBessel.norm_floorForm_zero_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) (p q : ℕ → ℂˣ) :
    ‖hF.formConst * hF.complexData.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by sorry

theorem IsCutBessel.norm_floorForm_wave_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ) :
    card I * ‖hF.formConst * hF.complexData.floorForm i p q F
        fun x : 𝔰.G₁ ↦ wave (ν * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_le hi⟩)‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i q) := by sorry

theorem IsCutBessel.norm_floorForm_heads_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i + 1 ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ)
    (hν : (ν : ℂ) = ((p i)⁻¹ : ℂˣ) - ((q i)⁻¹ : ℂˣ)) :
    card I * ‖hF.formConst * hF.complexData.floorForm (i + 1) p q F 1‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) q) := by sorry

lemma IsCutBessel.integrable_and_integral_wave_mul_floorForm_succ (hF : IsCutBessel F rep ρ s b W f)
    {i : ℕ} (hi : i < 𝔰.ϱ) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) * (hF.formConst *
      hF.complexData.floorForm (i + 1) (update p i (unitOrOne c)) (update q i (unitOrOne c)) F 1)
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst * hF.complexData.floorForm i p q F
      fun x : 𝔰.G₁ ↦ wave (ξ * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_lt hi⟩) := by sorry

lemma exists_hasLocalBounds_of_isCutBessel (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ, HasLocalBounds b F deg J := by sorry

end BandLimits

end New.Floors

end
