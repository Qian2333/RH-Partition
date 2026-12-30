import New.Spanning.Bessel.Orthonormality
import New.Spanning.Frames.RealPlaceGauge
import New.Spanning.Frames.Shells

noncomputable section

namespace New.Floors

section ComplexShells

open MeasureTheory Size Fintype Real PlaceData Shape ENNReal Finset Gauge RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

structure IsCutBessel (F : C(𝔰.G₁, EuclideanSpace ℂ I))
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ) (ρ : ℝ) (s : ℕ) (b : ℝ)
    (F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)) (f : ℕ) : Prop extends
    IsCutPair b f rep (FullOrCut.select F₀ F), RealPlaceSizes 𝔰 ρ s b where

  irreducible (M : Matrix I I ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
      M ∈ Set.range (Matrix.scalar I)

def positionBall (𝔰 : Shape) (T : ℝ) : Set 𝔰.G₁ :=
  {x | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ T ^ (99 * 𝔰.n)}

lemma measurableSet_positionBall (T : ℝ) : MeasurableSet (positionBall 𝔰 T) := by sorry

def dyadicShell (𝔰 : Shape) (i : ℕ) : Set 𝔰.G₁ :=
  {x | IsLeast {l : ℕ | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ 2 ^ l} i}

lemma exists_mem_dyadicShell (x : 𝔰.G₁) : ∃ i : ℕ, x ∈ dyadicShell 𝔰 i := by sorry

lemma notMem_positionBall_of_mem_dyadicShell {i : ℕ} {x : 𝔰.G₁} (hx : x ∈ dyadicShell 𝔰 i)
    {T : ℝ} (one_le_T : 1 ≤ T) (h_half : 2 * T ^ (99 * 𝔰.n) ≤ 2 ^ i) :
    x ∉ positionBall 𝔰 T := by sorry

namespace IsCutBessel

def formConst (hF : IsCutBessel F rep ρ s b F₀ f) : ℝ :=
  volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

section

lemma isCut_complexData (hF : IsCutBessel F rep ρ s b F₀ f) : hF.complexData.IsCut F := by sorry

lemma mem_ofSize_gauge (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) {i : ℕ} {z : ℂ} :
    z ∈ (hF.gauge hL).ofSize i ↔ ‖z‖ ≤ L ^ i := by sorry

lemma isHead_gauge_iff (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) :
    (hF.gauge hL).IsHead j p ↔ ∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L := by sorry

theorem norm_leadingMinor_le_of_besselOrbitalIntegral_ne_zero (hF : IsCutBessel F rep ρ s b F₀ f)
    {γ : 𝔰.G₁} (hγ : besselOrbitalIntegral volume F γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    ‖leadingMinor (realFrameGram γ) j‖ ≤ ρ ^ (9 * 𝔰.n) := by sorry

lemma mul_pow_four_le_s (hF : IsCutBessel F rep ρ s b F₀ f) : 10 ^ 10 * 𝔰.n ^ 4 ≤ s := by sorry

lemma volumeExponent_eq (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.volumeExponent = s := by sorry

end

lemma max_pow_le_mul_max_one_pow {K : ℕ} {L B x : ℝ} (hB : L ^ K ≤ B) (hL : 1 ≤ L) :
    max L x ^ K ≤ B * max 1 x ^ K := by sorry

lemma headWeight_succ_of_le {R : ℝ} (K : ℕ) (h_le : ‖(∏ a ∈ range (j + 1), p a).val‖ ≤ R) :
    headWeight R K (j + 1) p =
      headWeight R K j p * max 1 ‖(∏ a ∈ range (j + 1), p a).val‖⁻¹ ^ K := by sorry

lemma exists_gauge_isHead (hF : IsCutBessel F rep ρ s b F₀ f) (j : ℕ) (p q : ℕ → ℂˣ) (K : ℕ) :
    ∃ L : ℝ, ∃ hL : ρ ≤ L,
      (hF.gauge hL).IsHead j p ∧
      (hF.gauge hL).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ K ≤ ρ ^ K * (headWeight R K j p * headWeight R K j q) := by sorry

lemma pairingNormSq_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.pairingNormSq F ≤ hF.haarRatio ^ 2 * card I := by sorry

lemma formMajorant_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) (x : 𝔰.G₁) :
    hF.complexData.formMajorant j p q F x = 0 := by sorry

lemma floorForm_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1) :
    hF.complexData.floorForm j p q F ω = 0 := by sorry

lemma exists_sq_le_realDepth (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) {x y : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T)
    (hy : inner ℂ (F y) (F (y * x)) ≠ 0)
    (near_p : hF.complexData.IsNear j ((FloorGroups.weylElem j p)⁻¹ * y))
    (near_q : hF.complexData.IsNear j ((FloorGroups.weylElem j q)⁻¹ * (y * x))) :
    ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) := by sorry

lemma hasDeepVector_of_notMem (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T τ : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) (hτ : T⁻¹ ≤ τ / 2) {x : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T) :
    hF.complexData.HasDeepVector j p q F x (.ofReal τ ^ 2)⁻¹ := by sorry

lemma floorMassLe (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    hF.complexData.FloorMassLe j (.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n))) 1 := by sorry

lemma one_le_massBound (hF : IsCutBessel F rep ρ s b F₀ f) :
    1 ≤ ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)) := by sorry

lemma two_mul_div_pow_le_of_pow_le {n : ℕ} (hn : n ≠ 0) {L τ H : ℝ} (two_le_L : 2 ≤ L)
    (τ_pos : 0 < τ) (τ_le : τ ≤ 1) (h_le : L ^ (2400 * n ^ 2) ≤ τ ^ (400 * n ^ 2) * H) :
    2 * (L ^ (11 * n + 1) / τ) ^ (99 * n) ≤ H := by sorry

lemma isShell_dyadicShell [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (i : ℕ) :
    (hF.gauge hL).IsShell j p q F (dyadicShell 𝔰 i) (2 ^ i) := by sorry

lemma formConst_mul_lintegral_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) {φ : 𝔰.G₁ → ℝ≥0∞}
    (hφ_le : φ ≤ hF.complexData.formMajorant j p q F)
    (hφ_gain : 1 < t → ∀ x : 𝔰.G₁, φ x ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x) :
    card I * (‖(hF.formConst : ℂ)‖ₑ *
        (hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure)) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by sorry

lemma formConst_mul_setLIntegral_compl_positionBall_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ)
    {hL : ρ ≤ L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) :
    ‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x in (positionBall 𝔰 (t * L ^ (11 * 𝔰.n)))ᶜ,
          hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by sorry

lemma lintegral_formMajorant_ne_top [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : (𝔰.middleGram (1 : ℂ)).G,
      hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure ≠ ∞ := by sorry

lemma shell_bound_le_dampedPower (hF : IsCutBessel F rep ρ s b F₀ f) {r H : ℝ} (r_pos : 0 < r)
    (one_le_L : 1 ≤ L) (H_nonneg : 0 ≤ H) (L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H) :
    𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        max 1 (ρ ^ 24 * r) ^ (10 ^ 8 * 𝔰.n ^ 4) / max 1 (ρ ^ 24 * r) ^ s ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) r⁻¹ * H := by sorry

lemma pi_sq_div_sq_pow_le {m k : ℕ} (e : ℕ) {r : ℝ} (one_le_ρ : 1 ≤ ρ) (r_pos : 0 < r)
    (one_le_mul : 1 ≤ ρ ^ 24 * r) (s_le : s ≤ m) (m_le : m ≤ k) :
    (π ^ 2 / r ^ 2) ^ m ≤ ((π * ρ ^ 24) ^ k * ρ ^ e / (ρ ^ 24 * r) ^ s) ^ 2 := by sorry

lemma norm_floorForm_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) (y : ℂˣ)
    {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1)
    (h_local : ∀ Γ : Gauge hF.complexData, Γ.IsHead j p → ∀ {x : 𝔰.G₁},
      hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
        (complexPlace.kernelBound / complexPlace.modulus y) ^ card hF.complexData.FreeIndex *
          Γ.weightedSquareProduct j p q F x) :
    card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j q) := by sorry

end IsCutBessel

end ComplexShells

end New.Floors

end
