import New.Spanning.Bessel.LargeFunction

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype CStarRing Set DiscreteSeries
  InnerProductSpace

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε]

section Kernels

variable {l : HCParam ε} {A L : ℕ}

lemma isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame (h_gap : l.HasLargeGap A) :
    IsBoundedMeasurable fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g := by sorry

lemma norm_frame_conj_single (i j : 𝔰.BesselIndex) :
    ‖p.matrix⁻¹.val * Matrix.single i j (1 : ℂ) * p.matrix.val‖ = 1 := by sorry

lemma exists_mem_filtration_smear_word (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {β : Bumps ε}
    (hβ : (smear l.dsCoeffSmooth.val) β = (l.dsGenerator : USign ε → ℂ))
    (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
    ∃ x ∈ l.dsAction.filtration ε l.dsGenerator w.length,
      ‖x‖ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ w.length ∧
      (smear l.dsCoeffSmooth.val) ((bumpDeriv.adTwist p.matrix⁻¹).word w β) =
        (x : USign ε → ℂ) := by sorry

lemma convolve_formalDegree_mul_dsCoeffInFrame_self (h_gap : l.HasLargeGap A) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g) =
      fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g := by sorry

lemma convolve_formalDegree_mul_dsCoeffInFrame_comp_frameEquiv (l : HCParam ε) (β : Bumps ε) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (β : USign ε → ℂ) (frameEquiv g)) =
      fun g : 𝔰.G₁ ↦
        (l.formalDegree : ℂ) * (smear l.dsCoeffSmooth.val) β (frameEquiv g) := by sorry

omit [UnitarySignFrame 𝔰 ε] in

lemma HCParam.HasLargeGap.norm_sq_eq_formalDegree_mul_integral (h_gap : l.HasLargeGap A)
    (x : l.DsModule) :
    ‖x‖ ^ 2 = l.formalDegree * ∫ g : USign ε, ‖(x : USign ε → ℂ) g‖ ^ 2 := by sorry

omit [DecidableEq I] in

theorem exists_derivative_kernels (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) :
    ∃ X : List (𝔰.BesselIndex × 𝔰.BesselIndex) → 𝔰.G₁ → ℂ,
      (X [] = fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), Integrable (X w)) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), convolve (X []) (X w) = X w) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
        (∫ g : 𝔰.G₁, ‖X w g‖ ^ 2) / l.formalDegree ≤
          ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ (2 * w.length)) ∧
      ∀ F : 𝔰.G₁ → EuclideanSpace ℂ I, IsBoundedMeasurable F → convolve F (X []) = F →
        ∀ (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) (γ : ℝ → 𝔰.G₁)
          (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * Z) t →
          HasDerivAt (convolve F (X w) ∘ γ)
            (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
              Z a b • convolve F (X ((a, b) :: w)) (γ t)) t := by sorry

end Kernels

theorem IsBesselFunction.lintegral_enorm_sq_integral_inner_translate
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A) {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F) :
    ∫⁻ g : 𝔰.G₁, ‖∫ y : 𝔰.G₁, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure‖ₑ ^ 2 =
      ENNReal.ofReal l.formalDegree⁻¹ *
        (∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) ^ 2 := by sorry

lemma IsBesselFunction.convolve_of_integrable
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) {k : 𝔰.G₁ → ℂ} (k_int : Integrable k) :
    IsBesselFunction rep (convolve F k) := by sorry

theorem IsBesselFunction.hasSchurBound_of_convolve_eq
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A L : ℕ}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L)
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure) (B : ℝ)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (hB : (𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ B) :
    RealPlace.HasSchurBound F rep B
      (ENNReal.ofReal l.formalDegree⁻¹ * ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) := by sorry

end New
