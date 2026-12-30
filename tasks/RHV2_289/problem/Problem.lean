import Lib.DiscreteSeries.Bessel.SchurBound
import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import New.Spanning.Bessel.Basic

open Matrix MeasureTheory Complex Subgroup ComplexConjugate

lemma New.IsBesselFunction.integral_mul_conj_embedH_mul {𝔰 : Shape} {I : Type} [Fintype I]
    [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : IsBesselFunction rep W)
    (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (i j : I) :
    ∫ y : 𝔰.G₁, W (RealPlace.embedH s * y) i * conj (W (RealPlace.embedH s * y) j)
        ∂besselQuotMeasure =
      ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure := by sorry

lemma New.IsBesselFunction.integral_mul_conj_eq {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : IsBesselFunction rep W)
    (h_int : Integrable W besselQuotMeasure)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I))
    (i j : I) :
    ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure =
      if i = j then (((∫ y : 𝔰.G₁, ‖W y‖ ^ 2 ∂besselQuotMeasure) / Fintype.card I : ℝ) : ℂ)
      else 0 := by sorry

lemma New.BesselSystem.orthonormal {𝔰 : Shape} {b : ℝ} {f : ℕ} (B : BesselSystem 𝔰 b f)
    (i j : B.Index) :
    ∫ y : 𝔰.G₁, B.besselFn .full y i * conj (B.besselFn .full y j) ∂besselQuotMeasure =
      if i = j then 1 else 0 := by sorry

lemma New.IsCutPair.integrable_cut {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {b : ℝ}
    {f : ℕ} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W) :
    Integrable (W .cut) besselQuotMeasure := by sorry

theorem New.IsCutPair.exists_integral_cut_mul_conj_eq {𝔰 : Shape} {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] {b : ℝ} {f : ℕ}
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I)) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ i j : I,
      ∫ y : 𝔰.G₁, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure =
        if i = j then (c : ℂ) else 0 := by sorry

theorem New.IsCutPair.lintegral_sq_inner_cut_le {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {b : ℝ} {f : ℕ} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I))
    (v : EuclideanSpace ℂ I) :
    ∫⁻ y : 𝔰.G₁, ‖inner ℂ v (W .cut y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 := by sorry

