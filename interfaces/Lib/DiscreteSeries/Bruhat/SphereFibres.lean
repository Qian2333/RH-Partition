import Lib.DiscreteSeries.Bruhat.ComplexPlace
import Lib.DiscreteSeries.Bruhat.QuadricBlocks
import Mathlib.Probability.Kernel.WithDensity

namespace New.Floors

open MeasureTheory Measure ProbabilityTheory Matrix Real Fintype Set RealPlace

lemma lintegral_eq_lintegral_two_mul {G : ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ r : ℝ, G r = ∫⁻ t : ℝ, 2 * G (2 * t) := by sorry

lemma re_star_dotProduct_self_le {κ : Type} [Fintype κ] {y : κ → ℂ} {R : ℝ}
    (h_le : ∀ i : κ, ‖y i‖ ≤ R) : (star y ⬝ᵥ y).re ≤ card κ * R ^ 2 := by sorry

theorem exists_isDisintegration_le_sphereDensity {κ : Type} [Fintype κ] [DecidableEq κ]
    (hκ : 1 < card κ) :
    ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complexPlace.IsDisintegration volume (1 : Matrix κ κ ℂ) l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (sphereDensity (card κ) (card κ * R ^ 2)) := by sorry

end New.Floors
