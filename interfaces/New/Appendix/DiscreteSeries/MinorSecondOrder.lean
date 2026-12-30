import Lib.General.LinearAlgebra.MatricesNearIdentity

noncomputable section

open Matrix Norms.Frobenius Complex

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {Q A A₁ A₂ A₃ L L' M S S' Y Y' : Matrix n n ℂ}
  {δ ζ ρ ρ' : ℝ}

lemma exists_exp_eq_add_mul (hA : ‖A‖ ≤ 1 / 2) :
    ∃ R : Matrix n n ℂ, NormedSpace.exp A = 1 + A + (2 : ℂ)⁻¹ • (A * A) + A * R ∧
      ‖R‖ ≤ ‖A‖ ^ 2 := by sorry

lemma norm_trace_inv_one_add_smul_mul_sub_le (hM : ‖M‖ ≤ 2⁻¹) {s : ℝ} (hs_nonneg : 0 ≤ s)
    (hs_le : s ≤ 1) :
    ‖((1 + s • M)⁻¹ * M).trace - (M.trace - s * (M * M).trace)‖ ≤ 2 * ‖M‖ ^ 3 := by sorry

lemma norm_trace_logOneAdd_sub_le (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(logOneAdd M).trace - (M.trace - (M * M).trace / 2)‖ ≤ 2 * ‖M‖ ^ 3 := by sorry

structure IsExpansion (Q Y L S : Matrix n n ℂ) (ρ : ℝ) : Prop where

  norm_linear_le : ‖L‖ ≤ ρ

  norm_sub_linear_le : ‖Y - L‖ ≤ ρ ^ 2

  norm_trace_rest_le : ‖(Q * (Y - L - S)).trace‖ ≤ ρ ^ 3

lemma IsExpansion.nonneg (h : IsExpansion Q Y L S ρ) : 0 ≤ ρ := by sorry

lemma IsExpansion.norm_le (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) : ‖Y‖ ≤ 4 / 3 * ρ := by sorry

lemma isExpansion_exp (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    IsExpansion Q (NormedSpace.exp A - 1) A ((2 : ℂ)⁻¹ • (A * A)) ρ := by sorry

lemma IsExpansion.mul (hQ : IsStarProjection Q) (h : IsExpansion Q (Y - 1) L S ρ)
    (h' : IsExpansion Q (Y' - 1) L' S' ρ') (hρ : ρ ≤ 1 / 3) (hρ' : ρ' ≤ 1 / 3) :
    IsExpansion Q (Y * Y' - 1) (L + L') (S + S' + L * L') (ρ + ρ') := by sorry

lemma IsExpansion.exists_det_one_add_mul_eq_exp (hQ : IsStarProjection Q)
    (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) :
    ∃ r : ℂ, (1 + Q * Y).det =
        cexp ((Q * L).trace + ((Q * S).trace - (Q * L * (Q * L)).trace / 2) + r) ∧
      ‖r‖ ≤ 8 * ρ ^ 3 := by sorry

def crossTrace (Q A B : Matrix n n ℂ) : ℂ := (Q * A * (1 - Q) * B).trace

lemma crossTrace_eq_trace_sub_trace (Q A B : Matrix n n ℂ) :
    crossTrace Q A B = (Q * (A * B)).trace - (Q * A * (Q * B)).trace := by sorry

def crossTraceSum (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (crossTrace Q A₁ A₁ + crossTrace Q A₂ A₂ + crossTrace Q A₃ A₃) / 2 +
    crossTrace Q A₁ A₂ + crossTrace Q A₁ A₃ + crossTrace Q A₂ A₃

def expMinor (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det

def logMinorQuadratic (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃

def logMinorRemainder (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  log (expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃))

lemma exists_expMinor_eq_cexp (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ∃ r : ℂ, expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 216 * ρ ^ 3 := by sorry

lemma expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder (hQ : IsStarProjection Q)
    (hρ : ρ ≤ 1 / 10) (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + logMinorRemainder Q A₁ A₂ A₃) := by sorry

lemma norm_logMinorRemainder_le_of_norm_le (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * ρ ^ 3 := by sorry

lemma expMinor_mul_mem_slitPlane (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃) ∈ slitPlane := by sorry

lemma one_add_mul_exp_sub_one (hQ : IsIdempotentElem Q) (hA : Commute Q A) :
    1 + Q * (NormedSpace.exp A - 1) = NormedSpace.exp (Q * A) := by sorry

lemma logMinorRemainder_eq_zero (hQ : IsIdempotentElem Q)
    (h₁ : Commute Q A₁) (h₂ : Commute Q A₂) (h₃ : Commute Q A₃) :
    logMinorRemainder Q A₁ A₂ A₃ = 0 := by sorry

lemma logMinorRemainder_conj {U : Matrix n n ℂ} (hU : U * U = 1) (hUQ : Commute U Q) :
    logMinorRemainder Q (U * A₁ * U) (U * A₂ * U) (U * A₃ * U) = logMinorRemainder Q A₁ A₂ A₃ := by sorry

def crossPart (Q A : Matrix n n ℂ) : Matrix n n ℂ := Q * A * (1 - Q) + (1 - Q) * A * Q

def scaleCross (Q A : Matrix n n ℂ) (τ : ℂ) : Matrix n n ℂ :=
  A - crossPart Q A + τ • crossPart Q A

lemma scaleCross_one : scaleCross Q A 1 = A := by sorry

lemma commute_scaleCross_zero (hQ : IsIdempotentElem Q) : Commute Q (scaleCross Q A 0) := by sorry

lemma scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    scaleCross Q A (-τ) = (2 * Q - 1) * scaleCross Q A τ * (2 * Q - 1) := by sorry

lemma norm_crossPart (hQ : IsStarProjection Q) : ‖crossPart Q A‖ = ‖⁅Q, A⁆‖ := by sorry

lemma norm_sub_crossPart_le (hQ : IsStarProjection Q) : ‖A - crossPart Q A‖ ≤ ‖A‖ := by sorry

lemma norm_scaleCross_le (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) (hζ : ‖⁅Q, A⁆‖ ≤ ζ) {τ : ℂ}
    (hτ : ‖τ‖ * ζ ≤ δ) : ‖scaleCross Q A τ‖ ≤ 2 * δ := by sorry

lemma differentiable_matrix_det : Differentiable ℂ (det : Matrix n n ℂ → ℂ) := by sorry

lemma differentiable_expMinor_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      expMinor Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by sorry

lemma differentiable_logMinorQuadratic_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      logMinorQuadratic Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by sorry

lemma norm_le_mul_sq_of_even {f : ℂ → ℂ} {R C : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (h_even : ∀ w : ℂ, f (-w) = f w)
    (h_zero : f 0 = 0) (h_bound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f w‖ ≤ C)
    (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ C * (‖z‖ / R) ^ 2 := by sorry

lemma logMinorRemainder_scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    logMinorRemainder Q (scaleCross Q A₁ (-τ)) (scaleCross Q A₂ (-τ)) (scaleCross Q A₃ (-τ)) =
      logMinorRemainder Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by sorry

lemma norm_logMinorRemainder_le (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20) (hζ : 0 < ζ)
    (hζδ : ζ < δ) (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * (2 * δ) ^ 3 * (ζ / δ) ^ 2 := by sorry

theorem exists_det_one_add_proj_mul_eq_exp (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20)
    (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ∃ r : ℂ, (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det =
        cexp ((Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 10 ^ 4 * δ * ζ ^ 2 := by sorry

end New.DiscreteSeries

end
