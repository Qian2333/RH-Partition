import Lib.CM.Sigma.Basic

section CircleMean

open MeasureTheory Real AddCircle

theorem New.integral_eq_of_circle_mean {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    {f g : G → ℂ} {T : UnitAddCircle → G → G} (hT_meas : Measurable T.uncurry)
    (hT : ∀ θ : UnitAddCircle, MeasurePreserving (T θ) μ μ) (hf : Integrable f μ)
    (h_mean : ∀ x : G, ∫ θ : UnitAddCircle, f (T θ x) = g x) :
    ∫ x : G, f x ∂μ = ∫ x : G, g x ∂μ := by sorry

theorem New.integral_comp_toCircle_eq_apply_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    ∫ θ : UnitAddCircle, f θ.toCircle = f 0 := by sorry

lemma New.le_of_halving {X : Sort*} {f : X → ℝ} {c B : ℝ} (hB : ∀ x : X, f x ≤ B) (hc : 0 ≤ c)
    (h_halve : ∀ M ≥ (0 : ℝ), (∀ x : X, f x ≤ M) → ∀ x : X, f x ≤ M / 2 ∨ f x ≤ c) (x : X) :
    f x ≤ c := by sorry

end CircleMean

section TaylorSeries

open PowerSeries Finset Nat AnalyticAt Complex

attribute [fun_prop] Differentiable.analyticAt

namespace New

@[simp]
lemma coeff_taylorAtZero {f : ℂ → ℂ} (n : ℕ) :
    coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! := by sorry

@[simp]
lemma constantCoeff_taylorAtZero {f : ℂ → ℂ} : constantCoeff (taylorAtZero f) = f 0 := by sorry

@[simp]
lemma taylorAtZero_const (c : ℂ) : (taylorAtZero fun _ : ℂ ↦ c) = C c := by sorry

@[simp]
lemma taylorAtZero_comp_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z : ℂ ↦ f (a * z)) = rescale a (taylorAtZero f) := by sorry

lemma eq_of_taylorAtZero_eq {f g : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : taylorAtZero f = taylorAtZero g) : f = g := by sorry

@[simp]
lemma taylorAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z + g z) = taylorAtZero f + taylorAtZero g := by sorry

@[simp]
lemma taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z * g z) = taylorAtZero f * taylorAtZero g := by sorry

@[simp]
lemma taylorAtZero_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : Polynomial ℂ) :
    taylorAtZero (fun z : ℂ ↦ P.eval (f z)) = Polynomial.aeval (taylorAtZero f) P := by sorry

@[simp]
lemma taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorAtZero (fun z : ℂ ↦ f z ^ n) = taylorAtZero f ^ n := by sorry

end New

end TaylorSeries

section PowerExpBound

open Real

lemma New.pow_le_exp_log_factorial_add (l : ℕ) (x : NNReal) (v : ℝ) :
    (x : ℝ) ^ l ≤ exp (log l.factorial + l * v + x / exp v) := by sorry

end PowerExpBound

section SmoothMatrices

open Matrix ContDiff Norms.Elementwise NormedSpace

namespace New

variable {X l m o : Type*}
  {N : ℕ∞ω} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

lemma exists_contDiff_eventuallyEq {Y : Type*} [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} {x : X} (hf : ContDiffAt ℝ ω f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds x] f := by sorry

@[fun_prop]
lemma contDiff_conj : ContDiff ℝ N (starRingEnd ℂ) := by sorry

@[fun_prop]
lemma contDiff_matrix_mul [Fintype o] :
    ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 * p.2 := by sorry

@[fun_prop]
lemma contDiff_conjTranspose : ContDiff ℝ N (conjTranspose : Matrix l m ℂ → Matrix m l ℂ) := by sorry

@[fun_prop]
lemma contDiff_matrix_exp [DecidableEq m] : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) := by sorry

end New

end SmoothMatrices
