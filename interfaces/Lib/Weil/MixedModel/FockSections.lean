import Lib.General.Analysis.MeanValueAndTaylor
import Lib.Weil.Fock.WeightedNorms

namespace New.Fock

section MixedFockModel

open Matrix ENNReal Exchange

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ε' : ι' → ℤˣ)
  (ε : ι → ℤˣ) (p : Type*) [Fintype p] [DecidableEq p]

structure MixedModel where

  L : Matrix ι' p ℂ

  K : Matrix ι' p ℂ

  I : Matrix ι' ι ℂ

  slice : (p → ℂ) → fockSpace ε' →L[ℂ] fockSpace ε

  exists_decomp :
    ∃ (A : Matrix p ι' ℂ) (W : Matrix ι ι' ℂ) (B : Matrix p ι' ℂ),
      ∀ y : ι' → ℂ, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y

  slice_realHeisenbergOp (a a' : p → ℂ) (w : ι → ℂ) (b : p → ℂ) (v : fockSpace ε') :
      slice a (realHeisenbergOp (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
        (realHeisenberg 1).β (2 • a + a') b • realHeisenbergOp w (slice (a + a') v)

  slice_vac (a : p → ℂ) : slice a vacVector = Complex.exp (-(star a ⬝ᵥ a)) • vacVector

variable {ε' ε p} (h : MixedModel ε' ε p)

lemma MixedModel.exists_fockMoment_slice_le (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : p → ℂ) (v : fockSpace ε'),
      (1 + ‖a‖ₑ) ^ M * fockMoment N (h.slice a v) ≤ C * fockMoment (N + M) v := by sorry

lemma MixedModel.isSchwartzVector_slice (a : p → ℂ) {v : fockSpace ε'} (hv : IsSchwartzVector v) :
    IsSchwartzVector (h.slice a v) := by sorry

end MixedFockModel

section RapidSections

open MeasureTheory Function ContinuousLinearMap Real Complex Heisenberg IsVacuum Matrix Finset
  Exchange Norms.Elementwise ContDiff Continuous ENNReal

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {p : Type} [Fintype p] [DecidableEq p] (h : MixedModel ε' ε p)

private lemma realHeisenbergOp_vacVector_apply {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {ε' : ι' → ℤˣ} (a w : ι' → ℂ) :
    (realHeisenbergOp a vacVector : fockSpace ε') w =
      cexp ((star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2) *
        cexp (-(star (w - a) ⬝ᵥ (w - a)) / 2) := by sorry

omit [DecidableEq ι] [DecidableEq p] in

lemma exists_smooth_exponent_coherent {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) :
    ∃ q : ((ι → ℂ) × (ι' → ℂ)) × EuclideanSpace ℂ p → ℂ,
      (∀ (y : ι → ℂ) (w : ι' → ℂ) (x : EuclideanSpace ℂ p),
        cexp (q ((y, w), x)) = (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) ∧
      ContDiff ℝ ∞ q ∧
      ∀ r > (0 : ℝ), ∀ (t : (ι → ℂ) × (ι' → ℂ)) (x : EuclideanSpace ℂ p),
        q (r⁻¹ • t, x) / (r : ℂ)⁻¹ ^ 2 = q (t, x) := by sorry

omit [DecidableEq ι] [DecidableEq p] in

lemma exists_norm_fourier_coherent_le {d : EuclideanSpace ℂ p → ℂ} (d_smooth : ContDiff ℝ ∞ d)
    (d_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) (M n : ℕ) :
    ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n *
          ‖FourierTransform.fourier
            (fun x : EuclideanSpace ℂ p ↦
              d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w)
            b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + n) := by sorry

omit [DecidableEq p] in

lemma lintegral_fockMoment_realHeisenbergOp_fourier_ne_top {d : EuclideanSpace ℂ p → ℂ}
    (d_smooth : ContDiff ℝ ∞ d) (d_supp : HasCompactSupport d)
    {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ} (A_smooth : ContDiff ℝ ∞ A)
    {ξ : fockSpace ε} (hξ : IsSchwartzVector ξ) (k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ))
    (N : ℕ) :
    ∫⁻ z : (ι → ℂ) × EuclideanSpace ℂ p,
        fockMoment N (realHeisenbergOp (k z.2) (FourierTransform.fourier
          (fun x : EuclideanSpace ℂ p ↦
            d x • ξ z.1 • (realHeisenbergOp (A x z.1) vacVector : fockSpace ε')) z.2))
        ∂(normalizedVolume ι).prod volume ≠ ⊤ := by sorry

private lemma realHeisenberg_β_eq_fourierChar (x : p → ℂ) (b : EuclideanSpace ℂ p) :
    ((realHeisenberg 1).β (x + x) ((-↑π * Complex.I) • b.ofLp) : ℂ) =
      (fourierChar (inner ℝ b (.toLp 2 x)) : ℂ) := by sorry

lemma MixedModel.exists_isSchwartzVector_slice_eq {τ : (p → ℂ) → ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → USign ε}
    (hu : ContDiff ℝ ∞ fun x : p → ℂ ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)) {ξ : fockSpace ε}
    (hξ : IsSchwartzVector ξ) :
    ∃ Φ : fockSpace ε', IsSchwartzVector Φ ∧ ∀ x : p → ℂ, h.slice x Φ = τ x • realWeil (u x) ξ := by sorry

end RapidSections

end New.Fock
