import Lib.Weil.Fock.Basic

namespace New.Fock

open MeasureTheory Matrix Heisenberg.IsVacuum Norms.Operator Complex Filter Finset Real

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} (N : ℕ) (c : ℂ) (v : fockSpace ε)
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {F : Y → fockSpace ε}

noncomputable def fockMoment : ENNReal := ∫⁻ y : ι → ℂ,
  (1 + ‖y‖ₑ) ^ N * ‖v y‖ₑ ∂normalizedVolume ι

private lemma integrable_fockVector (f : fockSpace ε) : Integrable (⇑f) (normalizedVolume ι) := by sorry

private lemma enorm_eq_lintegral_enorm (f : fockSpace ε) :
    ‖f‖ₑ = ∫⁻ x : ι → ℂ, ‖f x‖ₑ ∂normalizedVolume ι := by sorry

lemma fockMoment_zero : fockMoment 0 v = ‖v‖ₑ := by sorry

lemma fockMoment_smul : fockMoment N (c • v) = ‖c‖ₑ * fockMoment N v := by sorry

lemma fockMoment_eq :
    fockMoment N v =
      ∫⁻ y : ι → ℂ, ENNReal.ofReal ((1 + ‖y‖) ^ N * ‖v y‖) ∂normalizedVolume ι := by sorry

lemma fockMoment_realHeisenbergOp_le (y : ι → ℂ) :
    fockMoment N (realHeisenbergOp y v) ≤ (1 + ‖y‖ₑ) ^ N * fockMoment N v := by sorry

def _root_.New.Exchange.IsSchwartzVector : Prop := ∀ N : ℕ, fockMoment N v ≠ ⊤

variable {v}

lemma enorm_le_mul_fockMoment {S : ℝ} {ℓ : fockSpace ε →L[ℂ] ℂ}
    (h_bound : ∀ z : ι → ℂ, ‖ℓ (realHeisenbergOp z vacVector)‖ / (1 + ‖z‖) ^ N ≤ S) :
    ‖ℓ v‖ₑ ≤ ENNReal.ofReal S * fockMoment N v := by sorry

lemma fockMoment_polyVector_ne_top (P : MvPolynomial ι ℂ) :
    fockMoment N (polyVector ε P) ≠ ⊤ := by sorry

lemma isSchwartzVector_vacVector : Exchange.IsSchwartzVector (vacVector : fockSpace ε) := by sorry

lemma fockMoment_integral_le :
    fockMoment N (integral ν F) ≤ ∫⁻ t : Y, fockMoment N (F t) ∂ν := by sorry

lemma isSchwartzVector_integral (hF_meas : AEStronglyMeasurable F ν)
    (h_fin : ∀ N : ℕ, ∫⁻ y : Y, fockMoment N (F y) ∂ν ≠ ⊤) :
    Integrable F ν ∧ Exchange.IsSchwartzVector (integral ν F) := by sorry

lemma lintegral_fockMoment_smul_le {κ : Type*} [Fintype κ] [DecidableEq κ] {η : κ → ℤˣ}
    {F : (ι → ℂ) → fockSpace (ι := κ) η} {N N' : ℕ} {C : ENNReal}
    (h_growth : ∀ y : ι → ℂ, fockMoment N' (F y) ≤ C * (1 + ‖y‖ₑ) ^ N) :
    ∫⁻ y : ι → ℂ, fockMoment N' (v y • F y) ∂normalizedVolume ι ≤ C * fockMoment N v := by sorry

omit [DecidableEq ι] in

lemma pow_mul_realVac_le {s t : ℝ} {u : ι → ℂ} (h_le_mul : s ≤ (‖u‖ + 1) * t) (hs_nonneg : 0 ≤ s)
    (ht_nonneg : 0 ≤ t) :
    s ^ N * ‖realVac u‖ ≤ Real.exp (N ^ 2) * t ^ N := by sorry

lemma pow_mul_realVac_mul_realVac_mul_exp_le (y w : ι → ℂ) :
    (1 + ‖w‖) ^ N * (‖realVac w‖ * ‖realVac y‖ * rexp ‖Star.star (holomorphicCoord ε y) ⬝ᵥ
      holomorphicCoord ε w‖) ≤
      rexp (N ^ 2) * (1 + ‖y‖) ^ N := by sorry

private noncomputable def prodX {k : ℕ} (p : Fin k → ι) : MvPolynomial ι ℂ := ∏ j, .X (p j)

private noncomputable def partialKernelOp (ε : ι → ℤˣ) (n : ℕ) : fockSpace ε →L[ℂ] fockSpace ε :=
  ∑ k ∈ range n, ∑ p : Fin k → ι,
    (k.factorial⁻¹ : ℂ) • (fockInner (polyVector ε (prodX p))).smulRight (polyVector ε (prodX p))

private lemma smul_one_sub_partialKernelOp_apply (v : fockSpace ε) (n : ℕ) (y w : ι → ℂ) :
    (v y • (1 - partialKernelOp ε n) (realHeisenbergOp y vacVector)) w =
      v y * realVac w * realVac y *
        (NormedSpace.exp (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) -
          ∑ k ∈ range n, (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) ^ k /
            k.factorial) := by sorry

private lemma norm_smul_mul_sum_le (N m n : ℕ) (v : fockSpace ε) (y w : ι → ℂ) :
    ‖(1 + ‖w‖) ^ N • (v y * realVac w * realVac y *
        ∑ k ∈ range n, (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) ^ k /
          k.factorial)‖ ≤
      rexp ((m + N : ℕ) ^ 2) * ((1 + ‖y‖ₑ) ^ (m + N) * ‖v y‖ₑ).toReal *
        (1 + ‖w‖) ^ (-(m : ℝ)) := by sorry

lemma exists_tendsto_fockMoment (hv : Exchange.IsSchwartzVector v) :
    ∃ P : ℕ → MvPolynomial ι ℂ, ∀ N : ℕ,
      Tendsto (fun n : ℕ ↦ fockMoment N (v - polyVector ε (P n))) atTop (nhds 0) := by sorry

omit [DecidableEq ι] in

lemma one_add_enorm_mulVec_le {p : Type*} [Fintype p] (A : Matrix ι p ℂ) (y : p → ℂ) :
    1 + ‖A *ᵥ y‖ₑ ≤ (1 + ‖A‖ₑ) * (1 + ‖y‖ₑ) := by sorry

private lemma realWeil_eq_integral (u : USign ε) (v : fockSpace ε) :
    realWeil u v = realMultiplier u • ∫ y : ι → ℂ,
      v y • realHeisenbergOp ((u : Matrix ι ι ℂ) *ᵥ y) (vacVector : fockSpace ε)
        ∂normalizedVolume ι := by sorry

lemma fockMoment_realWeil_le (u : USign ε) :
    fockMoment N (realWeil u v) ≤
      ‖realMultiplier u‖ₑ *
        ((1 + ‖(u : Matrix ι ι ℂ)‖ₑ) ^ N * fockMoment N (vacVector : fockSpace ε) *
          fockMoment N v) := by sorry

end New.Fock

section MomentDifference

open Complex MeasureTheory ENNReal Matrix

lemma New.Fock.hasDerivAt_realHeisenbergOp_realHeisenbergOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (y z : ι → ℂ) (P : MvPolynomial ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ realHeisenbergOp (r • y) (realHeisenbergOp z (polyVector ε P)))
      (realHeisenbergOp (s • y) (realHeisenbergOp z (polyVector ε
        ((star z ⬝ᵥ signMatrix ε *ᵥ y - star y ⬝ᵥ signMatrix ε *ᵥ z) • P + heisenbergDeriv ε y P))))
      s := by sorry

lemma New.Fock.exists_norm_realHeisenbergOp_polyVector_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (N : ℕ) (P : MvPolynomial ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ℓ : fockSpace ε →L[ℂ] ℂ), 0 ≤ t → t ≤ 1 →
      (∀ (f : fockSpace ε) (B : ℝ),
        (∀ y : ι → ℂ, ‖y‖ ≤ t → ‖ℓ f - ℓ (realHeisenbergOp y f)‖ ≤ B) → ‖ℓ f‖ ≤ B) →
      ∀ z : ι → ℂ, ‖ℓ (realHeisenbergOp z (polyVector ε P))‖ ≤ C * ‖ℓ‖ * t ^ N * (1 + ‖z‖) ^ N := by sorry

lemma New.Fock.exists_enorm_le_mul_fockMoment_of_norm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (N : ℕ) :
    ∃ C : NNReal, ∀ (t : ℝ) (ℓ : fockSpace ε →L[ℂ] ℂ) {v : fockSpace ε}, 0 ≤ t →
      (t < 1 → ∀ (f : fockSpace ε) (B : ℝ),
        (∀ y : ι → ℂ, ‖y‖ ≤ t → ‖ℓ f - ℓ (realHeisenbergOp y f)‖ ≤ B) → ‖ℓ f‖ ≤ B) →
      ‖ℓ v‖ₑ ≤ ENNReal.ofReal (C * ‖ℓ‖ * t ^ N) * fockMoment N v := by sorry

end MomentDifference
