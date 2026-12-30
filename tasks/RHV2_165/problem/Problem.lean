import Lib.DiscreteSeries.Theta.FockDualPair
import Lib.General.LinearAlgebra.MatricesNearIdentity
import Lib.Weil.Fock.WeightedNorms

private lemma MvPolynomial.sesqForm_apply_eq_zero_of_mul_X_eq_pderiv {σ : Type*}
    (B : MvPolynomial σ ℂ →ₗ⋆[ℂ] MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (h_one : B 1 1 = 0)
    (h_right : ∀ (j : σ) (P Q : MvPolynomial σ ℂ),
      B Q (P * MvPolynomial.X j) = B (MvPolynomial.pderiv j Q) P)
    (h_left : ∀ (j : σ) (P Q : MvPolynomial σ ℂ),
      B (Q * MvPolynomial.X j) P = B Q (MvPolynomial.pderiv j P))
    (Q P : MvPolynomial σ ℂ) :
    B Q P = 0 := by sorry

namespace New.Fock

section FockInnerProduct

open ComplexConjugate Matrix Complex Heisenberg.IsVacuum Finset MvPolynomial

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

@[simp]
lemma realWeil_vacVector_apply_zero (u : USign ε) :
    realWeil u vacVector 0 = (principalMinor u (ε · = -1))⁻¹ := by sorry

@[simp]
noncomputable abbrev fockMatrixCoeff (u : USign ε) (P Q : MvPolynomial ι ℂ) : ℂ :=
  fockInner P (realWeil u Q)

private lemma fockMatrixCoeff_heisenbergDeriv_single (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι)
    (c : ℂ) :
    fockMatrixCoeff u Q (heisenbergDeriv ε (Pi.single j c) P) =
      star (fockInner (realWeil u P) (polyVector ε (heisenbergDeriv ε (-c • col u j) Q))) := by sorry

lemma fockMatrixCoeff_raiseOp (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    fockMatrixCoeff u Q (raiseOp ε j P) =
      ∑ i : ι, u.val i j * ε i * fockMatrixCoeff u (lowerOp ε i Q) P := by sorry

lemma fockMatrixCoeff_lowerOp (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    ε j * fockMatrixCoeff u Q (lowerOp ε j P) =
      ∑ i : ι, conj (u.val i j) * fockMatrixCoeff u (raiseOp ε i Q) P := by sorry

lemma fockMatrixCoeff_raiseOp_lowerOp (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    fockMatrixCoeff u Q (raiseOp ε j P) =
      ∑ i : ι, u.val i j * ε i * fockMatrixCoeff u (lowerOp ε i Q) P ∧
    ε j * fockMatrixCoeff u Q (lowerOp ε j P) =
      ∑ i : ι, conj (u.val i j) * fockMatrixCoeff u (raiseOp ε i Q) P := by sorry

lemma fockInner_X_mul (P Q : MvPolynomial ι ℂ) (i : ι) :
    fockInner (polyVector ε (X i * P)) Q = fockInner (polyVector ε P) (pderiv i Q) := by sorry

lemma fockInner_polyVector (P Q : MvPolynomial ι ℂ) :
    fockInner P (polyVector ε Q) = fockPairing ℂ (MvPolynomial.map conj P) Q := by sorry

open scoped Nat in

lemma fockInner_polyVector_monomial {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)
    (μ μ' : ι →₀ ℕ) :
    fockInner (polyVector ε (monomial μ 1)) (polyVector ε (monomial μ' 1)) =
      if μ = μ' then ∏ i ∈ μ.support, ((μ i)! : ℂ) else 0 := by sorry

lemma denseRange_polyVector : DenseRange (polyVector ε) := by sorry

end FockInnerProduct

section FockDerivative

open Matrix Int MvPolynomial Finset Heisenberg.IsVacuum Norms.L2Operator

variable {ι : Type} [Fintype ι] {ε : ι → ℤˣ}

private lemma hasDerivAt_det_posProj_add_mul [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) :
    HasDerivAt (fun t : ℝ ↦ (posProj ε + (1 - posProj ε) * ((γ t : GL ι ℂ) : Matrix ι ι ℂ)).det)
      ((1 - posProj ε) * Y).trace 0 := by sorry

private lemma star_mul_sign_eq_neg_sign_mul_of_hasDerivAt [DecidableEq ι]
    {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (i j : ι) :
    star (Y j i) * ε j = -(ε i * Y i j) := by sorry

private lemma differentiableAt_realWeil_polyVector [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) 0 := by sorry

private lemma valueAt_zero_polyVector_glOp_one [DecidableEq ι] (a b : ι) :
    valueAt 0 (polyVector ε (glOp ε a b 1)) = -(1 - posProj ε) b a := by sorry

private lemma fockInner_raiseOp_eq_of_hasDerivAt [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (fockInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    fockInner Q (D (raiseOp ε j P)) =
      ∑ i : ι, Y i j * ε i * fockInner (lowerOp ε i Q) (polyVector ε P) +
        ε j * fockInner (lowerOp ε j Q) (D P) := by sorry

private lemma fockInner_lowerOp_eq_of_hasDerivAt [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0)
    {D : MvPolynomial ι ℂ → fockSpace ε}
    (hD : ∀ Q P : MvPolynomial ι ℂ,
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (fockInner Q (D P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    ε j * fockInner Q (D (lowerOp ε j P)) =
      ∑ i : ι, starRingEnd ℂ (Y i j) * fockInner (raiseOp ε i Q) (polyVector ε P) +
        fockInner (raiseOp ε j Q) (D P) := by sorry

theorem hasDerivAt_realWeil [DecidableEq ι] {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by sorry

end FockDerivative

end New.Fock
