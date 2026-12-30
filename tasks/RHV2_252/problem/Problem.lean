import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.Weil.Fock.PolynomialVectors

namespace New.Fock

open Matrix MvPolynomial Finset Int Heisenberg.IsVacuum

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

noncomputable def complexLinearPart : Matrix ι ι ℂ :=
  posProj ε * u * posProj ε + posProj (-ε) * (u : Matrix ι ι ℂ)ᴴᵀ * posProj (-ε)

lemma complexLinearPart_apply (i j : ι) :
    complexLinearPart u i j =
      if ε i = ε j then
        (if ε i = 1 then (u : Matrix ι ι ℂ) i j else star ((u : Matrix ι ι ℂ) i j))
      else 0 := by sorry

lemma det_complexLinearPart :
    (complexLinearPart u).det =
      realMultiplier u * principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ¬ε i = -1 := by sorry

lemma realMultiplier_ne_zero : realMultiplier u ≠ 0 := by sorry

noncomputable instance : Invertible (complexLinearPart u) :=
  invertibleOfIsUnitDet (complexLinearPart u) <| by
    have h_pos : principalMinor (u : Matrix ι ι ℂ) (fun i : ι ↦ ¬ε i = -1) =
        (u : Matrix ι ι ℂ).det * realMultiplier u := U.principalMinor_compl u
    rw [det_complexLinearPart, h_pos]
    simp [realMultiplier_ne_zero, GeneralLinearGroup.det_ne_zero]

omit [DecidableEq ι] in

lemma harmonic_induction {r : Rel ι ι} (S : Submodule ℂ (MvPolynomial ι ℂ)) (h_one : 1 ∈ S)
    (h_mul : ∀ j : ι, ∀ P ∈ S, (∀ i : ι, r i j → pderiv i P = 0) → X j * P ∈ S)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, r i j → pderiv i (pderiv j P) = 0) : P ∈ S := by sorry

variable {κ : Sort*} {d : ι → κ}

lemma fockMatrixCoeff_pderiv (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {i : ι}
    (hQ : ∀ k : ι, d k = d i → ε k ≠ ε i → pderiv k Q = 0) :
    fockMatrixCoeff u Q (pderiv i P) =
      ∑ k : ι, star (complexLinearPart u k i) * fockMatrixCoeff u (X k * Q) P := by sorry

lemma fockMatrixCoeff_X_mul (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {j : ι}
    (hQ : ∀ i : ι, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    fockMatrixCoeff u (X j * Q) P =
      ∑ i : ι, (complexLinearPart u)ᴴ⁻¹ j i * fockMatrixCoeff u Q (pderiv i P) := by sorry

lemma fockMatrixCoeff_one_left (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    fockMatrixCoeff u 1 P =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ *
        fockInner (polyVector ε 1) (polyVector ε P) := by sorry

lemma fockMatrixCoeff_eq_fockInner (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (Q : MvPolynomial ι ℂ) (hQ : ∀ i j : ι, d i = d j → ε i ≠ ε j → pderiv i (pderiv j Q) = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    fockMatrixCoeff u Q P =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ *
        fockInner (polyVector ε (linSubst (complexLinearPart u)⁻¹ Q)) (polyVector ε P) := by sorry

end New.Fock

namespace New.Fock

open MvPolynomial Matrix ComplexOrder Kronecker MatrixOrder Fintype Norms.L2Operator
  Algebra.TensorProduct NonUnitalStarAlgHom Heisenberg.IsVacuum

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (ε : R → ℤˣ)
  (ε' : C → ℤˣ)

noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kroneckerHom IsHermitianInvolution.mul_self
    (by simp [signMatrix, pairSign, diagonal_kronecker_diagonal])

lemma coe_pairHom (g : USign ε') (h : USign ε) :
    (pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ) =
      (h : Matrix R R ℂ) ⊗ₖ (g : Matrix C C ℂ)⁻¹ᵀ := by sorry

lemma norm_pairHom_le (g : USign ε') (h : USign ε) :
    ‖(pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ)‖ ≤
      ‖(g : Matrix C C ℂ)‖ * ‖(h : Matrix R R ℂ)‖ := by sorry

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

@[simps] noncomputable def detTwist : USign ε →* fockSpace ε' →L[ℂ] fockSpace ε' where
  toFun g := (g : Matrix R R ℂ).det ^ γ • realWeil (f g)
  map_one' := by simp
  map_mul' := by simp [mul_zpow, mul_comm, smul_smul]

variable {f : USign ε →* USign ε'} {γ : ℤ}

lemma norm_realWeil_le (g : USign ε') :
    ‖realWeil g‖ ≤ ‖(vacVector : fockSpace ε')‖ * ‖realMultiplier g‖ := by sorry

lemma isUnitaryRep_detTwist {a : ℝ}
    (h_norm : ∀ {g : USign ε}, ‖(f g : Matrix C C ℂ)‖ ≤ a * ‖(g : Matrix R R ℂ)‖)
    (hf : Continuous f := by
      rw [continuous_U_iff_matrix]
      fun_prop [kroneckerMap]) :
    IsUnitaryRep (card C) (detTwist f γ) fockInner := by sorry

lemma isDerivedAction_detTwist {ρ : GlModule R (MvPolynomial C ℂ)}
    (F : Matrix R R ℂ →ₗ[ℂ] Matrix C C ℂ) (c : ℤˣ)
    (hρ : ρ.ρ = weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap R ℂ ℂ).smulRight 1)
    (h_exp : ∀ Y : unitaryLie (signMatrix ε),
      (f (expU Y) : Matrix C C ℂ) = c • F (NormedSpace.exp (c • (Y : Matrix R R ℂ)))) :
    IsDerivedAction (detTwist f γ) (polyVector ε') ρ := by sorry

lemma fockInner_detTwist_pos {κ : Sort*} (d : C → κ) {P : MvPolynomial C ℂ} {z : USign ε}
    (hP_ne : P ≠ 0) (hz_pos : (z : Matrix R R ℂ).PosDef) (hfz_pos : (f z : Matrix C C ℂ).PosDef)
    (h_block : ∀ i j : C, d i ≠ d j → (f z : Matrix C C ℂ) i j = 0)
    (h_harmonic : ∀ i j : C, d i = d j → ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) :
    0 < fockInner (polyVector ε' P) (detTwist f γ z (polyVector ε' P)) := by sorry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ι → ℤˣ} (T : FockDualPair ε ε' ι)
  (π : USign ε →* fockSpace η →L[ℂ] fockSpace η)

structure _root_.New.OscillatorRep where

  unitary_rep : IsUnitaryRep (card ι) π fockInner

  derives : IsDerivedAction π (polyVector η) T.oscRows

  inner_pos (P : MvPolynomial ι ℂ) (z : USign ε) (hP_ne : P ≠ 0)
    (hP_harmonic : T.IsTermwiseHarmonic P) (hz_pos : (z : Matrix R R ℂ).PosDef) :
    0 < fockInner (polyVector η P) (π z (polyVector η P))

structure _root_.New.OscillatorPair (π' : USign ε' →* fockSpace η →L[ℂ] fockSpace η) extends
    OscillatorRep T π where

  column_rep : OscillatorRep T.swap π'

  commute (g : USign ε) (h : USign ε') : Commute (π g) (π' h)

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ε : R → ℤˣ}
  {ε' : C → ℤˣ}

lemma weilDeriv_single_kronecker_one (η : R × C → ℤˣ) (a b : R) :
    weilDeriv η (single a b 1 ⊗ₖ 1) = ∑ c : C, glOp η (a, c) (b, c) := by sorry

lemma weilDeriv_one_kronecker_single (η : R × C → ℤˣ) (a b : C) :
    weilDeriv η (1 ⊗ₖ single a b 1) = ∑ r : R, glOp η (r, a) (r, b) := by sorry

lemma oscillatorRep_detTwist_inr (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ) := by sorry

lemma oscillatorRep_detTwist_inl (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ').swap
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by sorry

lemma oscillatorPair_detTwist {γ γ' : ℤ} :
    OscillatorPair (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ)
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by sorry

lemma principalMinor_kronecker_one (g : Matrix R R ℂ) (p : R × C → Prop) [DecidablePred p] :
    principalMinor (g ⊗ₖ 1) p = ∏ c : C, principalMinor g fun r : R ↦ p (r, c) := by sorry

end New.Fock
