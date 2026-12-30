import Lib.General.LinearAlgebra.HermitianMatrices
import Lib.General.Measure.HaarModulus
import Lib.General.Measure.IntegralOperators
import Lib.Weil.Construction.WeilOperators

noncomputable section

section FockBasic

open Matrix Complex MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

def realHeisenberg : Heisenberg (ι → ℂ) where
  β x y := Complex.exp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2)
  add_left x x' y := by
    simp [← exp_add, mulVec_add]
    grind
  add_right x y y' := by
    simp [← exp_add, mulVec_add]
    grind
  self_eq_one x := by simp
  norm_eq_one x y := by

    simp [signMatrix, dotProduct, mulVec_diagonal, norm_exp, Finset.sum_add_distrib, sub_eq_zero]
    grind
  cont := by fun_prop

def realVac : ℂ := Complex.exp (-(star x ⬝ᵥ x) / 2)

def posProj : Matrix ι ι ℂ := diagonal fun i ↦ if ε i = 1 then 1 else 0

def holomorphicCoord : (ι → ℂ) →L[ℝ] ι → ℂ :=
  (1 +
    mulVecBilin ℝ ℝ (posProj ε) * ((starL' ℝ).toLinearEquiv.toLinearMap - 1)).toContinuousLinearMap

lemma holomorphicCoord_eq : holomorphicCoord ε x = fun i : ι ↦
  if ε i = 1 then star x i else x i := by sorry

def raiseOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then .mulLeft ℂ (X a) else -(pderiv a).toLinearMap

def lowerOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then (pderiv a).toLinearMap else LinearMap.mulLeft ℂ (X a)

def glOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := raiseOp ε a * lowerOp ε b

def weilDeriv : Matrix ι ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ a : ι, ∑ b : ι, (entryLinearMap ℂ ℂ a b).smulRight (glOp ε a b)

def heisenbergDeriv : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i : ι, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)

end New.Fock

end FockBasic

section FockSignProjections

open Matrix Fintype Norms.L2Operator

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

lemma posProj_mul_posProj : posProj ε * posProj ε = posProj ε := by sorry

omit [Fintype ι] in
lemma conjTranspose_posProj : (posProj ε)ᴴ = posProj ε := by sorry

omit [Fintype ι] in
lemma conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by sorry

@[simp]
lemma posProj_mul_self :
    posProj ε * posProj ε = posProj ε ∧
    (posProj ε)ᴴ = posProj ε ∧
    (signMatrix ε)ᴴ = signMatrix ε := by sorry

omit [Fintype ι] in
theorem signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε) := by sorry

theorem principalMinor_sign_eq_det (u : Matrix ι ι ℂ) :
    principalMinor u (ε · = -1) = (posProj ε + (1 - posProj ε) * u).det := by sorry

noncomputable def realMultiplier : ℂ := starRingEnd ℂ (principalMinor u (ε · = -1))

theorem norm_realMultiplier_le : ‖realMultiplier u‖ ≤ ‖u.val.val‖ ^ card ι := by sorry

end New.Fock

end FockSignProjections

section FockVacuum

open MeasureTheory Matrix Complex ComplexOrder Finset MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

lemma beta_mul_realVac (x y : ι → ℂ) :
    (realHeisenberg ε).β y x * realVac (x - y) =
      realVac x * realVac y * exp (star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε x) := by sorry

lemma integrable_exp_mul_realVac (C : ℝ) :
    Integrable (fun u : ι → ℂ ↦ Real.exp (C * ‖u‖) * ‖realVac u‖) (normalizedVolume ι) := by sorry

lemma integral_exp_holomorphicCoord (c ζ₀ : ι → ℂ) :
    ∫ z : ι → ℂ, exp (c ⬝ᵥ holomorphicCoord ε z) * exp (star (holomorphicCoord ε z) ⬝ᵥ ζ₀) * exp
      (-(star z ⬝ᵥ z))
      ∂normalizedVolume ι = exp (c ⬝ᵥ ζ₀) := by sorry

instance isVacuum_realVac : (realHeisenberg ε).IsVacuum (normalizedVolume ι) realVac := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ι", "inst._@.Lib.Weil.Fock.Basic.21597318._hygCtx._hyg.3", "inst._@.Lib.Weil.Fock.Basic.21597318._hygCtx._hyg.6", "ε"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma norm_holomorphicCoord (y : ι → ℂ) : ‖holomorphicCoord ε y‖ = ‖y‖ ∧ ∀ i : ι,
  ‖holomorphicCoord ε y i‖ = ‖y i‖ := by sorry

omit [DecidableEq ι] in

lemma exists_norm_eval_le_exp (P : MvPolynomial ι ℂ) :
    ∃ (k : ℕ) (C : ℝ), ∀ l : ι → ℂ, ‖eval l P‖ ≤ |C| * Real.exp (k * ‖l‖) := by sorry

end New.Fock

end FockVacuum

namespace New.Fock

section FockAction

open MeasureTheory Matrix Complex ComplexOrder U

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def realCoordSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) :
    (realHeisenberg ε).OrthogonalSum (realHeisenberg ε₁) (realHeisenberg ε₂) realVac where
  equiv :=
    { (LinearEquiv.funCongrLeft ℂ ℂ e ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow
      ι₁ ι₂ (ℂ) (ℂ)).symm.toContinuousLinearEquiv with toFun x := (x.1 ⊕ᵥ x.2) ∘ e.symm }

  beta_equiv := by
    simp_all [← exp_add, ← e.sum_comp, funext_iff, dotProduct, signMatrix, realHeisenberg,
      mulVec_diagonal]
    grind
  vac_equiv := by
    simp [← exp_add, ← e.sum_comp, dotProduct, realVac]
    grind

@[simp]
lemma unitary_smul_eq_mulVec {ε : ι → ℤˣ} (g : USign ε) (x : ι → ℂ) : g • x = g.val.val *ᵥ x := by sorry

private lemma det_fromBlocks_mul_fromBlocks_eq_realMultiplier_mul {ε : ι → ℤˣ} (g h : USign ε)
    (T : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hT : ∀ x : Matrix ι ι ℂ, T x = posProj ε + (1 - posProj ε) * x) :
    (((T h).fromBlocks (1 - posProj ε) 0 (T ↑(g * h)⁻¹ * ((g * h : USign ε) : Matrix ι ι ℂ)))ᴴ *
        (posProj ε).fromBlocks (posProj ε - 1) 1 1 *
        fromBlocks 1 1 (-T h) (-T h + T ↑g⁻¹ * ((g * h : USign ε) : Matrix ι ι ℂ))).det =
      realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹ := by sorry

lemma realMultiplier_mul_integral_eq_one {ε : ι → ℤˣ} (g h : USign ε) :
    realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹ *
      ∫ x : ι → ℂ, ∫ y : ι → ℂ, realVac (h • x) * realVac ((g * h) • y) * (realHeisenberg ε).β x y *
        realVac (x + y) ∂normalizedVolume ι ∂normalizedVolume ι = 1 := by sorry

def realAction (ε : ι → ℤˣ) :
    (realHeisenberg ε).MultiplierAction (normalizedVolume ι) realVac (USign ε) where
  beta_smul := by simp [↓form_mulVec_mulVec, realHeisenberg]
  measurePreserving g := ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul g.1.det_ne_zero]⟩
  Δ := realMultiplier
  continuous_delta := by fun_prop [realMultiplier]
  Δ_one := by simp [realMultiplier]
  Δ_inv := by simp [↓principalMinor_coe_inv, realMultiplier]
  cocycle := realMultiplier_mul_integral_eq_one

end FockAction

section FockSpace

open Complex MvPolynomial Heisenberg IsVacuum Finset Int

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

abbrev fockSpace (ε : ι → ℤˣ) : Type _ := Model (realHeisenberg (ι := ι) ε)

abbrev realWeil : USign ε →* fockSpace ε →L[ℂ] fockSpace ε := weilRep (realAction ε)

abbrev realHeisenbergOp (x : ι → ℂ) : fockSpace ε →L[ℂ] fockSpace ε := heisenbergOp x

abbrev vacVector : fockSpace ε := vacElem

abbrev fockInner : fockSpace ε →L⋆[ℂ] fockSpace ε →L[ℂ] ℂ := modelInner

lemma differentiableAt_integral_smul_realHeisenbergOp (ε : ι → ℤˣ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (P : MvPolynomial ι ℂ)
    (f : E → ℂ × (ι → ℂ) → (ι → ℂ) × ℂ) {a : E}
    (hf_diff : ∀ y : ℂ × (ι → ℂ), Differentiable ℂ fun z : E ↦ f z y)
    (hf_cont : Continuous f.uncurry)
    (hf_base : ∀ y : ℂ × (ι → ℂ), f a y = (holomorphicCoord ε y.2, -(star y.2 ⬝ᵥ y.2) / 2))
    (hf_homog : ∀ (z : E) (r : ℝ) (y : ℂ × (ι → ℂ)),
      f z (r • y) = (r • (f z y).1, r ^ 2 • (f z y).2)) :
    DifferentiableAt ℂ
      (fun z : E ↦
        ∫ x : ι → ℂ, (eval (f z (1, x)).1 P * exp (f z (1, x)).2) •
          realHeisenbergOp x (vacVector : fockSpace ε) ∂normalizedVolume ι)
      a := by sorry

private lemma eval_heisenbergDeriv (v l : ι → ℂ) (P : MvPolynomial ι ℂ) :
    eval l (heisenbergDeriv ε v P) = star (holomorphicCoord ε v) ⬝ᵥ l * eval l P -
      ∑ i : ι, holomorphicCoord ε v i * eval l (pderiv i P) := by sorry

lemma exists_hasDerivAt_realHeisenbergOp {P : MvPolynomial ι ℂ} (v : ι → ℂ)
    (hP_mem : (fun x : ι → ℂ ↦ eval (holomorphicCoord ε x) P) * realVac ∈ modelSubmodule
      (realHeisenberg ε)) :
    ∃ h_mem : (fun x : ι → ℂ ↦ eval (holomorphicCoord ε x) (heisenbergDeriv ε v P)) * realVac ∈
        modelSubmodule (realHeisenberg ε),
      HasDerivAt
        (fun t : ℝ ↦
          realHeisenbergOp (t • v) ⟨(fun x : ι → ℂ ↦ P.eval (holomorphicCoord ε x)) * realVac,
            hP_mem⟩)
        (⟨(fun x : ι → ℂ ↦ (heisenbergDeriv ε v P).eval (holomorphicCoord ε x)) * realVac, h_mem⟩ :
          fockSpace ε)
        0 := by sorry

def polyVector (ε : ι → ℤˣ) : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
  LinearMap.codRestrict (modelSubmodule (realHeisenberg ε))
    (LinearMap.pi fun x ↦ (aeval (holomorphicCoord ε x)).toLinearMap.smulRight (realVac x))
    fun P ↦ by
      induction P using induction_on with
      | C c =>
        convert (c • vacVector).2
        ext
        simp
      | add => aesop
      | mul_X P i hP =>

        have h_deriv (c : ℂ) : (c / 2) • ((fun x : ι → ℂ ↦ eval (holomorphicCoord ε x)
            (heisenbergDeriv ε (holomorphicCoord ε (Pi.single i c)) P)) * realVac) ∈
              modelSubmodule (realHeisenberg ε) :=
          (modelSubmodule _).smul_mem _ (exists_hasDerivAt_realHeisenbergOp _ hP).1
        convert add_mem (h_deriv 1) (h_deriv I)
        ext
        simp_all [heisenbergDeriv, holomorphicCoord_eq, sum_eq_single i]
        split <;> simp_all [units_ne_iff_eq_neg, raiseOp, lowerOp] <;> grind [I_sq]

instance : Coe (MvPolynomial ι ℂ) (fockSpace ε) := ⟨polyVector ε⟩

@[simp]
lemma polyVector_apply (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    polyVector ε P x = eval (holomorphicCoord ε x) P * realVac x := by sorry

@[simp]
lemma polyVector_one : polyVector ε 1 = vacVector := by sorry

lemma hasDerivAt_realHeisenbergOp (v : ι → ℂ) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realHeisenbergOp (t • v) (polyVector ε P)) (heisenbergDeriv ε v P) 0 := by sorry

attribute [irreducible] polyVector

@[simp]
lemma polyVector_injective : (⇑(polyVector ε)).Injective := by sorry

end FockSpace

section FockTensor

open MeasureTheory Matrix Complex MvPolynomial Finset Heisenberg IsVacuum Sum OrthogonalSum Function
  Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

def realBoxProd : fockSpace ε₁ →L[ℂ] fockSpace ε₂ →L[ℂ] fockSpace ε := (realCoordSum he).tmul

private lemma _root_.MeasurableEquiv.curry_apply_eq {α β γ : Type*} [MeasurableSpace γ]
    (x : α × β → γ) (a : α) : MeasurableEquiv.curry α β γ x a = fun b : β ↦ x (a, b) := by sorry

omit [DecidableEq ι] [DecidableEq T] in

@[local simp]
lemma pi_normalizedVolume :
    Measure.pi (fun _ : T ↦ normalizedVolume ι) =
      (normalizedVolume (T × ι)).map (MeasurableEquiv.curry T ι ℂ) := by sorry

def piTensor :
    ContinuousMultilinearMap ℂ (fun _ : T ↦ fockSpace ε) (fockSpace fun p : T × ι ↦ ε p.2) :=

  MultilinearMap.mkContinuous
    (MultilinearMap.codRestrict
      (MultilinearMap.pi fun x : T × ι → ℂ ↦
        MultilinearMap.compLinearMap (MultilinearMap.mkPiAlgebra ℂ T ℂ) fun τ ↦
          (IsVacuum.valueAt (MeasurableEquiv.curry T ι ℂ x τ)).1)
      (IsVacuum.modelSubmodule (realHeisenberg fun p ↦ ε p.2)) fun v ↦ by

        refine ⟨(integrable_map_equiv ..).1
          (pi_normalizedVolume.subst (.fintype_prod fun τ ↦ (v τ).2.1)), ?_⟩
        simpa [realHeisenberg, signMatrix, dotProduct, mulVec_diagonal, sum_prod_type, realVac,
          ← integral_fintype_prod_eq_prod, prod_mul_distrib, ← exp_sum, ← sum_div,
          integral_map_equiv] using! fun _ ↦ congr(∏ τ, $((v τ).2.2 _)))
    1 fun v ↦ by
      simp [norm_eq_integral_norm, integral_map_equiv, ← integral_fintype_prod_eq_prod, ← norm_prod,
        MeasurableEquiv.curry_apply_eq]
      rfl

@[simp]
lemma piTensor_apply (x : T × ι → ℂ) : piTensor v x = ∏ τ : T, v τ (x ⟨τ, ·⟩) := by sorry

lemma piTensor_polyVector (P : T → MvPolynomial ι ℂ) :
    piTensor (fun τ : T ↦ polyVector ε (P τ)) = ∏ τ : T, rename (τ, ·) (P τ) := by sorry

lemma fockInner_piTensor (w : T → fockSpace ε) :
    fockInner (piTensor v) (piTensor w) = ∏ τ : T, fockInner (v τ) (w τ) := by sorry

abbrev blockMatrix : (T → Matrix ι ι ℂ) →+* Matrix (T × ι) (T × ι) ℂ :=
  (reindexRingEquiv ℂ (Equiv.prodComm ι T)).toRingHom.comp (blockDiagonalRingHom ι T ℂ)

lemma blockMatrix_preserves_signMatrix :
    (blockMatrix fun τ : T ↦ (u τ).val.val)ᴴ * signMatrix (fun p : T × ι ↦ ε p.2) *
        blockMatrix (fun τ : T ↦ (u τ).val.val) =
      signMatrix fun p : T × ι ↦ ε p.2 := by sorry

attribute [local simp] signMatrix in

@[simps! apply_coe_val]
def blockU : (T → USign ε) →* USign fun p : T × ι ↦ ε p.2 :=
  MonoidHom.mk'
    (fun u ↦ U.of IsHermitianInvolution.isUnit (blockMatrix fun τ ↦ u τ)
      (blockMatrix_preserves_signMatrix u))
    fun _ _ ↦ Subtype.ext (Units.ext (map_mul ..))

lemma realMultiplier_blockU : realMultiplier (blockU u) = ∏ τ : T, realMultiplier (u τ) := by sorry

lemma realWeil_piTensor :
    realWeil (blockU u) (piTensor v) = piTensor fun τ : T ↦ realWeil (u τ) (v τ) := by sorry

lemma realBoxProd_polyVector (P : MvPolynomial ι₁ ℂ) (Q : MvPolynomial ι₂ ℂ) :
    realBoxProd he (polyVector ε₁ P) (polyVector ε₂ Q) =
      ↑(rename (e ∘ inl) P * rename (e ∘ inr) Q) := by sorry

end FockTensor

end New.Fock

end
