import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.General.LinearAlgebra.MinorProducts

namespace New

section MaximalCompact

open Matrix MeasureTheory Measure DiscreteSeries NormedSpace Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

theorem DiscreteSeries.mem_blockDiagAlg_iff_commute {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ Commute (signMatrix ε) x := by sorry

theorem DiscreteSeries.diagonal_mem_blockDiagAlg (d : n → ℂ) : diagonal d ∈ blockDiagAlg ε := by sorry

theorem blockDiagPart_eq (x : Matrix n n ℂ) :
    blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix ε) := by sorry

@[local simp]
theorem mem_blockDiagAlg {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ ∀ i j : n, ε i ≠ ε j → x i j = 0 := by sorry

@[simp]
theorem mem_blockDiagAlg_one {x : Matrix n n ℂ} : x ∈ blockDiagAlg 1 := by sorry

theorem blockDiagPart_mem (x : Matrix n n ℂ) : blockDiagPart ε x ∈ blockDiagAlg ε := by sorry

theorem U.inv_coe_eq_mul_conjTranspose_mul (g : USign ε) :
    (g : Matrix n n ℂ)⁻¹ = signMatrix ε * (g : Matrix n n ℂ)ᴴ * signMatrix ε := by sorry

theorem maxCompactU.coe_inv (k : maxCompactU ε) :
    (k : Matrix n n ℂ)⁻¹ = (k : Matrix n n ℂ)ᴴ := by sorry

theorem conjTranspose_mul_self_eq_one_iff_commute {J A : Matrix n n ℂ} (h_invol : J * J = 1)
    (h_form : Aᴴ * J * A = J) : Aᴴ * A = 1 ↔ Commute J A := by sorry

theorem mem_maxCompactU {g : U (signMatrix ε)} :
    g ∈ maxCompactU ε ↔ (g : Matrix n n ℂ) ∈ blockDiagAlg ε := by sorry

theorem fderiv_eq_on_blockDiagAlg {Φ : Matrix n n ℂ → ℂ} {D : Matrix n n ℂ →L[ℂ] ℂ}
    (hΦ : HasFDerivAt Φ D 1) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (h_deriv : ∀ Y : unitaryLie (signMatrix ε),
      (∀ t : ℝ, expU (t • Y) ∈ maxCompactU ε) →
      deriv (fun t : ℝ ↦ Φ (exp (t • Y.val))) (0 : ℝ) = φ Y.val)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) :
    D x = φ x := by sorry

noncomputable abbrev diagTorusK (t : n → Circle) : maxCompactU ε :=
  (⟨diagTorus ε t, mem_maxCompactU.mpr (diagonal_mem_blockDiagAlg _)⟩ : maxCompactU ε)

@[fun_prop]
theorem continuous_diagTorus : Continuous (diagTorus ε) := by sorry

instance : IsProbabilityMeasure (haarK ε) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors.2633657601._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors.2633657601._hygCtx._hyg.6", "ε"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance IsHaarMeasure, IsMulRightInvariant for haarK

@[simp]
theorem blockDiagPart_of_mem {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) :
    blockDiagPart ε x = x := by sorry

@[simp]
theorem blockDiagPart_mul_left {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (x * y) = x * blockDiagPart ε y := by sorry

@[simp]
theorem blockDiagPart_mul_right {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (y * x) = blockDiagPart ε y * x := by sorry

@[simp]
theorem blockDiagPart_mul {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (x * y) = x * blockDiagPart ε y ∧
    blockDiagPart ε (y * x) = blockDiagPart ε y * x := by sorry

@[simp]
theorem blockDiagAlg.inv_mem {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) :
    x⁻¹ ∈ blockDiagAlg ε := by sorry

end MaximalCompact

section MinorEquivariance

open Matrix Finset DiscreteSeries Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o w : n → ℤ}

attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

theorem IsHolOfWeight.sum {Φ : Type} [Fintype Φ] {u : Φ → n → ℤ} {ι : Type*} {T : Finset ι}
    {f : ι → (Φ → USign ε) → ℂ} (c : ι → ℂ)
    (hf : ∀ i : ι, IsHolOfWeight ε o u (f i)) :
    IsHolOfWeight ε o u fun g : Φ → USign ε ↦ ∑ i ∈ T, c i * f i g := by sorry

theorem IsHolOfWeight.mul {Φ : Type} [Fintype Φ] {u v : Φ → n → ℤ} {F G : (Φ → USign ε) → ℂ}
    (ho : o.Injective) (hF : IsHolOfWeight ε o u F) (hG : IsHolOfWeight ε o v G) :
    IsHolOfWeight ε o (u + v) (F * G) := by sorry

theorem IsKDominant.weightMinors_mul_borel (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix o b) :
    weightMinors w (x * b) = weightMinors w x * diagChar w b := by sorry

lemma IsKDominant.weightMinors_oppBorel_mul (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix (-o) b) :
    weightMinors w (b * x) = diagChar w b * weightMinors w x := by sorry

end MinorEquivariance

end New
