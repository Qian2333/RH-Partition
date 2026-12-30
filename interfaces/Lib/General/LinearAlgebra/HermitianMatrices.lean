import Lib.General.Analysis.GaussianIntegral
import Lib.General.Groups.CongruenceSubgroups

section PosSemidefDet

open Matrix ComplexOrder MatrixOrder Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

lemma New.norm_det_le_norm_det_of_posSemidef (hP : P.PosSemidef) (h_le : (Q - P).PosSemidef) :
    ‖P.det‖ ≤ ‖Q.det‖ := by sorry

lemma New.norm_det_sq_le_of_posSemidef {A B : Matrix ι ι ℂ} (h : (fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by sorry

lemma New.exists_lowerTriangular_conjTranspose_mul_mul_eq_one {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosDef) :
    ∃ Γ : Matrix (Fin m) (Fin m) ℂ, (∀ a b : Fin m, a < b → Γ a b = 0) ∧ Γᴴ * G * Γ = 1 := by sorry

end PosSemidefDet

section PrincipalMinors

open Matrix ComplexOrder ComplexConjugate MatrixOrder Fintype Norms.L2Operator CStarAlgebra

namespace New

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

noncomputable def principalMinor (y : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] : ℂ :=
  (toSquareBlockProp y p).det

variable {x b : Matrix n n ℂ} {p : n → Prop} [DecidablePred p] {ε : n → ℤˣ} (g : USign ε)

theorem norm_principalMinor_le_pow : ‖principalMinor x p‖ ≤ ‖x‖ ^ card {i // p i} := by sorry

attribute [local aesop 1%] congr

@[local simp low]
theorem principalMinor_eq_det :
    principalMinor x p = (1 - diagonal (fun i : n ↦ if p i then 1 else 0) * (1 - x)).det := by sorry

lemma principalMinor_fromBlocks {y : Matrix m m ℂ} {p : n ⊕ m → Prop} [DecidablePred p] :
    principalMinor (fromBlocks x 0 0 y) p =
      principalMinor x (fun i : n ↦ p (Sum.inl i)) *
        principalMinor y (fun j : m ↦ p (Sum.inr j)) := by sorry

@[simp]
theorem principalMinor_blockDiagonal (u : m → Matrix n n ℂ) (p : m × n → Prop) [DecidablePred p] :
    principalMinor ((blockDiagonal u).submatrix Prod.swap Prod.swap) p =
      ∏ τ : m, principalMinor (u τ) fun i : n ↦ p (τ, i) := by sorry

theorem jacobi_complementary_minor (hx : x.det ≠ 0) :
    principalMinor x⁻¹ p = principalMinor x (fun i : n ↦ ¬p i) / x.det := by sorry

@[fun_prop]
theorem continuous_principalMinor : Continuous fun y : Matrix n n ℂ ↦ principalMinor y p := by sorry

theorem principalMinor_of_forall (hp : ∀ i : n, p i) : principalMinor x p = x.det := by sorry

theorem DiscreteSeries.principalMinor_of_forall_not (hp : ∀ i : n, ¬p i) :
    principalMinor x p = 1 := by sorry

@[simp]
theorem principalMinor_one : principalMinor 1 p = 1 := by sorry

@[simp]
theorem principalMinor_transpose : principalMinor xᵀ p = principalMinor x p := by sorry

@[simp]
theorem principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p) := by sorry

theorem principalMinor_mul (h_zero : ∀ i j k : n, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
    principalMinor (x * b) p = principalMinor x p * principalMinor b p := by sorry

theorem principalMinor_submatrix (e : m ≃ n) :
    principalMinor (x.submatrix e e) (fun i : m ↦ p (e i)) = principalMinor x p := by sorry

theorem U.principalMinor_coe_inv : principalMinor ↑g⁻¹ p = conj (principalMinor g p) := by sorry

theorem U.principalMinor_compl :
    principalMinor g (fun i : n ↦ ¬p i) = g.val.val.det * conj (principalMinor g p) := by sorry

theorem norm_det_le_norm_pow : ‖x.det‖ ≤ ‖x‖ ^ card n := by sorry

end New

end PrincipalMinors

namespace New

section HermitianInvolution

open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (ε : n → ℤˣ)

class IsHermitianInvolution where

  isHermitian : J.IsHermitian

  mul_self : J * J = 1

instance : IsHermitianInvolution (signMatrix ε) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.LinearAlgebra.HermitianMatrices.2970540651._hygCtx._hyg.3", "inst._@.Lib.General.LinearAlgebra.HermitianMatrices.2970540651._hygCtx._hyg.6", "ε"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsHermitianInvolution (n := n) 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.LinearAlgebra.HermitianMatrices.3551233688._hygCtx._hyg.3", "inst._@.Lib.General.LinearAlgebra.HermitianMatrices.3551233688._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem IsHermitianInvolution.det_ne_zero [IsHermitianInvolution J] : J.det ≠ 0 := by sorry

noncomputable def skewOfReal : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun y := of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

noncomputable def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ where
  toFun x := of fun a b ↦ ((x a b).re + (x a b).im) / if a = b then 1 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

end HermitianInvolution

section UnitaryNorm

open Matrix CStarRing Norms.L2Operator IsHermitianInvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [IsHermitianInvolution (n := n) J] (g : U J)

theorem IsHermitianInvolution.isUnit : IsUnit J := by sorry

theorem IsHermitianInvolution.mem_unitary : J ∈ unitary (Matrix n n ℂ) := by sorry

@[simp]
theorem U.norm_det : ‖g.val.val.det‖ = 1 := by sorry

theorem U.norm_inv : ‖g⁻¹.val.val‖ = ‖g.val.val‖ := by sorry

theorem U.one_le_norm [Nonempty n] : 1 ≤ ‖g.val.val‖ := by sorry

end UnitaryNorm

end New
