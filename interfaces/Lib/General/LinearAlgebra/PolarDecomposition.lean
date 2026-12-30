import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.Weil.Construction.WeilData

section GramSchmidt

open Matrix InnerProductSpace

lemma New.exists_orthonormal_mul {n k α : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [LinearOrder α] (wt : k → α) {X : Matrix n k ℂ} (hX : HasLeftInv X) :
    ∃ b : GL k ℂ, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by sorry

end GramSchmidt

namespace New

variable {E I : Type} [Field E] [CMType E] [WeilData E] (w : I → E) [Fintype I]

noncomputable def finiteImage : (I → E) →ₗ[E] I → 𝔸f E :=
  ((WeilData.α (E := E))⁻¹.val • Algebra.linearMap E (𝔸f E)).compLeft I

structure IsTightFrame (m : I → ℕ) (M : ℕ) : Prop where

  finiteImage_mem : ∀ i : I, finiteImage w i ∈ Ô E

  sum_mul_conj : ∀ σ τ : NumberField.InfinitePlace E,
    ∑ i : I, m i * (Φ σ (w i) * starRingEnd ℂ (Φ τ (w i))) = if σ = τ then (M : ℂ) else 0

lemma IsTightFrame.repeat_vectors {m : I → ℕ} {M : ℕ} (hw : IsTightFrame w m M) :
    IsTightFrame (fun x : Σ i : I, Fin (m i) ↦ w x.1) 1 M := by sorry

end New

section PolarDecomposition

open New Matrix Norms.L2Operator ComplexOrder MatrixOrder CFC IsHermitianInvolution U

variable {n : Type _} [Fintype n] [DecidableEq n]

theorem New.exists_polar {ε : n → ℤˣ} (g : USign ε) :
    ∃ (k : maxCompactU ε) (z : USign ε), z.val.val.PosDef ∧ g = k * z ∧ z ∈ Set.range expU := by sorry

theorem Matrix.IsAccretive.setOf_mem_nhds {z : Matrix n n ℂ} (hz : z.IsAccretive) :
    {y : Matrix n n ℂ | y.IsAccretive} ∈ nhds z := by sorry

@[simp]
theorem Matrix.IsAccretive.weightMinors_ne_zero {z : Matrix n n ℂ} (hz : z.IsAccretive)
    (w : n → ℤ) : weightMinors w z ≠ 0 := by sorry

@[simp]
lemma Matrix.IsAccretive.conjTranspose_mul_mul {z k : Matrix n n ℂ} (hz : z.IsAccretive)
    (hk : k.det ≠ 0) : (kᴴ * z * k).IsAccretive := by sorry

theorem Matrix.IsAccretive.det_ne_zero_and_inv_mul {z k : Matrix n n ℂ}
    (h_accr : (k⁻¹ * z).IsAccretive) : z.det ≠ 0 ∧ (z⁻¹ * k).IsAccretive := by sorry

@[simp]
theorem New.isAccretive_blockDiagPart_inv_mul {ε : n → ℤˣ} (g : USign ε) :
    (blockDiagPart ε g).det ≠ 0 ∧ ((blockDiagPart ε g)⁻¹ * g).IsAccretive := by sorry

end PolarDecomposition

section HermitianRepresentsOne

open Matrix ComplexOrder

lemma New.exists_mem_dotProduct_mulVec_eq_one {m : Type*} [Fintype m] {β : Matrix m m ℂ}
    (hβ : β.IsHermitian) (S : Submodule ℂ (m → ℂ)) (hS : ¬∀ v ∈ S, star v ⬝ᵥ β *ᵥ v ≤ 0) :
    ∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1 := by sorry

end HermitianRepresentsOne
