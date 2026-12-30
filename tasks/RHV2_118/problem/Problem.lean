import Lib.General.LinearAlgebra.MatricesNearIdentity

noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int New.HCParam

namespace New.DiscreteSeries

open MatrixOrder in

lemma exists_unitary_mul_posSemidef {X : Type} [Fintype X] [DecidableEq X] {a : Matrix X X ℂ}
    (ha : IsUnit a) :
    ∃ k ∈ unitaryGroup X ℂ, ∃ z : Matrix X X ℂ, z.PosSemidef ∧ a = k * z := by sorry

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} (l : HCParam ε) {η : m → ℤˣ} (k : HCParam η)
  (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S → ℂ)

def _root_.New.HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) : ℂ :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

structure IsSteep : Prop where

  sign_inl (x : X) : ε (e (Sum.inl x)) = 1

  sign_inr (i : Fin M) : ε (e (Sum.inr i)) = (-1) ^ (i : ℕ)

  weight_eq_zero (x : X) : l.lowestKType (e (Sum.inl x)) = 0

  weight_strictAnti : StrictAnti fun i : Fin M ↦ l.lowestKType (e (Sum.inr i))

  weight_mem (i : Fin M) : (l.lowestKType (e (Sum.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

abbrev subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

def _root_.New.HCParam.laplaceIntegrand (s : S) : ℂ :=
  l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

structure IsLaplaceDatum : Prop extends IsSteep l B e where

  phase_eq (s : S) : l.phase k (subOnePair j s) = φ s

  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace

  phase_mul (s t : S) : φ (s * t) = φ s + φ t

  re_phase_eq_zero (s : S) : (φ s).re = 0

  sign_weight_right (x : X) : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0

  weight_nonneg_and_le (i i' : m) : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)

  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
    subOnePair j s =
      (inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ,
        inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

end New.DiscreteSeries

end Localization

end
