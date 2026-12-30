import Lib.Adelic.Witt.WittTheorem
import New.Appendix.DiscreteSeries.SteepParameters

noncomputable section

open Finset Matrix ComplexConjugate

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def formAdjoint (ε : n → ℤˣ) (η : m → ℤˣ) (A : Matrix n m ℂ) : Matrix m n ℂ :=
  signMatrix η * Aᴴ * signMatrix ε

def initCols {d : ℕ} (v : Matrix n (Fin (d + 1)) ℂ) : Matrix n (Fin d) ℂ :=
  v.submatrix id Fin.castSucc

structure IsPosition (ε : n → ℤˣ) (η : m → ℤˣ) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop where

  card_eq : Fintype.card n = Fintype.card m + 2 * d + 1

  independent : LinearIndependent ℂ v.col

  gram_eq_zero (a b : Fin (d + 1)) :
    a ≠ Fin.last d ∨ b ≠ Fin.last d → (vᴴ * signMatrix ε * v) a b = 0

  gram_last_eq_sign : (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = 1 ∨
    (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = -1

  isometry : i₀ᴴ * signMatrix ε * i₀ = signMatrix η

  orthogonal : i₀ᴴ * signMatrix ε * v = 0

def LowersFlag (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (Y : Matrix n n ℂ) (σ : ℂ) : Prop :=
  ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
    (∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N a b = 0) ∧
    Y * v = initCols v * N ∧
    ∑ a : Fin d, N a a.succ = σ

def InducesOn (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ) (Y : Matrix n n ℂ)
    (Y' : Matrix m m ℂ) : Prop :=
  ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C

structure IsStationary {ε : n → ℤˣ} {η : m → ℤˣ} (l : HCParam ε) (k : HCParam η) {L L' : ℕ}
    (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop extends IsPosition ε η d v i₀ where

  shift : intDiagonal l.lowestKType * initCols v = v.submatrix id Fin.succ

  adjoint_weight_mul_eq : formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ = intDiagonal
    k.lowestKType

  apply_inl (i : n) (x : X) : i₀ i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0

variable {ε : n → ℤˣ} {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

section Adjoint

lemma formAdjoint_mul {p : Type} [Fintype p] {κ : p → ℤˣ} [DecidableEq p] (A : Matrix n m ℂ)
    (A' : Matrix m p ℂ) : formAdjoint ε κ (A * A') = formAdjoint η κ A' * formAdjoint ε η A := by sorry

lemma formAdjoint_sub (A A' : Matrix n m ℂ) :
    formAdjoint ε η (A - A') = formAdjoint ε η A - formAdjoint ε η A' := by sorry

lemma formAdjoint_formAdjoint (A : Matrix n m ℂ) : formAdjoint η ε (formAdjoint ε η A) = A := by sorry

lemma trace_formAdjoint (Y : Matrix n n ℂ) : (formAdjoint ε ε Y).trace = conj Y.trace := by sorry

lemma formAdjoint_intDiagonal (w : n → ℤ) : formAdjoint ε ε (intDiagonal w) = intDiagonal w := by sorry

lemma formAdjoint_one : formAdjoint ε ε (1 : Matrix n n ℂ) = 1 := by sorry

lemma formAdjoint_val (g : USign ε) :
    formAdjoint ε ε ((g : GL n ℂ) : Matrix n n ℂ) = ((g⁻¹ : USign ε) : Matrix n n ℂ) := by sorry

lemma formAdjoint_sub_one (g : USign ε) :
    formAdjoint ε ε (((g : GL n ℂ) : Matrix n n ℂ) - 1) =
      ((g⁻¹ : USign ε) : Matrix n n ℂ) - 1 := by sorry

lemma isometry_of_formAdjoint_mul_self {A : Matrix n m ℂ} (hA : formAdjoint ε η A * A = 1) :
    Aᴴ * signMatrix ε * A = signMatrix η := by sorry

lemma formAdjoint_inclMatrix [Fintype X] [DecidableEq X] {τ : X → n} (hτ : ∀ x : X, ε (τ x) = 1) :
    formAdjoint ε 1 (inclMatrix ℂ τ) = (inclMatrix ℂ τ)ᴴ := by sorry

end Adjoint

namespace IsPosition

lemma formAdjoint_mul_self (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * i₀ = 1 := by sorry

lemma formAdjoint_mul_vec (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * v = 0 := by sorry

lemma vec_orthogonal (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * i₀ = 0 := by sorry

lemma initCols_orthogonal (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * i₀ = 0 := by sorry

lemma orthogonal_initCols (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * initCols v = 0 := by sorry

lemma initCols_isotropic (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * v = 0 := by sorry

lemma exists_mul_eq_zero_and_mul_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin (d + 1)) n ℂ, Z * i₀ = 0 ∧ Z * v = 1 := by sorry

lemma exists_mul_eq_zero_and_mul_initCols_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 := by sorry

lemma hasLeftInv (hP : IsPosition ε η d v i₀) : HasLeftInv (fromCols i₀ v) := by sorry

lemma exists_eq_of_orthogonal (hP : IsPosition ε η d v i₀) {p : Type} {M : Matrix n p ℂ}
    (hM : (initCols v)ᴴ * signMatrix ε * M = 0) :
    ∃ T : Matrix (m ⊕ Fin (d + 1)) p ℂ, M = fromCols i₀ v * T := by sorry

lemma trace_mul_eq_of_mul_initCols_eq_zero (hP : IsPosition ε η d v i₀) {M Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {N : Matrix (Fin d) (Fin (d + 1)) ℂ} (hN : Y * v = initCols v * N)
    (hY' : InducesOn d v i₀ Y Y') (h_ker : M * initCols v = 0)
    (h_range : (initCols v)ᴴ * signMatrix ε * M = 0) :
    (M * Y).trace = (formAdjoint ε η i₀ * M * i₀ * Y').trace := by sorry

lemma trace_mul_eq_trace_add_sum_of_inducesOn (hP : IsPosition ε η d v i₀) {μ Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {t : Fin d → Fin (d + 1)} {N N' : Matrix (Fin d) (Fin (d + 1)) ℂ}
    (hμ : formAdjoint ε ε μ = μ) (ht : μ * initCols v = v.submatrix id t)
    (hY' : InducesOn d v i₀ Y Y') (hN : Y * v = initCols v * N)
    (hN' : formAdjoint ε ε Y * v = initCols v * N') :
    (μ * Y).trace = (formAdjoint ε η i₀ * μ * i₀ * Y').trace + ∑ a : Fin d, N a (t a) +
      conj (∑ a : Fin d, N' a (t a)) := by sorry

lemma lowersFlag_unique (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {σ σ' : ℂ}
    (hσ : LowersFlag d v Y σ) (hσ' : LowersFlag d v Y σ') : σ = σ' := by sorry

end IsPosition

lemma LowersFlag.mul {g₁ g₂ : Matrix n n ℂ} {σ₁ σ₂ : ℂ} (h₁ : LowersFlag d v (g₁ - 1) σ₁)
    (h₂ : LowersFlag d v (g₂ - 1) σ₂) : LowersFlag d v (g₁ * g₂ - 1) (σ₁ + σ₂) := by sorry

variable {l : HCParam ε} {k : HCParam η} {L L' : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}

lemma IsStationary.pow_mulVec_col_zero (hP : IsStationary l k e e' d v i₀) (a : Fin (d + 1)) :
    intDiagonal l.lowestKType ^ a.val *ᵥ v.col 0 = v.col a := by sorry

lemma IsStationary.gram_pow_mulVec (hP : IsStationary l k e e' d v i₀) {a b : ℕ}
    (hab : a + b ≤ 2 * d) :
    star (intDiagonal l.lowestKType ^ a *ᵥ v.col 0) ⬝ᵥ
        signMatrix ε *ᵥ intDiagonal l.lowestKType ^ b *ᵥ v.col 0 =
      if a + b = 2 * d then (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) else 0 := by sorry

lemma IsPosition.trace_eq (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {Y' : Matrix m m ℂ}
    {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : Y.trace = Y'.trace := by sorry

lemma IsStationary.phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : l.phase k (Y, Y') = σ + conj σ' := by sorry

theorem IsStationary.trace_eq_and_phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') :
    Y.trace = Y'.trace ∧ l.phase k (Y, Y') = σ + conj σ' := by sorry

end New.DiscreteSeries

end
