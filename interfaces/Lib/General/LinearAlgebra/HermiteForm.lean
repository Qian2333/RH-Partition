import Lib.Adelic.Witt.WittTheorem

section Hermite

open Matrix Finset ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

lemma transvectionGL_mem_intGL {i j : n} {a : A} (hij : i ≠ j) (ha : a ∈ R) :
    transvectionGL hij a ∈ intGL n R := by sorry

lemma isValuationPair_top [IsDomain A] [ValuationRing A] : IsValuationPair (⊤ : Subring A) := by sorry

lemma IsValuationPair.exists_row_op (hR : IsValuationPair R) {i₀ i : n} (hne : i₀ ≠ i)
    (y : Matrix n k A) (a : k) :
    ∃ W ∈ intGL n R,
      (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by sorry

lemma IsValuationPair.exists_clear_col (hR : IsValuationPair R) (y : Matrix n k A) (a : k)
    {i₀ : n} {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W ∈ intGL n R, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by sorry

variable [Fintype k]

lemma IsValuationPair.hermite (hR : IsValuationPair R) (ι : k ↪ n) (y : Matrix n k A)
    (wt : k → ℕ := 0) :
    ∃ᵉ (U ∈ intGL n R) (D : Matrix k k A),

      D.BlockTriangular wt ∧

      y = U.val.submatrix id ι * D ∧

      U⁻¹.val.submatrix ι id * y = D := by sorry

lemma IsValuationPair.exists_isPrimitiveMatrix_mul (hR : IsValuationPair R) [DecidableEq k]
    {X : Matrix n k A} (hX : HasLeftInv X) (wt : k → ℕ := 0) :
    ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by sorry

lemma IsValuationPair.exists_mul_clear_cols (hR : IsValuationPair R) (M : Matrix k n A)
    (ι : k ↪ n) :
    ∃ V ∈ intGL n R, ∀ᵉ (a : k) (j ∉ Set.range ι), (M * V.val) a j = 0 := by sorry

end New

end Hermite

section ValuedMatrix

open Valued WithZero

lemma New.v_matrix_mul_le {n F : Type*} [Field F] [Valued F ℤᵐ⁰] [Fintype n] {m l : Type*}
    {A : Matrix m n F} {B : Matrix n l F} {c d : ℤᵐ⁰} (hA : ∀ (a : m) (b : n), v (A a b) ≤ c)
    (hB : ∀ (a : n) (b : l), v (B a b) ≤ d) (a : m) (b : l) :
    v ((A * B) a b) ≤ c * d := by sorry

lemma New.mem_intGL_iff_det {n F : Type*} [Field F] [Valued F ℤᵐ⁰] [Fintype n] [DecidableEq n]
    {g : GL n F} :
    g ∈ intGL n 𝒪[F] ↔ (∀ a b : n, v (g a b) ≤ 1) ∧ v g.val.det = 1 := by sorry

end ValuedMatrix
