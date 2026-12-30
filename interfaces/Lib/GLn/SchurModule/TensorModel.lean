import Lib.GLn.SchurModule.SchurMatrix
import Lib.General.LinearAlgebra.MinorProducts

noncomputable section

open MvPolynomial Finset Matrix Fintype Function New «GL»

namespace New

section Tensors

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

abbrev IncreasingMap (N h : ℕ) : Type := {f : Fin h → Fin N // StrictMono f}

lemma det_mul_eq_sum_increasing {N h : ℕ}
    (A : Matrix (Fin h) (Fin N) R) (B : Matrix (Fin N) (Fin h) R) :
    (A * B).det =
      ∑ I : IncreasingMap N h, (A.submatrix id I.val).det * (B.submatrix I.val id).det := by sorry

lemma det_sum_smul_X (τ : Φ) {h : ℕ} (c : Matrix (Fin h) (n τ) R) :
    (of fun s t : Fin h ↦ ∑ a : n τ, c s a • X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ))).det =
      ∑ I : IncreasingMap (rankAt n τ) h, (c.submatrix id ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by sorry

variable (n κ) in

abbrev ColumnFilling : Type :=
  ∀ (τ : Φ) (h : Fin (rankAt n τ)), Fin (κ τ h) → IncreasingMap (rankAt n τ) h

def fillingRows (T : ColumnFilling n κ) (τ : Φ) : Tableau (n τ) (rankAt n τ) (κ τ) :=
  fun (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) ↦ (rowEquivFin n τ).symm ((T τ h j).1 s)

variable [Fintype Φ]

variable (R) in

def fillingPoly (T : ColumnFilling n κ) : MatrixPoly (Σ τ : Φ, n τ) R :=
  ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (fillingRows T τ)

variable (κ) in

def minorsMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    Matrix (ColumnFilling n κ) (ColumnFilling n κ) R :=
  of fun T T' : ColumnFilling n κ ↦ ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
    ((z τ).submatrix (fillingRows T τ h j) (fillingRows T' τ h j)).det

end Tensors

section Action

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ]

lemma minorsMatrix_transpose (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    minorsMatrix κ (fun τ : Φ ↦ (z τ)ᵀ) = (minorsMatrix κ z)ᵀ := by sorry

variable [DecidableEq Φ]

omit [DecidableEq Φ] [Fintype Φ] in

lemma rowSubst_minor_comp_sigmaMk (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (J : Fin h → n τ) :
    rowSubst z (minor R (Sigma.mk τ ∘ J)) = ∑ I : IncreasingMap (rankAt n τ) h,
      ((z τ).submatrix J ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by sorry

lemma rowSubst_prod_tableauPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (U : ∀ τ : Φ, Tableau (n τ) (rankAt n τ) (κ τ)) :
    rowSubst z (∏ τ : Φ, tableauPoly R (Sigma.mk τ) (U τ)) =
      ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((z τ).submatrix (U τ h j) (fillingRows T τ h j)).det) • fillingPoly R T := by sorry

lemma rowSubst_fillingPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (T : ColumnFilling n κ) :
    rowSubst z (fillingPoly R T) =
      ∑ T' : ColumnFilling n κ, minorsMatrix κ z T T' • fillingPoly R T' := by sorry

end Action

section Embedding

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

variable (n κ) in

def fillingMatrix : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℤ :=
  of fun T : ColumnFilling n κ ↦ invFun (nablaCombination (R := ℤ) κ) (fillingPoly ℤ T)

variable (R n κ) in

abbrev fillingMatrixOver : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) R :=
  (fillingMatrix n κ).map (Int.cast : ℤ → R)

lemma fillingMatrixOver_int : fillingMatrixOver ℤ n κ = fillingMatrix n κ := by sorry

lemma nablaCombination_fillingMatrixOver (T : ColumnFilling n κ) :
    nablaCombination κ (fillingMatrixOver R n κ T : WeylIndexFamily n κ → R) = fillingPoly R T := by sorry

lemma fillingMatrixOver_mulVec_weylEval (y : (Σ τ : Φ, n τ) × ℕ → R) (T : ColumnFilling n κ) :
    (fillingMatrixOver R n κ *ᵥ weylEval n κ y) T = eval y (fillingPoly R T) := by sorry

lemma nablaCombination_transpose_mulVec (v : ColumnFilling n κ → R) :
    nablaCombination κ ((fillingMatrixOver R n κ)ᵀ *ᵥ v) =
      ∑ T : ColumnFilling n κ, v T • fillingPoly R T := by sorry

lemma nablaCombination_schur_row (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (i : WeylIndexFamily n κ) :
    nablaCombination κ (schur κ z i) = rowSubst z (nablaBasis R n κ i) := by sorry

lemma fillingMatrixOver_mul_schur (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    fillingMatrixOver R n κ * schur κ z = minorsMatrix κ z * fillingMatrixOver R n κ := by sorry

variable (R n κ) in

lemma span_fillingPoly :
    Submodule.span R (Set.range fun T : ColumnFilling n κ ↦ fillingPoly R T) =
      nablaFamily R n κ := by sorry

lemma exists_fillingMatrix_leftInverse :
    ∃ Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ, Q * fillingMatrix n κ = 1 := by sorry

variable (n κ) in

lemma range_fillingMatrixOver_eq_span (K : Type) [Field K] [Infinite K] :
    LinearMap.range (fillingMatrixOver K n κ).mulVecLin =
      Submodule.span K (Set.range fun (y : (Σ τ : Φ, n τ) × ℕ → K) (T : ColumnFilling n κ) ↦
        eval y (fillingPoly K T)) := by sorry

lemma exists_fillingMatrix_mulVec_eq_iff_mem_span (v : ColumnFilling n κ → ℤ) :
    (∃ ξ : WeylIndexFamily n κ → ℤ, fillingMatrix n κ *ᵥ ξ = v) ↔
      (fun T : ColumnFilling n κ ↦ (v T : ℚ)) ∈
        Submodule.span ℚ (Set.range fun (y : (Σ τ : Φ, n τ) × ℕ → ℚ) (T : ColumnFilling n κ) ↦
          eval y (fillingPoly ℚ T)) := by sorry

end Embedding

end New
