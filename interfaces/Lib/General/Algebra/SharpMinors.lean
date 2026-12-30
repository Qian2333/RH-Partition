import Lib.General.Algebra.FittingIdealsAndLengths

noncomputable section

namespace New.Selmer

open Matrix Module Submodule IsDiscreteValuationRing

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]

def maximalMinors (A : Matrix r k Λ) (a : Λ) : Set Λ :=
  Set.range fun f : k → r ⊕ k ↦ ((A.fromRows (a • 1)).submatrix f id).det

def matrixKernel (A : Matrix r k O) (B : Type*) [AddCommGroup B] [Module O B] :
    Submodule O (k → B) :=
  ⨅ i : r, LinearMap.ker (∑ j : k, A i j • LinearMap.proj j : (k → B) →ₗ[O] B)

def rowLattice (A : Matrix r k O) (a : O) : Submodule O (k → O) :=
  span O (Set.range (A.fromRows (a • (1 : Matrix k k O))).row)

lemma image_maximalMinors (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) :
    ev '' maximalMinors A a = maximalMinors (A.map ev) (ev a) := by sorry

omit [DecidableEq k] in

lemma mem_matrixKernel {A : Matrix r k O} {B : Type*} [AddCommGroup B] [Module O B] {w : k → B} :
    w ∈ matrixKernel A B ↔ ∀ i : r, ∑ j : k, A i j • w j = 0 := by sorry

lemma smul_mem_rowLattice (A : Matrix r k O) (a : O) (v : k → O) : a • v ∈ rowLattice A a := by sorry

lemma length_matrixKernel_eq_length_linearMap (A : Matrix r k O) (a : O) :
    length O (matrixKernel A (QuotSpan a)) =
      length O (((k → O) ⧸ rowLattice A a) →ₗ[O] QuotSpan a) := by sorry

variable [DVR O]

lemma length_linearMap_quotSpan_of_dvd {a d : O} (ha : a ≠ 0) (hd : d ∣ a) :
    length O (QuotSpan d →ₗ[O] QuotSpan a) = length O (QuotSpan d) := by sorry

lemma length_linearMap_quotSpan {Q : Type*} [AddCommGroup Q] [Module O Q] [Module.Finite O Q]
    {a : O} (ha : a ≠ 0) (h_kill : ∀ x : Q, a • x = 0) :
    length O (Q →ₗ[O] QuotSpan a) = length O Q := by sorry

omit [DVR O] in

lemma mem_span_row_mul_diagonal_mul_iff {U V : GL k O} {d v : k → O} :
    v ∈ span O (Set.range (U.val * diagonal d * V.val).row) ↔
      ∀ i : k, d i ∣ (v ᵥ* (V⁻¹).val) i := by sorry

lemma length_quotient_span_row (N : Matrix k k O) :
    length O ((k → O) ⧸ span O (Set.range N.row)) = addVal O N.det := by sorry

lemma exists_span_row_eq_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    ∃ N : Matrix k k O, span O (Set.range N.row) = rowLattice A a := by sorry

omit [DVR O] in

lemma dvd_det_of_forall_row_mem_span {m : Type*} {M : Matrix m k O} {N : Matrix k k O} {x : O}
    (h_minor : ∀ f : k → m, x ∣ (M.submatrix f id).det)
    (h_row : ∀ i : k, N.row i ∈ span O (Set.range M.row)) : x ∣ N.det := by sorry

lemma isLeast_length_quotient_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    IsLeast (addVal O '' maximalMinors A a) (length O ((k → O) ⧸ rowLattice A a)) := by sorry

theorem isLeast_length_matrixKernel (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' maximalMinors A a)
      (length O (matrixKernel (A.map ev) (QuotSpan (ev a)))) := by sorry

end New.Selmer

end
