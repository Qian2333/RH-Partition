import Lib.General.Groups.BesselGroups

namespace New

open Matrix Finset

attribute [local instance] Prop.linearOrder

section Field

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {g h : GL n F}

lemma prop_lt_iff_not_and {p q : Prop} : p < q ↔ ¬p ∧ q := by sorry

lemma mem_parabolic_iff_blockTriangular {α : Type} [LinearOrder α] {lev : n → α} :
    g ∈ parabolic lev ↔ (g : Matrix n n F).BlockTriangular lev := by sorry

lemma mem_parabolic_ne : g ∈ parabolic (· ≠ i) ↔ ∀ j ≠ i, g j i = 0 := by sorry

lemma mem_parabolic_eq : g ∈ parabolic (· = i) ↔ ∀ j ≠ i, g i j = 0 := by sorry

omit [Fintype n] in

lemma exists_eq_smul_single_iff {z : n → F} :
    (∃ c : F, z = c • Pi.single i 1) ↔ ∀ j ≠ i, z j = 0 := by sorry

lemma inv_mul_mem_parabolic_ne :
    g⁻¹ * h ∈ parabolic (· ≠ i) ↔
      ∃ c : F, (h : Matrix n n F).col i = c • (g : Matrix n n F).col i := by sorry

lemma mul_inv_mem_parabolic_eq :
    h * g⁻¹ ∈ parabolic (· = i) ↔
      ∃ c : F, (h : Matrix n n F).row i = c • (g : Matrix n n F).row i := by sorry

lemma diag_ne_zero_of_col (hg : ∀ j ≠ i, g j i = 0) : g i i ≠ 0 := by sorry

lemma diag_ne_zero_of_row (hg : ∀ j ≠ i, g i j = 0) : g i i ≠ 0 := by sorry

lemma det_updateCol_one (j : n) (z : n → F) : (updateCol 1 j z).det = z j := by sorry

lemma det_updateRow_one (j : n) (z : n → F) : (updateRow 1 j z).det = z j := by sorry

lemma exists_col_eq (i : n) {z : n → F} (hz : z ≠ 0) :
    ∃ g : GL n F, (g : Matrix n n F).col i = z := by sorry

lemma card_fiber_mul_card {A B : Type} [AddGroup A] [Fintype A] [AddGroup B] [Fintype B]
    [DecidableEq B] (φ : A →+ B) (hφ : Function.Surjective φ) (b : B) :
    #{a : A | φ a = b} * Fintype.card B = Fintype.card A := by sorry

variable [Fintype F] [DecidableEq F]

lemma card_forms_missing_line (i : n) :
    #{ξ : n → F | ξ i = 1} * Fintype.card F = Fintype.card F ^ Fintype.card n := by sorry

lemma card_forms_taking_one_at_two_vectors_mul_sq {z : n → F} {j : n} (hj : j ≠ i) (hz : z j ≠ 0) :
    #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} * Fintype.card F ^ 2 = Fintype.card F ^ Fintype.card n := by sorry

lemma card_line (i : n) : #{z : n → F | ∀ j ≠ i, z j = 0} = Fintype.card F := by sorry

lemma sum_forms_sum_eq_sum_card_smul {W : Type} [AddCommMonoid W] (i : n) (f : (n → F) → W) :
    ∑ ξ : n → F with ξ i = 1, ∑ z : n → F with ξ ⬝ᵥ z = 1, f z =
      ∑ z : n → F, #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} • f z := by sorry

lemma card_forms_eq_zero_of_ne_single {z : n → F} (hz : ∀ j ≠ i, z j = 0)
    (h_ne : z ≠ Pi.single i 1) : #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} = 0 := by sorry

lemma sum_ne_zero_eq_smul_add_sum_compl_line {W : Type} [AddCommGroup W] [Module ℂ W]
    {f : (n → F) → W} {y : W} (hf : ∀ z : n → F, z ≠ 0 → (∀ j ≠ i, z j = 0) → f z = y) :
    ∑ z : n → F with z ≠ 0, f z =
      ((Fintype.card F : ℂ) - 1) • y +
        ∑ z ∈ ({z : n → F | ∀ j ≠ i, z j = 0} : Finset (n → F))ᶜ, f z := by sorry

lemma sum_sum_dotProduct_eq_one_eq_smul {W : Type} [AddCommGroup W] [Module ℂ W] {f : (n → F) → W}
    {y : W} (hf : ∀ z : n → F, z ≠ 0 → (∀ j ≠ i, z j = 0) → f z = y) :
    ∑ ξ : n → F with ξ i = 1, ∑ z : n → F with ξ ⬝ᵥ z = 1, f z =
      (Fintype.card F : ℂ) ^ (Fintype.card n - 2 : ℤ) • (y + ∑ z : n → F with z ≠ 0, f z) := by sorry

end Field

section Shape

open Polynomial

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {M N : Matrix n n F}

structure KeepsLine (i : n) (M : Matrix n n F) : Prop where

  col_eq_zero : ∀ j ≠ i, M j i = 0

  block_det_ne_zero : (M.toSquareBlockProp (· ≠ i)).det ≠ 0

lemma KeepsLine.mul_apply_self (hN : KeepsLine i N) : (M * N) i i = M i i * N i i := by sorry

lemma KeepsLine.mul (hM : KeepsLine i M) (hN : KeepsLine i N) : KeepsLine i (M * N) := by sorry

lemma det_eq_mul_det_block {R : Type} [CommRing R] {M : Matrix n n R} (hM : ∀ j ≠ i, M j i = 0) :
    M.det = M i i * (M.toSquareBlockProp (· ≠ i)).det := by sorry

lemma keepsLine_of_mem_parabolic {g : GL n F} (hg : g ∈ parabolic (· ≠ i)) :
    KeepsLine i (g : Matrix n n F) := by sorry

lemma KeepsLine.rootMultiplicity_charpoly (hM : KeepsLine i M) (h_zero : M i i = 0) :
    M.charpoly.rootMultiplicity 0 = 1 := by sorry

end Shape

end New
