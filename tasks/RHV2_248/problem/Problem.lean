import Lib.General.Geometry.GaloisCovers
import Lib.LocalGL.Shintani.CosetDescent

private lemma Matrix.vecMulVec_left_injective_of_ne_zero {m p R : Type*} [Field R] {v : p → R}
    (hv : v ≠ 0) : Function.Injective fun u : m → R ↦ Matrix.vecMulVec u v := by sorry

private lemma LinearMap.apply_one_eq_neg_charpoly_coeff_zero {R : Type*} [Field R]
    (g : Module.End R R) : g 1 = -(LinearMap.charpoly g).coeff 0 := by sorry

namespace New

section LabelCharacters

open Polynomial Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

lemma labelChar_X_sub_C (χ : MulChar k ℂ) :
    labelChar T (X - C (charName T χ).val : k[X]) = (detChar χ).rankPart 1 := by sorry

lemma splits_of_forall_root_pow_card_eq [IsAlgClosed K]
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) : c.Splits := by sorry

lemma IsLabel.exists_eq_prod_charName_of_splits (hc : IsLabel r c) (h_splits : c.Splits) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) := by sorry

lemma IsLabel.exists_eq_prod_charName_of_root_pow_card_eq (hc : IsLabel r c)
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) := by sorry

lemma rankPart_labelChar (hc : IsLabel r c) : (labelChar T c).rankPart r = labelChar T c := by sorry

lemma skew_greenTau_labelChar_eq_zero (hc : IsLabel r c) {d : ℕ} (hP : Irreducible P)
    (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
    skew d (greenTau T P) (labelChar T c) = 0 := by sorry

lemma rankInner_labelChar_mul_constOne (hc : IsLabel r c) (h_eval_one : c.eval 1 ≠ 0) (A : Hall k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by sorry

open scoped Classical in

lemma rankInner_labelChar (hc : IsLabel r c) (c' : k[X]) (hc' : IsLabel r c') :
    rankInner r (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by sorry

lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
    IsIrreducibleChar ((labelChar T c).evalGL (n := n)) := by sorry

lemma IsLabel.isChar_labelChar (hc : IsLabel r c) : IsChar ((labelChar T c).evalGL (n := n)) := by sorry

lemma lift_labelChar_self (hc : IsLabel r c) : Lift ℕ (labelChar T c) (labelChar T c) := by sorry

lemma skew_detChar_labelChar_eq_zero (hc : IsLabel r c) {χ : MulChar k ℂ}
    (h_not_root : c.eval (charName T χ : k) ≠ 0) :
    skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0 := by sorry

end LabelCharacters

section LabelIdempotents

open Matrix Finset Hall LinearMap Function Submodule MonoidAlgebra Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by sorry

lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by sorry

lemma hyperplaneSum_mul_labelIdem {c : Polynomial k} {χ : MulChar k ℂ}
    (hχ : ¬c.IsRoot (charName (faithfulChar k) χ)) {l : n → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem n c = 0 := by sorry

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

variable (n) in

noncomputable def tupleIdem : MonoidAlgebra ℂ ((i : ι) → GL n (k i)) :=
  piTensorElem fun w ↦ labelIdem n (c w)

lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) := by sorry

lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by sorry

lemma isCentralProj_sum_tupleIdem {s : Finset ((w : ι) → Polynomial (k w))} :
    IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) := by sorry

end LabelIdempotents

section LabelTwist

open Polynomial Hall Matrix Finset Finite Nat Function

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

noncomputable def scaleRootsEquiv : k[X] ≃* k[X] where
  toFun P := P.scaleRoots a
  invFun P := P.scaleRoots a⁻¹
  left_inv P := by simp [← scaleRoots_mul]
  right_inv P := by simp [← scaleRoots_mul]
  map_mul' P Q := mul_scaleRoots_of_noZeroDivisors P Q a

omit [Finite k] in

lemma IsLabel.scaleRoots (hc : IsLabel r c) : IsLabel r (c.scaleRoots a) := by sorry

lemma injOn_Iio_pow_card_pow_of_isPrimitiveRoot {ξ : K} {e l : ℕ} (a : ℕ)
    (h_nine : 9 ∣ Nat.card k - 1)
    (hξ : IsPrimitiveRoot ξ (Nat.card k ^ 3 ^ (e + 1) - 1)) (hl : Nat.Prime l) :
    (Set.Iio (3 ^ (e + 1))).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ Nat.card k ^ i := by sorry

lemma evalGL_labelChar_mul_det [Algebra k K]
    [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
    (labelChar T c).evalGL g * χ g.val.det =
      (labelChar T (c.scaleRoots (charName T χ))).evalGL g := by sorry

end LabelTwist

end New
