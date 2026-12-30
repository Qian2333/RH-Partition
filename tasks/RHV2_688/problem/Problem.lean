import Lib.Analytic.Primes
import New.Spanning.RemainingTerms.Size
import New.UpperBound.Objects.LabelsAndIndexTypes

section BadShare

open Finset Fintype Real Polynomial minpoly Nat ComplexOrder AlgebraicClosure

attribute [local instance low] Fintype.ofFinite

open scoped Classical in

lemma New.card_not_isAllowedPolynomial_le (k : Type*) [Field k] [Finite k] (M : ℕ) [NeZero M]
    (r : ℕ) :
    #{c ∈ monicsOfDegree k r | ¬IsAllowedPolynomial M r c} ≤
      (1 + M + r) * Nat.card k ^ (r - 1) := by sorry

open scoped Classical in

lemma New.totient_le_mul_card_isPrimitivePolynomial (k : Type*) [Field k] [Finite k] {r : ℕ}
    (hr : r ≠ 0) :
    φ (Nat.card k ^ r - 1) ≤ r * #{c ∈ monicsOfDegree k r | IsPrimitivePolynomial r c} := by sorry

open scoped Classical in

lemma New.one_sub_le_card_allowed_mul (k : Type*) [Field k] [Finite k] {q M r : ℕ} [NeZero M]
    {ε : ℝ} (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q)
    (hε_ge : (1 + M + 2 * r) / q ≤ ε) :
    1 - ε ≤ #{c ∈ monicsOfDegree k r | IsAllowedPolynomial M r c} * ((1 - r / q) / q ^ r) := by sorry

open scoped Classical in

lemma New.card_not_primitive_mul_le (k : Type*) [Field k] [Finite k] {q r : ℕ}
    (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q) :
    #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} * ((1 - r / q) / q ^ r : ℝ) ≤
      exp (-(1 / (2 * r * (2 * (r * Real.log q) + 1)))) := by sorry

lemma New.prod_le_re_tupleIdem_coeff_one {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] {k : ι → Type*} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)] {q r : ℕ}
    (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r) (hrq : r < q)
    {c : ∀ w : ι, (k w)[X]} (hc : ∀ w : ι, IsLabel r (c w)) :
    ∏ _ : ι, ((1 - r / q) / q ^ r : ℝ) ≤ ((tupleIdem n c).coeff 1).re := by sorry

lemma New.re_coeff_one_sub_sum_tupleIdem_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι]
    {k : ι → Type*} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)] {q M r f : ℕ} [NeZero M]
    (ε L : ℝ) (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r) (hf : Fintype.card ι = f)
    (hr_one_lt : 1 < r) (hrq : r < q) (hε_le : ε ≤ 1) (hε_ge : (1 + M + 2 * r) / q ≤ ε)
    (hL : 2 * r * (2 * (r * Real.log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + exp (-L) := by sorry

end BadShare
