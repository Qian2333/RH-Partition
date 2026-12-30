import Lib.Adelic.Adeles.Basic

theorem New.DiscreteSeries.zpow_sum_of_ne_zero {ι K : Type*} [Field K] {s : K} (hs : s ≠ 0)
    (t : Finset ι) (f : ι → ℤ) : s ^ ∑ i ∈ t, f i = ∏ i ∈ t, s ^ f i := by sorry

section InertResidue

open Nat NumberField New HasPrimitiveRoot5040 FiniteField Ideal Quotient selfAdjoint

lemma New.card_selfAdjoint {k : Type*} [Field k] [StarRing k] [Finite k] {i : k}
    (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k ∧ Nat.card (selfAdjoint k) % 4 = 3 := by sorry

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

lemma New.two_notMem_of_star_eq {β : 𝓞 E} (hβ : β + star β = 1) (h_even : 2 ∣ β * star β)
    (hw : star w = w) : 2 ∉ w.asIdeal := by sorry

lemma New.exists_sq_eq_q_of_star_eq {i β : 𝓞 E} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (hβ : β + star β = 1) (h_even : 2 ∣ β * star β) (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by sorry

end

lemma New.finite_prime_q_star_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : FinPlace E | w.q.Prime ∧ star w = w}.Finite := by sorry

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
  {w : FinPlace E}

lemma New.HasPrimitiveRoot5040.isSplit_of_two_mem (h_two : (2 : 𝓞 E) ∈ w.asIdeal) : w.IsSplit := by sorry

lemma New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by sorry

lemma New.isSplit_of_q_prime (hq_prime : w.q.Prime) : w.IsSplit := by sorry

end InertResidue

namespace New

open Polynomial FiniteField Nat Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

@[simp]
lemma pow_pred_eq_one_iff {x : K} {Q : ℕ} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x := by sorry

@[simp]
lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (Nat.card k - 1) = 1 := by sorry

lemma root_pow_card_pow_eq_self_iff {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {n : ℕ} : x ^ Nat.card k ^ n = x ↔ P.natDegree ∣ n := by sorry

lemma root_pow_card_pow_eq_iff_modEq {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {a b : ℕ} : x ^ Nat.card k ^ a = x ^ Nat.card k ^ b ↔ a ≡ b [MOD P.natDegree] := by sorry

lemma aroots_eq_frobenius_orbit {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    P.aroots K = Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (range P.natDegree) := by sorry

lemma aroots_pow_eq_frobenius_orbit {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {j : ℕ} :
    (P ^ j).aroots K = Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (range (P ^ j).natDegree) ∧
      x ^ Nat.card k ^ (P ^ j).natDegree = x := by sorry

lemma exists_pow_card_pow_eq_of_root {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {y : K} (hy : aeval y P = 0) : ∃ i < P.natDegree, x ^ Nat.card k ^ i = y := by sorry

end New

lemma New.sum_eq_add_sum_units {N : ℕ} [Fact N.Prime] {V : Type*} [AddCommMonoid V]
    (f : ZMod N → V) : ∑ c : ZMod N, f c = f 0 + ∑ c : (ZMod N)ˣ, f c.val := by sorry

