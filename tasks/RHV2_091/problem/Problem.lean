import Lib.General.NumberTheory.EmbeddingsAndDifferent

noncomputable section

section QuadField

open NumberField Complex Polynomial InfinitePlace Module IntermediateField AddChar

namespace New

instance (d : Nat.Primes) : Fact d.val.Prime := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by sorry

def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

def chowlaSelbergConst : ℝ :=
  Real.eulerMascheroniConstant - (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re
end Characters

lemma totient_mul_totient_le_finrank (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M]
    {x y : M} [NeZero d] [NumberField M] (h_cop : n.Coprime d) (hx : IsPrimitiveRoot x n)
    (hy : IsPrimitiveRoot y d) :
    d.totient * n.totient ≤ finrank ℚ M := by sorry

variable (d : ℕ)

class PrimeSevenModEight extends Fact d.Prime where

  mod_eight : d % 8 = 7

def QuadField : IntermediateField ℚ ℂ := ℚ⟮I * √d⟯

namespace QuadField

@[simps! coe]
def sqrtNegD : QuadField d := AdjoinSimple.gen ℚ (I * √d)

@[local simp]
lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := by sorry

lemma isIntegral_I_mul_sqrt : IsIntegral ℚ (I * (√d : ℂ)) := by sorry

instance : NumberField (QuadField d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [PrimeSevenModEight d] : Fact (d % 4 = 3) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "inst._@.Lib.General.NumberTheory.ImaginaryQuadraticField.2168653680._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [h : Fact (d % 4 = 3)]

instance : NeZero d := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma minpoly_I_mul_sqrt : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * (√d : ℂ)) := by sorry

lemma finrank_eq_two : finrank ℚ (QuadField d) = 2 := by sorry

instance : IsTotallyComplex (QuadField d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Unique (InfinitePlace (QuadField d)) where
  default := mk (val (QuadField d)).toRingHom

  uniq w := Fintype.card_le_one_iff.mp
    (by grind [finrank_eq_two_mul_card_infinitePlace, finrank_eq_two]) w _

def embOfSqrt (d : ℕ) {M : Type} [Field M] [CharZero M] {y : M} [h : Fact (d % 4 = 3)]
    (e : y ^ 2 = -d) : QuadField d →ₐ[ℚ] M :=
  (adjoin.powerBasis (isIntegral_I_mul_sqrt d)).lift y
    (by simp [minpoly_gen, ← minpoly_I_mul_sqrt, e])

open Subalgebra Int Algebra Ideal ZMod

def embOfPrimitiveRoot (d : ℕ) {M : Type} [Field M] [CharZero M] {x : M} [h : Fact (d % 4 = 3)]
    [Fact d.Prime] (hx : IsPrimitiveRoot x d) : QuadField d →ₐ[ℚ] M :=
  embOfSqrt d (y := gaussSum ((quadraticChar (ZMod d)).ringHomComp (castRingHom M)) (zmodChar d ((IsPrimitiveRoot.iff_def x d).mp hx).left)) (by sorry)

@[simp]
lemma four_dvd_d_add_one : 4 ∣ d + 1 := by sorry

instance : IsQuadraticExtension ℚ (QuadField d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsCMField (QuadField d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma coe_star_eq_conj (y : QuadField d) : ((star y : QuadField d) : ℂ) = starRingEnd ℂ (y : ℂ) := by sorry

@[simp]
lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d := by sorry

lemma abs_norm_eq_norm_sq (x : QuadField d) : |(Algebra.norm ℚ x : ℝ)| = ‖(x : ℂ)‖ ^ 2 := by sorry

lemma absNorm_span_eq_mul_star (y : 𝓞 (QuadField d)) :
    ((span {y}).absNorm : 𝓞 (QuadField d)) = y * star y := by sorry

def betaK : 𝓞 (QuadField d) where
  val := (1 + sqrtNegD d) / 2

  property := let _ := h; by sorry

@[simp]
lemma coe_betaK : (betaK d : QuadField d) = (1 + sqrtNegD d) / 2 := by sorry

@[simp]
lemma star_betaK : star (betaK d) = 1 - betaK d := by sorry

lemma betaK_mul_one_sub : betaK d * (1 - betaK d) = (((d + 1) / 4 : ℕ) : 𝓞 (QuadField d)) := by sorry

abbrev sqrtNegDInt : 𝓞 (QuadField d) := 2 * betaK d - 1

lemma sqrtNegDInt_sq : sqrtNegDInt d ^ 2 = -d := by sorry

lemma different_eq_span_and_adjoin_betaK [PrimeSevenModEight d] :
    differentIdeal ℤ (𝓞 (QuadField d)) = span {sqrtNegDInt d} ∧ ℤ[betaK d] = ⊤ := by sorry

end QuadField

end New

end QuadField

section PrimesInK

open NumberField Ideal Ideal.Quotient FiniteField legendreSym CharP ZMod Int

attribute [local instance] Quotient.field ZMod.algebra

namespace New

variable (F : Type*) [Field F] [NumberField F] (d p : ℕ) [hp : Fact p.Prime]

namespace FinPlace

lemma exists_natCast_mem : ∃ w : FinPlace F, (p : 𝓞 F) ∈ w.asIdeal := by sorry

variable {F p} (w : FinPlace F)

lemma charP_quotient (hw : (p : 𝓞 F) ∈ w.asIdeal) : CharP (𝓞 F ⧸ w.asIdeal) p := by sorry

protected lemma natCast_mem_iff_dvd (hw : (p : 𝓞 F) ∈ w.asIdeal) {n : ℕ} :
    (n : 𝓞 F) ∈ w.asIdeal ↔ p ∣ n := by sorry

lemma q_eq_pow_inertiaDeg (hw : (p : 𝓞 F) ∈ w.asIdeal) : w.q = p ^ w.asIdeal.inertiaDeg ℤ := by sorry

lemma inertiaDeg_dvd_iff_forall_pow_eq (hw : (p : 𝓞 F) ∈ w.asIdeal) (n : ℕ) :
    w.asIdeal.inertiaDeg ℤ ∣ n ↔
      ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x := by sorry

lemma exists_q_eq_pow (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    ∃ f : ℕ,
      w.q = p ^ f ∧
      ∀ n : ℕ,
        f ∣ n ↔
          ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x := by sorry

lemma mem_asIdeal_iff_of_span_eq {a : 𝓞 F} (h_span : span {a} = w.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w := by sorry

lemma mem_asIdeal_iff_of_span_eq_mul {w' : FinPlace F} {a : 𝓞 F}
    (h_span : span {a} = w.asIdeal * w'.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w ∨ u = w' := by sorry

end FinPlace

namespace QuadField

variable {d p} {R : Type*} [CommRing R] [CharP R p] [PrimeSevenModEight d]

lemma map_sqrtNegDInt_sq (φ : 𝓞 (QuadField d) →+* R) : φ (sqrtNegDInt d) ^ 2 = -d := by sorry

lemma chiK_two {d : ℕ} [PrimeSevenModEight d] : chiK d 2 = 1 := by sorry

lemma chiK_eq_pow_of_sq_eq_neg (hp_ne_two : p ≠ 2) {x : R} (hx : x ^ 2 = -d) :
    chiK d p = x ^ (p - 1) := by sorry

lemma eq_map_betaK_pow_iff (hp_ne_two : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (n : ℕ) (x : R) :
    x = φ (betaK d) ^ p ^ n ↔ 2 * x - 1 = chiK d p ^ n * φ (sqrtNegDInt d) := by sorry

end QuadField

variable [Fact d.Prime]

abbrev primeNorm : ℕ := if chiK d p = -1 then p ^ 2 else p

lemma chiK_cases (d p : ℕ) [hp : Fact p.Prime] [Fact d.Prime] :
    p = d ∧ chiK d p = 0 ∨ p ≠ d ∧ (chiK d p = 1 ∨ chiK d p = -1) := by sorry

lemma two_pow_dvd_or_of_pow_eq_one {q : ℤ} {o s : ℕ} (ho : 0 < o)
    (h_pow : (q : ZMod (2 ^ (s + 1))) ^ o = 1) : 2 ^ s ∣ (q - 1) * o ∨ 2 ^ s ∣ (q + 1) * o := by sorry

lemma two_pow_le_of_pow_eq_one {q : ℤ} (hq_one : 1 < q.natAbs) {o s : ℕ} (ho : 0 < o)
    (h_pow : (q : ZMod (2 ^ (s + 1))) ^ o = 1) : 2 ^ s ≤ (q.natAbs + 1) * o := by sorry

end New

end PrimesInK

section QuadFieldSplitting

open Ideal IsDedekindDomain HeightOneSpectrum Quotient
open scoped NumberField

namespace New.QuadField

variable {d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))

lemma q_eq_iff_chiK_ne_neg_one (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) [PrimeSevenModEight d] :
    w.q = p ↔ chiK d p ≠ -1 := by sorry

lemma span_eq_or_exists_span_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    (span {(p : 𝓞 (QuadField d))} = w.asIdeal ∧ w.q = p ^ 2) ∨
      ∃ J : FinPlace (QuadField d),
        span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal ∧ w.q = p ∧ J.q = p := by sorry

lemma prime_inert_or_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    ∃ J : FinPlace (QuadField d),
      (∀ u : FinPlace (QuadField d), (p : 𝓞 (QuadField d)) ∈ u.asIdeal ↔ u = w ∨ u = J) ∧
      (w = J ∧ w.q = p ^ 2 ∨
        w.q = p ∧ J.q = p ∧ span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal) := by sorry

end New.QuadField

end QuadFieldSplitting

end
