import New.Derivatives.Vacuum.IntegralVacuum
import New.Reduction.Zeros.PrimeError

noncomputable section

open NumberField Set
open Real (exp log)

def New.Parameters.constantBound (P : Parameters) : ℝ :=
  P.vacuumBoundConst + (2 * P.d + 6) + (P.q₀ + |chowlaSelbergConst P.d| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)

def New.Parameters.IsSparse (P : Parameters) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
    let φ : P.Φ s →* (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ := P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ)
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      (φ (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧ (φ (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j

def New.Parameters.logLevelMin (P : Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / Core.numInfPlaces (P.E s)) +
    (m - 1) * log (M * rootDiscr (P.E s) / (2 * Real.pi)) - 15 / 2 * logB

structure New.Data (P : Parameters) where

  natX : ℕ

  natX₁ : ℕ

  natB : ℕ

  logX : ℝ

  logX₁ : ℝ

  logB : ℝ

  exp_logX : exp logX = natX

  exp_logX₁ : exp logX₁ = natX₁

  exp_logB : exp logB = natB

  constantBound_le : 1e12 * P.constantBound ≤ log logB

  mul_log_logB_le_logX : 100 * log logB ≤ logX

  logX_le_logX₁ : 1e6 * logX ≤ logX₁

  logX₁_le_logB : 1e6 * logX₁ ≤ logB

  log_logX₁_le_log_logB : 6 * log logX₁ ≤ log logB

  m : ℕ

  r : ℕ

  towerExp : ℕ

  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))

  r_mem : (r : ℝ) ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))

  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22

  exists_r_eq_three_pow : ∃ e : ℕ, r = 3 ^ (e + 1)

  towerExp_le : towerExp ≤ 32 * logX

  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB

  bPlaces : Finset (P.Φ towerExp)

  placeClass_of_mem_bPlaces : ∀ σ ∈ bPlaces,
    P.placeClass (P.q₀.dvd_mul_right (towerDeg towerExp)) σ = -1

  towerDeg_le_card_bPlaces_mul : towerDeg towerExp ≤ bPlaces.card * logB

  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces

  weight : P.Φ towerExp → ℕ

  weight_eq (τ : P.Φ towerExp) : weight τ = if τ ∈ bPlaces then natB else natX * natB / natX₁

  levelPrime : Fin 2 → ℕ

  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime

  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]

  levelPrime_injective : levelPrime.Injective

  levelPrime_mem (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)

  piMBar : 𝓞 P.K

  piMBar_mul_star : piMBar * star piMBar = levelPrime 0 * levelPrime 1

  N : ℕ

  N_prime : N.Prime

  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]

  log_N_mem : log N ∈ Icc (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB)
    (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB + √logB)

  piN : 𝓞 (P.E towerExp)

  piN_mul_star : piN * star piN = N

namespace New.Data

variable {P : Parameters} (D : Data P)

abbrev x : ℝ := exp D.logX

abbrev x₁ : ℝ := exp D.logX₁

abbrev b : ℝ := exp D.logB

@[reducible] def E : Type := P.E D.towerExp deriving NumberField, CharZero, IsCMField

protected abbrev Φ : Type := InfinitePlace D.E

abbrev q₁ : ℕ := P.q₁ D.towerExp

abbrev f : ℕ := Core.numInfPlaces D.E

protected abbrev cyclotomicConductor : ℕ := D.q₁ * P.d

abbrev rootDisc : ℝ := rootDiscr D.E

def k : ℕ := D.r + 1 - D.m

def t : ℕ := 5 * D.r

def halfGap : ℕ := D.r ^ 8

def gap : ℕ := 2 * D.halfGap

def reducedHalfGap : ℕ := D.halfGap - (D.t + 1) / 2

def a : ℕ := D.natX * D.natB

def offWeight : ℕ := D.a / D.natX₁

abbrev placeOfInt (j : ℤ) : D.Φ := P.placeOfInt D.towerExp j

def n (j : ℕ) : ℕ := D.k + j * (D.t + 1)

abbrev posRank (j : ℕ) : ℕ := D.k + j - 1

instance (j : Fin 2) : Fact (D.levelPrime j).Prime := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def M : ℕ := D.levelPrime 0 * D.levelPrime 1 deriving NeZero

def aPlaces : Finset D.Φ := {τ : D.Φ | P.placeClass (P.q₀.dvd_mul_right
  (towerDeg D.towerExp)) τ = 1}

def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ := D.weight σ + (i + 1) * D.halfGap

def liftWeight (j : ℕ) (σ : D.Φ) : ℕ := D.shiftedWeight (2 * j) σ

def primeSum (y : ℝ) (σ : D.Φ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 D.a, lambdaKResidueClass P.d 1 ν * (y / ν - D.weight (D.placeOfInt (-ν) * σ))⁺

abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

def jetSize (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

def directionAmount : ℝ := ∑ σ : D.Φ, (D.jetSize (D.weight σ) - D.primeSum (D.weight σ) σ)

end New.Data

namespace New

open Real Module

lemma one_le_rootDiscr (K : Type*) [Field K] [NumberField K] : 1 ≤ rootDiscr K := by sorry

lemma rootDiscr_mem_Icc {K : Type*} [Field K] [NumberField K] {c : ℕ} (hc : c ≠ 0)
    (h_mem : (c : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) : rootDiscr K ∈ Icc (1 : ℝ) c := by sorry

lemma sum_log_div_card_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ} {L : ℝ}
    (hκ : ∀ i : ι, κ i ∈ Icc 1 (exp L)) :
    (∑ i : ι, log (κ i)) / Fintype.card ι ∈ Icc 0 L := by sorry

lemma log_mul_div_two_pi_mem_Icc {M R L : ℝ} (hL : 7 ≤ L) (hM : M ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (hR : R ∈ Icc 1 (exp L)) : log (M * R / (2 * π)) ∈ Icc (19 * L) (23 * L) := by sorry

lemma Parameters.logLevelMin_mem_Icc (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_conductor_le : (P.q₁ s * P.d : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by sorry

end New

end
