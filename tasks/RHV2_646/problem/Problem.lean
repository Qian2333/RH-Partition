import New.Reduction.Data.Magnitudes

noncomputable section

namespace New.Data

open Ideal NumberField Finset MulChar Parameters NeZero AutChar Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) {i : Fin 2} {w : FinPlace D.E}

abbrev piM : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) D.piMBar)

def IsChosen (w : FinPlace D.E) : Prop := D.piM ∈ w.asIdeal

protected abbrev ChosenPlace (i : Fin 2) : Type :=
  {w : FinPlace D.E // D.piM ∈ w.asIdeal ∧ ↑(D.levelPrime i) ∈ w.asIdeal}

lemma piM_mul_star : D.piM * star D.piM = D.M := by sorry

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 := by sorry

lemma piM_ne_zero : D.piM ≠ 0 := by sorry

lemma exists_piM_mul_star_eq_levelPrime_mul_coprime {i : Fin 2} : ∃ c : ℕ,
    D.piM * star D.piM = D.levelPrime i * c ∧ (D.levelPrime i).Coprime c := by sorry

lemma exists_levelPrime_mem_of_isChosen (hw : D.IsChosen w) :
    ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal := by sorry

lemma isChosen_iff : D.IsChosen w ↔ ∃ i : Fin 2, D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal := by sorry

lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i := by sorry

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite := by sorry

lemma exists_mulChar_orderOf_eq_sq_of_isChosen (hw : D.IsChosen w) :
    ∃ T : MulChar (ResField w) ℂ, orderOf T = P.q₂ D.towerExp ^ 2 := by sorry

def chiMLocalRoot (h : D.IsChosen w) : MulChar (ResField w) ℂ :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen h).choose

lemma orderOf_chiMLocalRoot (hw : D.IsChosen w) :
    orderOf (D.chiMLocalRoot hw) = P.q₂ D.towerExp ^ 2 := by sorry

open scoped Classical in

def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  if h : D.IsChosen w then D.chiMLocalRoot h ^ P.q₂ D.towerExp else 1

lemma chiMLocal_of_isChosen (hw : D.IsChosen w) :
    D.chiMLocal w = D.chiMLocalRoot hw ^ P.q₂ D.towerExp := by sorry

lemma orderOf_chiMLocal (hw : D.IsChosen w) : orderOf (D.chiMLocal w) = P.q₂ D.towerExp := by sorry

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 := by sorry

lemma chiMLocal_apply_eq_one_of_pow_q₁_eq_one {x : ResField w} (hx : x ^ D.q₁ = 1) :
    D.chiMLocal w x = 1 := by sorry

lemma chiMLocal_zpow_mul_pow_eq_one {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (n : ℤ)
    (hψ : ψ w = 1) : (D.chiMLocal ^ n * ψ) w ^ P.q₂ D.towerExp = 1 := by sorry

lemma exists_zeta_pow_eq_of_isIntegral {γ : unitary D.E} (hγ : IsIntegral ℤ (γ : D.E)) :
    ∃ k : ℕ, P.ζ D.towerExp ^ k = γ := by sorry

lemma prod_phi_zeta_pow_pow_liftWeight_zero_eq_one (k : ℕ) :
    ∏ v : D.Φ, New.Φ v (P.ζ D.towerExp ^ k) ^ D.liftWeight 0 v = 1 := by sorry

lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, HasWeight μ (fun v : InfinitePlace D.E ↦ -a * D.liftWeight 0 v)
      (D.chiMLocal ^ n) := by sorry

def chiZero : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

def chiM : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by sorry

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by sorry

structure CriticalPair where

  character : AutChar D.E

  negWeight : D.Φ → ℕ

  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ

  z : ℕ

  hasWeight : character.HasWeight (fun v : D.Φ ↦ -negWeight v) tamePart

  tamePart_eq_one (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) : tamePart w = 1

  z_mem : z ∈ Set.Icc 1 D.t

  le_negWeight (v : D.Φ) : z ≤ negWeight v

  negWeight_le (v : D.Φ) : negWeight v ≤ 4 * D.b

end New.Data

section FinitePairs

open Set New AutChar Data CriticalPair

instance New.Data.finite_criticalPair {P : Parameters} {D : Data P} : Finite D.CriticalPair := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end FinitePairs

namespace New.Parameters

open Real Polynomial NeZero Finset NumberField

variable {P : Parameters} {s : ℕ}

lemma exists_abs_log_le_and_apply_deltaE_eq (v : P.Φ s) :
    ∃ A : ℝ, 0 < A ∧ |log A| ≤ P.constantBound ∧ v (P.deltaE s).val = A * towerDeg s * √P.d := by sorry

theorem abs_log_deltaE_sub_log_rootDiscr_le (v : P.Φ s) :
    |log (v (P.deltaE s).val) - log (rootDiscr (P.E s))| ≤ 2 * P.constantBound := by sorry

end New.Parameters

namespace New.Data

open Real Polynomial NeZero Parameters Finset

variable {P : Parameters} (D : Data P)

instance hasLogBound_deltaE (v : D.Φ) (u : Bool) :
    D.HasLogBound u (v (P.deltaE D.towerExp)) ((if u then 12 else 10) * D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "v", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma rootDisc_mem_Icc : D.rootDisc ∈ Set.Icc (D.x ^ 10) (D.x ^ 12) := by sorry

instance hasLogBound_rootDisc (u : Bool) :
    D.HasLogBound u D.rootDisc ((if u then 12 else 10) * D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Data

end
