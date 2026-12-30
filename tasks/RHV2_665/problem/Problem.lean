import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import New.Derivatives.Field.ChosenPlaces

noncomputable section

section Weights

open Real Set

namespace New.Data

variable {P : Parameters} (D : Data P) {j : ℕ} (σ : D.Φ)

lemma weight_mem_Icc : (D.weight σ : ℝ) ∈ Icc (D.a / D.x₁) (D.a / D.x) := by sorry

instance {u : Bool} : D.HasLogBound u (D.weight σ) (D.logB + if u then 0 else -D.logX₁) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "σ", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma weight_le_b : (D.weight σ : ℝ) ≤ D.b := by sorry

lemma weight_add_x_pow_le_two_mul_b : (D.weight σ : ℝ) + D.x ^ 42 ≤ 2 * D.b := by sorry

lemma weight_le_liftWeight_sub (j : ℕ) (σ : D.Φ) :
    (D.weight σ : ℝ) ≤ D.liftWeight j σ - D.halfGap := by sorry

lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by sorry

lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    log (D.shiftedWeight i σ) ≤ log (D.weight σ) + D.x⁻¹ := by sorry

lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 := by sorry

lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b := by sorry

instance : D.HasLogUpper (D.liftWeight 0 σ) (2 + D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "σ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {l : ℝ} [D.HasLogLower (D.weight σ) l] : D.HasLogLower (D.liftWeight j σ) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j", "σ", "l", "inst._@.New.Reduction.Data.LevelAndTwists.3656065953._hygCtx._hyg.12"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ := by sorry

end New.Data

end Weights

namespace New.Data

section Level

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

def targetParameter (v : D.Φ) (i : ℕ) : ℤ :=
  if i + 1 < D.k then D.k / 2 - 1 - i else -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v

lemma targetParameter_eq (v : D.Φ) (i : ℕ) :
    D.targetParameter v i =
      if i + 1 < D.k then (D.k / 2 - 1 - i : ℤ) else D.halfGap - D.liftWeight (i + 2 - D.k) v := by sorry

instance {u : Bool} : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def logLevelTarget : ℝ :=
  D.m * ((∑ v : D.Φ, Real.log (D.weight v)) / D.f) +
    (D.m - 1) * Real.log (D.M * D.rootDisc / (2 * Real.pi)) - 15 / 2 * D.logB

lemma logLevelTarget_eq_logLevelMin :
    D.logLevelTarget = P.logLevelMin D.towerExp D.m D.weight D.M D.logB := by sorry

lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Icc (D.m * D.logB) (24 * D.m * D.logB) := by sorry

lemma N_modEq_one : D.N ≡ 1 [MOD D.cyclotomicConductor] := by sorry

lemma log_N_mem_Icc_logLevelTarget :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by sorry

lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by sorry

instance {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Fact D.N.Prime := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : D.HasLogLower D.N (101 * D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

structure TameChar where

  toAutChar : AutChar D.E

  Q : Finset (New.FinPlace D.E)

  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ

  hasWeight : toAutChar.HasWeight 0 tamePart

  tamePart_eq_one : ∀ w ∉ Q, tamePart w = 1

  star_notMem : ∀ w ∈ Q, star w ∉ Q

  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.q)

abbrev TameChar.normQ {D : Data P} (ϑ : D.TameChar) : ℕ := ∏ w ∈ ϑ.Q, w.q

structure Twist extends D.TameChar where

  tamePart_ne_one : ∀ w ∈ Q, tamePart w ≠ 1

instance : One D.Twist where
  one :=
    { toAutChar := 1
      Q := ∅
      tamePart := 1
      hasWeight := .one
      tamePart_eq_one := by simp
      star_notMem := by simp
      coprime := by simp
      tamePart_ne_one := by simp }

instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩

abbrev TameChar.one {D : Data P} : D.TameChar := Twist.toTameChar 1

def untwistedLiftChar (j : ℕ) : AutChar D.E := D.chiZero * (upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ j

lemma untwistedLiftChar_hasWeight (j : ℕ) :
    (D.untwistedLiftChar j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.chiMLocal ^ (j : ℤ)) := by sorry

def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.untwistedLiftChar j * ϑ.toAutChar

def liftTamePart (ϑ : D.TameChar) (j : ℕ) : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "ϑ", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev LiftIndex : Set ℕ := Icc 1 D.m

end Level

section MFoldTwists

variable {P : Parameters} (D : Data P)

def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  tamePart := ϑ.tamePart ^ n
  hasWeight := by simpa only [zpow_natCast, smul_zero] using ϑ.hasWeight.zpow n
  tamePart_eq_one w hw := by rw [Pi.pow_apply, ϑ.tamePart_eq_one w hw, one_pow]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

structure MFoldTwist extends D.Twist where

  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, tamePart w ^ n ≠ 1

abbrev chainChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.liftChar (ϑ.pow j) j

instance : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

instance : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

end MFoldTwists

end New.Data

end
