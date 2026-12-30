import New.Reduction.Data.AdmissibleData

noncomputable section

open Real Set Finset Nat NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ) where

  out : if u then |F| ≤ exp l else exp l ≤ F

lemma le_constantBound :
    64 ≤ P.constantBound ∧
    P.q₀ ≤ P.constantBound ∧
    P.d ≤ P.constantBound ∧
    φ P.q₀ ≤ P.constantBound := by sorry

lemma scale_inequalities :
    1e12 * P.constantBound ≤ log D.logB ∧
    100 * log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧
    1e6 * D.logX₁ ≤ D.logB ∧
    6 * log D.logX₁ ≤ log D.logB := by sorry

lemma cast_a : (D.a : ℝ) = D.x * D.b := by sorry

lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := by sorry

lemma cast_offWeight : (D.offWeight : ℝ) = D.a / D.x₁ := by sorry

lemma cast_natB : (D.natB : ℝ) = D.b := by sorry

lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight := by sorry

lemma cast_weight (σ : D.Φ) : (D.weight σ : ℝ) = D.a / if σ ∈ D.bPlaces then D.x else D.x₁ := by sorry

lemma weight_le_natB_add_offWeight (σ : D.Φ) : D.weight σ ≤ D.natB + D.offWeight := by sorry

lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by sorry

lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by sorry

lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp * P.d] := by sorry

lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 := by sorry

lemma r_odd : Odd D.r := by sorry

lemma m_even : Even D.m := by sorry

attribute [grind! .] le_constantBound r_odd m_even

abbrev HasLogUpper : ℝ → outParam ℝ → Prop := D.HasLogBound true

abbrev HasLogLower : ℝ → outParam ℝ → Prop := D.HasLogBound false

lemma hasLogUpper_iff : D.HasLogUpper F l ↔ |F| ≤ exp l := by sorry

lemma hasLogLower_iff : D.HasLogLower F l ↔ exp l ≤ F := by sorry

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F := by sorry

section

variable {D}

lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [D.HasLogLower G l] [D.HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound D u F c := by sorry

lemma HasLogBound.of_lower_of_upper {F l l' c : ℝ} {u : Bool}
    [D.HasLogLower F l] [D.HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound D u F c := by sorry

instance (priority := low) hasLogBound_natCast [NeZero A] :
    HasLogBound D u A (if u then A else 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "A", "u", "inst._@.New.Reduction.Data.Magnitudes.2346715350._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (if u then ofNat(A) else 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "A", "u", "inst._@.New.Reduction.Data.Magnitudes.1526957560._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u 1 0 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u (Real.exp c) c := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "c", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [HasLogBound D u F l]

instance : HasLogBound D u (F ^ A) (A * l) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "A", "u", "inst._@.New.Reduction.Data.Magnitudes.300824610._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u √F (l / 2) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "u", "inst._@.New.Reduction.Data.Magnitudes.3422798805._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [HasLogBound D u G l']

instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "G", "l", "l'", "u", "inst._@.New.Reduction.Data.Magnitudes.1869067006._hygCtx._hyg.27", "inst._@.New.Reduction.Data.Magnitudes.1869067006._hygCtx._hyg.33"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + if u then 1 else 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "G", "l", "l'", "u", "inst._@.New.Reduction.Data.Magnitudes.1870161103._hygCtx._hyg.27", "inst._@.New.Reduction.Data.Magnitudes.1870161103._hygCtx._hyg.33"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "inst._@.New.Reduction.Data.Magnitudes.3463967340._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "l'", "inst._@.New.Reduction.Data.Magnitudes.4004781632._hygCtx._hyg.39", "inst._@.New.Reduction.Data.Magnitudes.4004781632._hygCtx._hyg.43"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "G", "l", "l'", "u", "inst._@.New.Reduction.Data.Magnitudes.68059842._hygCtx._hyg.27", "inst._@.New.Reduction.Data.Magnitudes.68059842._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "A", "B", "u", "inst._@.New.Reduction.Data.Magnitudes.1974481404._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "A", "B", "u", "inst._@.New.Reduction.Data.Magnitudes.2576161887._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "A", "B", "u", "inst._@.New.Reduction.Data.Magnitudes.4215640936._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (if u then c else l) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "c", "u", "inst._@.New.Reduction.Data.Magnitudes.3522258125._hygCtx._hyg.27", "inst._@.New.Reduction.Data.Magnitudes.3522258125._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.logB (Real.log D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.logX₁ (Real.log D.logX₁) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : D.HasLogUpper D.towerExp (Real.log D.logX₁) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma hasLogUpper_of_abs_le [D.HasLogUpper F l] (hGF : |G| ≤ F) : D.HasLogUpper G l := by sorry

lemma hasLogUpper_of_le_of_nonneg [D.HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    D.HasLogUpper G l := by sorry

instance [D.HasLogUpper F l] : D.HasLogUpper |F| l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "inst._@.New.Reduction.Data.Magnitudes.1963161474._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper F l] [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "G", "l", "l'", "inst._@.New.Reduction.Data.Magnitudes.2381590286._hygCtx._hyg.39", "inst._@.New.Reduction.Data.Magnitudes.2381590286._hygCtx._hyg.43"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (priority := low) [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper (Real.log F) (max (99 + Real.log D.logB) (max l (-l') - 99 * D.logB) + 1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "l'", "inst._@.New.Reduction.Data.Magnitudes.1348067416._hygCtx._hyg.39", "inst._@.New.Reduction.Data.Magnitudes.1348067416._hygCtx._hyg.43"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

lemma hasLogUpper_of_le [D.HasLogUpper A l] (hBA : B ≤ A) : D.HasLogUpper B l := by sorry

lemma hasLogLower_of_le [D.HasLogLower G l'] (hGF : G ≤ F) : D.HasLogLower F l' := by sorry

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']
  (h_exp : l < l' := by
    clear_aux_decl
    clear * - D
    repeat clear ‹_›
    grind (splits := 99) [D.scale_inequalities])

include D h_exp

protected lemma lt_of_hasLogBound : F < G := by sorry

protected lemma le_of_hasLogBound : F ≤ G := by sorry

lemma nat_lt_of_hasLogBound : A < B := by sorry

lemma nat_le_of_hasLogBound : A ≤ B := by sorry

end

instance : HasLogBound D u π (if u then 4 else 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.r (5 * D.logX + (if u then 3 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : D.HasLogUpper P.constantBound (Real.log D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma ten_thousand_le_m : 10000 ≤ D.m := by sorry

@[grind! .]
lemma r_add_one : D.r + 1 = D.k + D.m := by sorry

lemma k_le_r : D.k ≤ D.r := by sorry

instance : HasLogBound D u D.k (5 * D.logX + (if u then 3 else -2)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.t (5 * D.logX + (if u then 8 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasLogBound D u (D.m ^ 22) l] : HasLogBound D u (ofNat(2) ^ D.towerExp) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "u", "inst._@.New.Reduction.Data.Magnitudes.1730421668._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance :
    HasLogBound D u (towerDeg D.towerExp)
      (11 * D.logX + (if u then Real.log D.logB / 5 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance hasLogBound_f :
    HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "S", "inst._@.New.Reduction.Data.Magnitudes.2980895047._hygCtx._hyg.29"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + (if u then 12 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (i : Fin 2) : HasLogBound D u (D.levelPrime i) ((if u then 11 else 10) * D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u", "i"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma M_mem_Icc : (D.M : ℝ) ∈ Set.Icc (D.b ^ 20) (D.b ^ 22) := by sorry

instance : HasLogBound D u D.M ((if u then 22 else 20) * D.logB) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.halfGap (40 * D.logX + (if u then 25 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.gap (40 * D.logX + (if u then 27 else 0)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.a (D.logB + D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.natB D.logB := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : HasLogBound D u D.offWeight (D.logB - D.logX₁ + D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {κ : Type*} {S : Finset κ} {v : κ → ℝ} [D.HasLogUpper #S l]
    [hv : ∀ y : κ, D.HasLogUpper (v y) l'] :
    D.HasLogUpper (∑ y ∈ S, v y) (l + l') := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "l'", "κ", "S", "v", "inst._@.New.Reduction.Data.Magnitudes.1161928014._hygCtx._hyg.35", "hv"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (Real.log (F * G)) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "G", "l", "inst._@.New.Reduction.Data.Magnitudes.4291633340._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (Real.log (F ^ A)) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "F", "l", "A", "inst._@.New.Reduction.Data.Magnitudes.2976524739._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [D.HasLogUpper (A * Real.log A) l] : D.HasLogUpper (Real.log A !) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "l", "A", "inst._@.New.Reduction.Data.Magnitudes.1118679036._hygCtx._hyg.27"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := by sorry

@[simp]
lemma k_pos : 0 < D.k := by sorry

lemma n_mono : Monotone D.n := by sorry

lemma k_even : Even D.k := by sorry

attribute [grind] t gap

attribute [grind =] liftWeight_eq

lemma t_odd : Odd D.t := by sorry

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by sorry

lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := by sorry

attribute [grind! .] k_add_t_add_one_le_halfGap k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

end New.Data

end
