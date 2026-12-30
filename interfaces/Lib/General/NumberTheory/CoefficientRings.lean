import Lib.General.Algebra.AdicCompletion
import Lib.General.Algebra.FittingIdealsAndLengths

open Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open PadicInt IsDiscreteValuationRing NeZero IsLocalRing Module IntermediateField minpoly Finite Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

lemma card_eq_pow_length [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    (hX : length R X < ⊤) :
    Nat.card X = Nat.card (ResidueField R) ^ (length R X).lift hX := by sorry

lemma PadicIntegerRing.finite_residueField [PadicIntegerRing R ℓ] : Finite (ResidueField R) := by sorry

lemma length_eq_top_of_infinite [PadicIntegerRing R ℓ] [AddCommGroup Y] [Module R Y]
    [Infinite Y] : length R Y = ⊤ := by sorry

lemma length_le_of_card_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by sorry

lemma length_le_of_card_dvd [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (h_card : Nat.card X ∣ Nat.card Y) : length R X ≤ length R Y := by sorry

lemma length_le_of_card_dvd_or_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    (h_card : Nat.card X ∣ Nat.card Y ∨ (Nat.card X ≤ Nat.card Y ∧ Finite X)) :
    length R X ≤ length R Y := by sorry

abbrev CoeffRing : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
        (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.2⟩ ⊓
      K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.3281521119._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma CoeffRing.exists_mem_iff (O : CoeffRing ℓ) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by sorry

@[simp]
lemma CoeffRing.norm_le_one (x : ↑O) : ‖x.val‖ ≤ 1 := by sorry

lemma isIntegral_padicInt_of_norm_le_one {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[ℓ] x := by sorry

instance : Module.Finite ℤ_[ℓ] O := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.1148158169._hygCtx._hyg.17", "O"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma CoeffRing.dvd_iff_norm_le (x y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := by sorry

instance : DVR O := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.1902619981._hygCtx._hyg.17", "O"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) :
    ∃ O : CoeffRing ℓ, ∀ x ∈ adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.val := by sorry

instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.681043205._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : CompactSpace O := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.3581669137._hygCtx._hyg.17", "O"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsDirectedOrder (CoeffRing ℓ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.CoefficientRings.3902741776._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma CoeffRing.eventually_mem {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, x ∈ O.val := by sorry

end New
