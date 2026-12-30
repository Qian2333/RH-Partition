import New.Spanning.RemainingTerms.FrameCount

open MeasureTheory Matrix Module Fintype NumberField

namespace New.Filling

section Columns

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {ι : Type}

variable (E 𝔰 ι) in

def conjColumnsAtInfinity : Matrix 𝔰.κ ι E →+ (InfinitePlace E → ι → 𝔰.κ → ℂ) where
  toFun q v l a := star (Φ v (q a l))
  map_zero' := by simp [funext_iff]
  map_add' q q' := by simp [funext_iff]

@[simp]
lemma conjColumnsAtInfinity_apply (q : Matrix 𝔰.κ ι E) (v : InfinitePlace E) (l : ι) (a : 𝔰.κ) :
    conjColumnsAtInfinity E 𝔰 ι q v l a = star (Φ v (q a l)) := by sorry

lemma conjColumnsAtInfinity_injective : Function.Injective (conjColumnsAtInfinity E 𝔰 ι) := by sorry

lemma denseRange_conjColumnsAtInfinity : DenseRange (conjColumnsAtInfinity E 𝔰 ι) := by sorry

variable (ι) in

def integralColumns (S : Filling E 𝔰) (c : S.Classes) : AddSubgroup (Matrix 𝔰.κ ι E) where
  carrier := {q : Matrix 𝔰.κ ι E | IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q)}
  zero_mem' := by simp [IsIntMatrix]
  add_mem' hq hq' := by simpa [Matrix.map_add, Matrix.mul_add] using hq.add hq'
  neg_mem' hq := by simpa [Matrix.map_neg] using hq.neg

variable (ι) in

def columnLattice (S : Filling E 𝔰) (c : S.Classes) :
    AddSubgroup (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
  (S.integralColumns ι c).map (conjColumnsAtInfinity E 𝔰 ι)

lemma mem_columnLattice {S : Filling E 𝔰} {c : S.Classes} {x : InfinitePlace E → ι → 𝔰.κ → ℂ} :
    x ∈ S.columnLattice ι c ↔ ∃ q : Matrix 𝔰.κ ι E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q) ∧ conjColumnsAtInfinity E 𝔰 ι q = x := by sorry

variable [Fintype ι]

instance {S : Filling E 𝔰} {c : S.Classes} : Countable (S.columnLattice ι c) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.1160979808._hygCtx._hyg.3", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.1160979808._hygCtx._hyg.6", "𝔰", "ι", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.1160979808._hygCtx._hyg.11", "S", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [Fintype ι] in

lemma isIntegral_conjTranspose_mul {S : Filling E 𝔰} {c : S.Classes} [HasPrimitiveRoot5040 E]
    {q q' : Matrix 𝔰.κ ι E} (hq : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q))
    (hq' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q')) (l l' : ι) :
    IsIntegral ℤ ((qᴴ * q') l l') := by sorry

instance {S : Filling E 𝔰} {c : S.Classes} [HasPrimitiveRoot5040 E] [S.IsAdmissible] :
    DiscreteTopology (S.columnLattice ι c) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.2483749191._hygCtx._hyg.3", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.2483749191._hygCtx._hyg.6", "𝔰", "ι", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.2483749191._hygCtx._hyg.11", "S", "c", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.2483749191._hygCtx._hyg.18", "inst._@.New.Spanning.RemainingTerms.ColumnLattice.2483749191._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Columns

lemma span_columnLattice {E : Type} [Field E] [CMType E] {𝔰 : Shape} {ι : Type} [Fintype ι]
    {S : Filling E 𝔰} {c : S.Classes} :
    Submodule.span ℝ (S.columnLattice ι c : Set (InfinitePlace E → ι → 𝔰.κ → ℂ)) = ⊤ := by sorry

lemma exists_int_eq_sum_re {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {x : E}
    (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, ∑ v : InfinitePlace E, (Φ v x).re = n := by sorry

theorem exists_isAddFundamentalDomain_columnLattice {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (ι : Type) [Fintype ι] (S : Filling E 𝔰) (c : S.Classes)
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] :
    ∃ D : Set (InfinitePlace E → ι → 𝔰.κ → ℂ),
      MeasurableSet D ∧
      IsAddFundamentalDomain (S.columnLattice ι c) D volume ∧
      1 ≤ volume D ∧
      volume D ≠ ⊤ := by sorry

end New.Filling
