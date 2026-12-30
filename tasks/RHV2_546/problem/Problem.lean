import Lib.Weil.DualPair.MixedModel

open Matrix in

lemma Matrix.submatrix_conjTranspose_mul_mul {α m k l : Type*} [Fintype m]
    [NonUnitalNonAssocSemiring α] [Star α] (M : Matrix m k α) (J : Matrix m m α) (e : l → k) :
    (Mᴴ * J * M).submatrix e e = (M.submatrix id e)ᴴ * J * M.submatrix id e := by sorry

noncomputable def New.hyperbolicSplitting (E p : Type*) [Field E] [CMType E] [WeilData E]
    [Fintype p] [DecidableEq p] : (hyperbolicSpace E p).Splitting (stdSpace E Empty) p where
  k := Matrix.fromRows 0 1
  l := Matrix.fromRows 1 0
  i := 0
  gram_kk := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_ll := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_lk := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_ii := Subsingleton.elim ..
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp +arith

namespace New.Exchange

section AdaptedSplitting

open Matrix Space Splitting

class IsBaseAdapted {E : Type} [Field E] [CMType E] {n m p : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
    {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p) : Prop where

  isOrthoIntegral : IsOrthoIntegral ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} (p : Type) [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)

noncomputable def removePlanes : (hyperbolicSum p V).Splitting V p := by
  use (fromRows 0 1).fromRows 0, (fromRows 1 0).fromRows 0, fromRows 0 1
  all_goals simp +arith [hyperbolicSum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

instance : IsBaseAdapted (removePlanes p V) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.6", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.9", "n", "p", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.14", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.17", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.20", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.3294566393._hygCtx._hyg.23", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end AdaptedSplitting

section AdaptedHom

open Matrix Kronecker Space Splitting Equiv

variable {E : Type _} [Field E] [CMType E] {n n' r : Type _} {p : Type _}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} (A : W'.Splitting W p) (T : Space E r t)

noncomputable def adaptedHomBasis {E : Type*} [Field E] [CMType E] {r : Type*}
    (p : Type*) [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] {t : r → ℤˣ}
    (T : Space E r t) : GL (r × p) (𝔸 E) := kroneckerGL (n := p) (star T.x⁻¹) 1

variable {M : Matrix n' n (𝔸 E)}

lemma frameAt_homSource :
    (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
      ((1 ⊗ₖ A.kCoordᵀ).fromCols (stdForm E t ⊗ₖ A.lCoordᵀ)).fromCols (1 ⊗ₖ A.iCoordᵀ) := by sorry

lemma homSlice_eq_adapted_slice [WeilData E] (x : Matrix r p (𝔸 E)) :
    A.homSlice T x = (A.homSource T).slice ((adaptedHomBasis p T)⁻¹.valᴴ *ᵥ matrixToVec x) := by sorry

omit [Fintype n] [DecidableEq n'] [DecidableEq r] [Fintype p] in

lemma IsOrthoIntegral.kronecker {B : Matrix r p (𝔸 E)} (hM : IsOrthoIntegral M)
    (hB : IsOrthoIntegral B) : IsOrthoIntegral (M ⊗ₖ Bᴴᵀ) := by sorry

lemma isAdapted_homSource [h : IsBaseAdapted A] :
    (A.homSource T).IsAdapted 1 (adaptedHomBasis p T) := by sorry

end AdaptedHom

section AdaptedStages

open Matrix Space Splitting Fintype Equiv

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n m p q n₁ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p)

instance [hD : IsBaseAdapted D] : IsBaseAdapted D.symm := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.6", "n", "m", "p", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.17", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.20", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.23", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.26", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.29", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.2506234237._hygCtx._hyg.32", "s", "t", "V'", "V", "D", "hD"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [WeilData E] in

lemma isIntMatrix_kAdelic_and_lCoord [hD : IsBaseAdapted D] :
    let O := (Ô E).comap (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
    IsIntMatrix O D.kAdelic ∧ IsIntMatrix O D.lCoord := by sorry

lemma exists_isBaseAdapted_reindex [hD : IsBaseAdapted D] (e : Unit ≃ p) :
    ∃ A' : V'.Splitting V Unit, IsBaseAdapted A' ∧ A'.k = D.k.submatrix id e ∧ A'.i = D.i := by sorry

lemma exists_isBaseAdapted_comp_removePlanes [hD : IsBaseAdapted D] (e : n₁ ⊕ q ≃ p) :
    ∃ A₁ : V'.Splitting (hyperbolicSum q V) n₁,
      IsBaseAdapted A₁ ∧
      (A₁.comp (removePlanes q V)).k = D.k.submatrix id e ∧
      (A₁.comp (removePlanes q V)).i = D.i := by sorry

instance [hD : IsBaseAdapted D] {r : n₁ → ℤˣ} {W : Space E n₁ r} {A : V.Splitting W q}
    [hA : IsBaseAdapted A] : IsBaseAdapted (D.comp A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.6", "n", "m", "p", "q", "n₁", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.17", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.20", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.23", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.26", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.29", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.32", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.35", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.38", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.41", "inst._@.Lib.Weil.MixedModel.AdaptedSplitting.1502082018._hygCtx._hyg.44", "s", "t", "V'", "V", "D", "hD", "r", "W", "A", "hA"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end AdaptedStages

end New.Exchange
