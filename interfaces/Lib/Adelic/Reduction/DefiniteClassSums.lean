import Lib.Adelic.Reduction.FiniteVolume
import Lib.Adelic.Reduction.FirstMinimumShortBases

section MahlerSpace

open Matrix NumberField QuotientGroup PiLp ConjAct
open scoped Pointwise

namespace New.Space

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

lemma exists_short_basis_matrix :
    ∃ c : ℕ, ∀ g : G E s, ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ (V.move g).latticeBall (c * V.height g) := by sorry

lemma exists_isCompact_of_bounded_frame {C : Set (Matrix n n (𝔸 E))} (hC : IsCompact C)
    (H : Subgroup (GL n E)) :
    ∃ K : Set (G E s), IsCompact K ∧
      ∀ (g : G E s) (r : H),
        (V.toRatCoords g⁻¹ : GL n (𝔸 E)).val * (r : GL n E).val.map toAdele ∈ C →
        ∃ γ : U V.J, V.ratEmbed γ * g ∈ K ∧ γ.val ∈ H := by sorry

lemma mahler_criterion (R : ℝ) :
    ∃ C : Set (G E s), IsCompact C ∧ ∀ g : G E s, V.height g ≤ R → ∃ γ ∈ V.Γ, γ * g ∈ C := by sorry

lemma isCocompact_of_definite (h_definite : ∀ i j : n, s i = s j := by simp) :
    V.Γ.IsCocompact := by sorry

lemma isCocompact_Gamma (V : Space E n 1) : V.Γ.IsCocompact := by sorry

variable (V : Space E n 1)

lemma isCocompact_finitePart : V.Γf.IsCocompact := by sorry

instance hasFiniteType_of_isLevel {K : Subgroup (Gf E n)} [hK : IsLevel K] :
    HasFiniteType V.Γf K := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.1910735252._hygCtx._hyg.3", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.1910735252._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.1910735252._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.1910735252._hygCtx._hyg.13", "V", "K", "hK"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Space

end MahlerSpace

namespace New

open MeasureTheory Measure Set DoubleCoset Subgroup HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

instance : (volume : Measure (Gf E n)).IsMulRightInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.579188702._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.579188702._hygCtx._hyg.7", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.579188702._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.579188702._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma measureReal_eq_inv_stdLevelIndex (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    volume.real (K : Set (Gf E n)) = (stdLevelIndex K : ℝ)⁻¹ := by sorry

lemma measureReal_pos_of_isLevel (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    0 < volume.real (K : Set (Gf E n)) := by sorry

instance : IsMulCommutative (Gf E Unit) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3230469603._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3230469603._hygCtx._hyg.7"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end FinitePart

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {W : Type*} [RCLike W]

instance : (volume : Measure (G E s)).IsMulRightInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3999099274._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3999099274._hygCtx._hyg.7", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3999099274._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.DefiniteClassSums.3999099274._hygCtx._hyg.13", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace Space

lemma integral_quotMeasure_integral {V : Space E n 1} {Φ : G E (1 : n → ℤˣ) → W}
    (hΦ : Integrable Φ) :
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ ∫ γ : V.Γ, Φ (γ • g) ∂count) V.quotMeasure ∧
      ∫ g : G E (1 : n → ℤˣ), ∫ γ : V.Γ, Φ (γ • g) ∂count ∂V.quotMeasure =
        ∫ g : G E (1 : n → ℤˣ), Φ g := by sorry

lemma integral_indicator_univ_prod_coset {F : G E (1 : n → ℤˣ) → W} {f : Gf E n → W}
    (hF_avg : ∀ g : Gf E n, ∫ x : GInf E (1 : n → ℤˣ), F (x, g) = f g)
    (K : Subgroup (Gf E n)) [hK : IsLevel K] (hf_stab : K ≤ rightStabilizer f) (u : Gf E n)
    (h_int : Integrable ((univ ×ˢ ((u * ·) '' (K : Set (Gf E n)))).indicator F)) :
    ∫ g : GInf E (1 : n → ℤˣ) × Gf E n, (univ ×ˢ ((u * ·) '' (K : Set (Gf E n)))).indicator F g =
      (stdLevelIndex K : W)⁻¹ * f u := by sorry

lemma integral_quotMeasure_eq_classSum {V : Space E n 1} {F : G E (1 : n → ℤˣ) → W}
    {f : Gf E n → W} (hF_left : V.Γ.FixesLeft F)
    (hF_avg : ∀ g : Gf E n, ∫ x : GInf E (1 : n → ℤˣ), F (x, g) = f g)
    (K : Subgroup (Gf E n)) [hK : IsLevel K] (hf_stab : K ≤ rightStabilizer f)
    (hF_cont : Continuous F) :
    ∫ g : G E (1 : n → ℤˣ), F g ∂V.quotMeasure = (stdLevelIndex K : W)⁻¹ * classSum V.Γf K f := by sorry

theorem classIntegral_eq_integral {V : Space E n 1} {y : Gf E n → W}
    (hy : y ∈ smoothInvariants V.Γf) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    classIntegral V.Γf K y =
      (stdLevelIndex K : W) * ∫ g : G E (1 : n → ℤˣ), y g.2 ∂V.quotMeasure := by sorry

end Space

end New
