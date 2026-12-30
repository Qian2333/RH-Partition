import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.Adelic.TraceFormula.Stretch
import Lib.Adelic.TraceFormula.TestFunction

open NumberField MeasureTheory Matrix Fintype Norms.L2Operator ENNReal

noncomputable section

namespace New

lemma tsum_mul_measure_le_lintegral {G I : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [Countable I] {y : I → G} {B : Set G}
    (hB : MeasurableSet B) (h_disjoint : ∀ i j : I, ∀ z ∈ B, ∀ z' ∈ B, y i * z = y j * z' → i = j)
    {f : G → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h_le : ∀ x : G, ∀ z ∈ B, f x ≤ c * f (x * z)) :
    (∑' i : I, f (y i)) * μ B ≤ c * ∫⁻ x : G, f x ∂μ := by sorry

lemma TestFunction.exists_isLevel_invariant {E n : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] (φ : TestFunction (Gf E n)) : ∃ J : Subgroup (Gf E n), IsLevel J ∧
      (∀ u ∈ J, ∀ y : Gf E n, φ.1 (u⁻¹ * y) = φ.1 y) ∧
      ∀ u ∈ J, ∀ y : Gf E n, φ.1 (y * u) = φ.1 y := by sorry

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ}

lemma norm_le_two_of_norm_sub_one_le {z : USign s} (hz : ‖z.val.val - 1‖ ≤ 1) : ‖z.val.val‖ ≤ 2 := by sorry

lemma norm_mul_inv_sub_one_le {z z' : USign s} {δ : ℝ} (hδ : δ ≤ 1) (hz : ‖z.val.val - 1‖ ≤ δ)
    (hz' : ‖z'.val.val - 1‖ ≤ δ) : ‖(z' * z⁻¹).val.val - 1‖ ≤ 4 * δ := by sorry

variable (E s) in

def levelBox (δ : ℝ) (J : Subgroup (Gf E n)) : Set (G E s) :=
  (Set.univ.pi fun _ : InfinitePlace E ↦ {z : USign s | ‖z.val.val - 1‖ ≤ δ}) ×ˢ
    (J : Set (Gf E n))

omit [Nonempty n] in

lemma mem_levelBox {δ : ℝ} {J : Subgroup (Gf E n)} {z : G E s} :
    z ∈ levelBox E s δ J ↔ (∀ w : InfinitePlace E, ‖(z.1 w).val.val - 1‖ ≤ δ) ∧ z.2 ∈ J := by sorry

omit [Nonempty n] in

lemma measurableSet_levelBox (δ : ℝ) {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    MeasurableSet (levelBox E s δ J) := by sorry

variable (s) in

lemma exists_le_mul_volume_levelBox {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    ∃ v ≠ (0 : ℝ≥0∞), ∀ D ≥ (1 : ℝ), v ≤ ENNReal.ofReal
      ((12 * D) ^ (2 * card n ^ 2 * Core.numInfPlaces E)) * volume (levelBox E s D⁻¹ J) := by sorry

namespace Space

variable (V : Space E n s)

instance : Countable (GL n E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.TraceFormula.KernelBound.2071965063._hygCtx._hyg.4", "inst._@.Lib.Adelic.TraceFormula.KernelBound.2071965063._hygCtx._hyg.7", "inst._@.Lib.Adelic.TraceFormula.KernelBound.2071965063._hygCtx._hyg.10", "inst._@.Lib.Adelic.TraceFormula.KernelBound.2071965063._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [Nonempty n] in

lemma mulVec_eq_self_of_norm_sub_one_le {x : G E s} {γ : U V.J} {b : ℕ}
    (h_int : (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n)
    (h_close : ∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ ((b + 1) * V.height x ^ 2)⁻¹)
    {y : n → E} (hy : y ∈ (V.move x).latticeBall (b * V.height x)) :
    γ.val.val *ᵥ y = y := by sorry

omit [Nonempty n] in

theorem exists_eq_one_of_norm_sub_one_le : ∃ c ≥ (1 : ℝ), ∀ (x : G E s) (γ : U V.J),
    (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n →
    (∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ (c * V.height x ^ 2)⁻¹) → γ = 1 := by sorry

theorem exists_levelBox_disjoint {J : Subgroup (Gf E n)} (hJ : J ≤ stdLevel E n) :
    ∃ c ≥ (1 : ℝ), ∀ (g x : G E s) (γ γ' : U V.J),
      ∀ z ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J, ∀ z' ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J,
      g⁻¹ * V.ratEmbed γ * x * z = g⁻¹ * V.ratEmbed γ' * x * z' → γ = γ' := by sorry

def majorant (φ : Gf E n → ℂ) (A : ℕ) (y : G E s) : ℝ :=
  ‖φ y.2‖ * ((∏ w : InfinitePlace E, ‖(y.1 w).val.val‖) ^ A)⁻¹

seal Finset.prod in

lemma majorant_le_mul_majorant_mul {φ : Gf E n → ℂ} {J : Subgroup (Gf E n)}
    (h_invariant : ∀ u ∈ J, ∀ y : Gf E n, φ (y * u) = φ y) (A : ℕ) {δ : ℝ} (hδ : δ ≤ 1) (y : G E s)
    {z : G E s} (hz : z ∈ levelBox E s δ J) :
    majorant φ A y ≤ (2 ^ Core.numInfPlaces E) ^ A * majorant φ A (y * z) := by sorry

seal Finset.univ in

lemma integrable_majorant (φ : TestFunction (Gf E n)) {A : ℕ} (hA : 8 * card n ^ 2 < A) :
    Integrable fun y : G E s ↦ majorant φ A y := by sorry

theorem exists_tsum_majorant_le (φ : TestFunction (Gf E n)) : ∃ C ≥ (0 : ℝ), ∀ g x : G E s,
    ∑' γ : U V.J, ENNReal.ofReal (majorant φ (8 * card n ^ 2 + 1) (g⁻¹ * V.ratEmbed γ * x)) ≤
      .ofReal (C * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by sorry

end Space

end New

end
