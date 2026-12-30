import Lib.General.NumberTheory.PadicLimitsValuation

noncomputable section

namespace New.Selmer

open Polynomial Finset IsLocalRing

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

lemma norm_coe_le_one (x : intQpBar ℓ) : ‖x.1‖ ≤ 1 := by sorry

lemma ellVal_eq_top_iff {x : PadicAlgCl ℓ} : ellVal x = ⊤ ↔ x = 0 := by sorry

lemma ellVal_zero : ellVal (0 : PadicAlgCl ℓ) = ⊤ := by sorry

lemma ellVal_congr_norm {x y : PadicAlgCl ℓ} (h_norm : ‖x‖ = ‖y‖) : ellVal x = ellVal y := by sorry

lemma ellVal_val_mul (x y : intQpBar ℓ) : ellVal (x * y).1 = ellVal x.1 + ellVal y.1 := by sorry

lemma min_ellVal_le_ellVal_add (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x + y).1 := by sorry

def ellAddVal : AddValuation (intQpBar ℓ) ℝ≥0∞ :=
  .of (fun x : intQpBar ℓ ↦ ellVal x.1) ellVal_zero (by simp [ellVal]) min_ellVal_le_ellVal_add
    ellVal_val_mul

lemma ellAddVal_apply (x : intQpBar ℓ) : ellAddVal x = ellVal x.1 := by sorry

lemma ellVal_neg (x : intQpBar ℓ) : ellVal (-x).1 = ellVal x.1 := by sorry

lemma min_ellVal_le_ellVal_sub (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x - y).1 := by sorry

lemma ellVal_add_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x + y).1 = min (ellVal x.1) (ellVal y.1) := by sorry

lemma ellVal_sub_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x - y).1 = min (ellVal x.1) (ellVal y.1) := by sorry

lemma le_ellVal_sum {s : Finset ι} {f : ι → intQpBar ℓ} {c : ℝ≥0∞}
    (h_le : ∀ i ∈ s, c ≤ ellVal (f i).1) : c ≤ ellVal (∑ i ∈ s, f i).1 := by sorry

lemma ellVal_eq_zero_iff_isUnit {x : intQpBar ℓ} : ellVal x.1 = 0 ↔ IsUnit x := by sorry

lemma ellVal_multiset_prod (s : Multiset (intQpBar ℓ)) :
    ellVal s.prod.1 = (s.map fun x : intQpBar ℓ ↦ ellVal x.1).sum := by sorry

lemma ellVal_prod (s : Finset ι) (f : ι → intQpBar ℓ) :
    ellVal (∏ i ∈ s, f i).1 = ∑ i ∈ s, ellVal (f i).1 := by sorry

lemma splits_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) : g.Splits := by sorry

lemma exists_eval_eq_zero_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) (h_deg : g.degree ≠ 0) :
    ∃ α : intQpBar ℓ, g.eval α = 0 := by sorry

lemma exists_ellVal_eq (ρ : ℚ≥0) : ∃ π : intQpBar ℓ, ellVal π.1 = (ρ : ℝ≥0) := by sorry

instance isAlgClosed_residueField : IsAlgClosed (ResidueField (intQpBar ℓ)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.Lib.General.NumberTheory.GaussValuation.3787919358._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def gaussVal (ρ : ℚ≥0) (g : (intQpBar ℓ)[X]) : ℝ≥0∞ :=
  ⨅ i : ℕ, ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞)

lemma gaussVal_le_coeff (g : (intQpBar ℓ)[X]) (i : ℕ) :
    gaussVal ρ g ≤ ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞) := by sorry

lemma gaussVal_mono (h_le : ρ ≤ ρ') (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ gaussVal ρ' g := by sorry

lemma gaussVal_le_eval (g : (intQpBar ℓ)[X]) {y : intQpBar ℓ} (hy : (ρ : ℝ≥0) ≤ ellVal y.1) :
    gaussVal ρ g ≤ ellVal (g.eval y).1 := by sorry

lemma gaussVal_le_eval_zero (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ ellVal (g.eval 0).1 := by sorry

lemma gaussVal_le_of_isUnit_coeff {g : (intQpBar ℓ)[X]} {d : ℕ} (hg : IsUnit (g.coeff d)) :
    gaussVal ρ g ≤ (ρ : ℝ≥0) * (d : ℝ≥0∞) := by sorry

lemma gaussVal_zero_comp_C_mul_X {π : intQpBar ℓ} (hπ : ellVal π.1 = (ρ : ℝ≥0))
    (g : (intQpBar ℓ)[X]) : gaussVal 0 (g.comp (C π * X)) = gaussVal ρ g := by sorry

lemma exists_eq_C_mul_map_residue_ne_zero (g : (intQpBar ℓ)[X]) :
    ∃ (c : intQpBar ℓ) (q : (intQpBar ℓ)[X]),
      g = C c * q ∧ q.map (residue (intQpBar ℓ)) ≠ 0 ∧ ellVal c.1 = gaussVal 0 g := by sorry

lemma exists_forall_isUnit_eval [Finite ι] {q : ι → (intQpBar ℓ)[X]}
    (hq : ∀ i : ι, (q i).map (residue (intQpBar ℓ)) ≠ 0) :
    ∃ y : intQpBar ℓ, ∀ i : ι, IsUnit ((q i).eval y) := by sorry

lemma exists_forall_ellVal_eval_eq_gaussVal [Finite ι] (ρ : ℚ≥0) (g : ι → (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ,
      (ρ : ℝ≥0) ≤ ellVal y.1 ∧
      ∀ i : ι, ellVal ((g i).eval y).1 = gaussVal ρ (g i) := by sorry

lemma gaussVal_one : gaussVal ρ (1 : (intQpBar ℓ)[X]) = 0 := by sorry

lemma gaussVal_mul (f g : (intQpBar ℓ)[X]) :
    gaussVal ρ (f * g) = gaussVal ρ f + gaussVal ρ g := by sorry

lemma gaussVal_prod (s : Finset ι) (g : ι → (intQpBar ℓ)[X]) :
    gaussVal ρ (∏ i ∈ s, g i) = ∑ i ∈ s, gaussVal ρ (g i) := by sorry

lemma exists_ellVal_eval_eq_gaussVal (ρ : ℚ≥0) (f : (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal y.1 ∧ ellVal (f.eval y).1 = gaussVal ρ f := by sorry

lemma gaussVal_X_sub_C (α : intQpBar ℓ) :
    gaussVal ρ (X - C α : (intQpBar ℓ)[X]) = min (ellVal α.1) (ρ : ℝ≥0) := by sorry

lemma gaussVal_prod_X_sub_C (R : Multiset (intQpBar ℓ)) :
    gaussVal ρ (R.map fun α : intQpBar ℓ ↦ X - C α).prod =
      (R.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by sorry

lemma ellVal_eval_eq_of_roots_eq_zero {q : (intQpBar ℓ)[X]} (hq : q.roots = 0)
    (y y' : intQpBar ℓ) : ellVal (q.eval y).1 = ellVal (q.eval y').1 := by sorry

lemma exists_eq_mul_prod_roots (g : (intQpBar ℓ)[X]) :
    ∃ q : (intQpBar ℓ)[X],
      g = q * (g.roots.map fun α : intQpBar ℓ ↦ X - C α).prod ∧
      ∀ y : intQpBar ℓ, ellVal (q.eval y).1 = gaussVal 0 g := by sorry

theorem gaussVal_eq_add_sum_roots (g : (intQpBar ℓ)[X]) :
    gaussVal ρ g =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by sorry

theorem ellVal_eval_eq_add_sum_roots (g : (intQpBar ℓ)[X]) (y : intQpBar ℓ) :
    ellVal (g.eval y).1 =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ ellVal (y - α).1).sum := by sorry

lemma exists_one_add_pow_eq {m j : ℕ} (hj : j ∈ Set.Icc 1 m) {x : intQpBar ℓ}
    (hx : (ρ : ℝ≥0) ≤ ellVal x.1) :
    ∃ x' : intQpBar ℓ, (1 + x') ^ j - 1 = x ∧ (↑(ρ / m) : ℝ≥0) ≤ ellVal x'.1 := by sorry

lemma geom_sum_range_mul {R : Type*} [CommSemiring R] (α : R) (a b : ℕ) :
    ∑ i ∈ range (a * b), α ^ i = (∑ i ∈ range a, α ^ i) * ∑ k ∈ range b, (α ^ a) ^ k := by sorry

lemma le_ellVal_geom_sum (hρ : ρ ≤ 1) {α : intQpBar ℓ} (hα : (ρ : ℝ≥0) ≤ ellVal (α - 1).1)
    (n : ℕ) : (n : ℝ≥0∞) * (ρ : ℝ≥0) ≤ ellVal (∑ i ∈ range (ℓ ^ n), α ^ i).1 := by sorry

lemma ellVal_sub_one_of_isPrimitiveRoot {h : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) :
    ellVal (ζ - 1).1 = (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by sorry

lemma ellVal_pow_sub_one_of_isPrimitiveRoot {h j : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) (hj : j ≠ 0) (hjh : padicValNat ℓ j ≤ h) :
    ellVal (ζ ^ j - 1).1 =
      (ℓ ^ padicValNat ℓ j : ℕ) * (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by sorry

lemma ellVal_pow_sub_one_le (hρ : ρ < 1) {m j h : ℕ} (hj : j ∈ Set.Icc 1 m) {ζ : intQpBar ℓ}
    (hζ : ζ ^ ℓ ^ h = 1) (hζρ : ellVal (ζ - 1).1 ≤ (↑(ρ / m) : ℝ≥0)) :
    ellVal (ζ ^ j - 1).1 ≤ (ρ : ℝ≥0) := by sorry

end New.Selmer

end
