import Lib.Adelic.Witt.WittTheorem
import Lib.DiscreteSeries.Haar.GramPolar
import Lib.General.Analysis.PackingAndSobolev

namespace New

open Matrix MeasureTheory Measure Fintype Real Complex Set ComplexOrder

variable {κ n n' : Type} [Fintype κ] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']

lemma exists_unitary_mulVec_eq [DecidableEq κ]
    (ω : κ → ℂ) {v : κ → ℂ} (h_norm : star ω ⬝ᵥ ω = star v ⬝ᵥ v) :
    ∃ u : U (1 : Matrix κ κ ℂ), (u : Matrix κ κ ℂ) *ᵥ ω = v := by sorry

lemma volume_map_normSq_Iio [Nonempty κ] (a : ℝ) :
    volume.map (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) (Iio a) =
      ENNReal.ofReal √a ^ (2 * card κ) * ENNReal.ofReal (π ^ card κ / (card κ).factorial) := by sorry

lemma integral_sphereDensity_div_two {k : ℕ} (hk : 0 < k) (a : ℝ) :
    ∫ r : ℝ in 0..a, sphereDensity k r / 2 = a ^ k * (π ^ k / k.factorial) := by sorry

lemma measurePreserving_normSq_sphereDensity [Nonempty κ] :
    MeasurePreserving (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) volume
      ((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card κ) r / 2)) := by sorry

noncomputable def outerCoords (w : n → ℂ) : Matrix n n ℝ := skewCoords (I • vecMulVec w (star w))

@[fun_prop]
theorem continuous_outerCoords : Continuous (outerCoords : (n → ℂ) → Matrix n n ℝ) := by sorry

def HasGramDensity (W : Set (Matrix n n ℝ)) (c : ENNReal) : Prop :=
  ∀ G : Matrix n n ℝ → ENNReal, Measurable G → G.support ⊆ W →
    ∫⁻ Y : Matrix n n ℂ, G (gramCoords 1 Y) = c * ∫⁻ t : Matrix n n ℝ, G t

theorem HasGramDensity.lintegral_conjTranspose_mulVec {W : Set (Matrix n' n' ℝ)} {c : ENNReal}
    (hW : HasGramDensity W c) (e : n' ⊕ Unit ≃ n) {v : n → ℂ} {r : ℝ} (hr : 0 < r)
    (hv : star v ⬝ᵥ v = r) {F : Matrix n' n' ℝ × (n' → ℂ) → ENNReal} (hF : Measurable F)
    (h_supp : ∀ p ∈ F.support, p.1 - r⁻¹ • outerCoords p.2 ∈ W) :
    ENNReal.ofReal (r ^ card n') * ∫⁻ Y : Matrix n n' ℂ, F (gramCoords 1 Y, Yᴴ *ᵥ v) =
      c * ∫⁻ p : Matrix n' n' ℝ × (n' → ℂ), F p := by sorry

theorem HasGramDensity.succ {W : Set (Matrix n' n' ℝ)} {c : ENNReal} (hW : HasGramDensity W c)
    (e : n' ⊕ Unit ≃ n) {φ : Matrix n n ℝ ≃ₜ Matrix n' n' ℝ × (n' → ℂ) × ℝ}
    (φ_vol : MeasurePreserving φ)
    (φ_gram : ∀ (Y : Matrix n n' ℂ) (v : n → ℂ),
      φ (gramCoords 1 (joinCol e (Y, v))) = (gramCoords 1 Y, Yᴴ *ᵥ v, ‖star v ⬝ᵥ v‖)) :
    HasGramDensity (φ ⁻¹' {p : Matrix n' n' ℝ × (n' → ℂ) × ℝ |
        0 < p.2.2 ∧ p.1 - p.2.2⁻¹ • outerCoords p.2.1 ∈ W})
      (ENNReal.ofReal (sphereDensity (card n) 1 / 2) * c) := by sorry

omit [Fintype n'] in

lemma apply_gramCoords_joinCol (e : n' ⊕ Unit ≃ n)
    {φ : Matrix n n ℝ ≃ₜ Matrix n' n' ℝ × (n' → ℂ) × ℝ}
    (φ_apply : ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
      fun a : n' ↦ hermOfReal t (e (.inl a)) (e (.inr ())), t (e (.inr ())) (e (.inr ()))))
    (Y : Matrix n n' ℂ) (v : n → ℂ) :
    φ (gramCoords 1 (joinCol e (Y, v))) = (gramCoords 1 Y, Yᴴ *ᵥ v, ‖star v ⬝ᵥ v‖) := by sorry

theorem exists_hasGramDensity :
    ∃ W : Set (Matrix n n ℝ), IsOpen W ∧ gramCoords 1 (1 : Matrix n n ℂ) ∈ W ∧
      HasGramDensity W (ENNReal.ofReal (volU (card n) / 2 ^ card n)) := by sorry

instance isProbabilityMeasure_haarU :
    IsProbabilityMeasure (volume : Measure (U (1 : Matrix n n ℂ))) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.1951129032._hygCtx._hyg.8", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.1951129032._hygCtx._hyg.14"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsProbabilityMeasure (α := U (signMatrix (n := n) 1)) volume := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.3697498504._hygCtx._hyg.8", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.3697498504._hygCtx._hyg.14"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

section HaarCovering

open New U MeasureTheory ENNReal Fintype Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]
  {S : Type} [Group S] [MeasurableSpace S]

omit [IsHermitianInvolution J] in
theorem IsProperMap.monoidHom_id : IsProperMap (MonoidHom.id (U J)) := by sorry

noncomputable instance : MetricSpace (U J) := isClosedEmbedding_U.toIsEmbedding.comapMetricSpace _

instance : ProperSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.59430626._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.59430626._hygCtx._hyg.6", "J", "inst._@.Lib.DiscreteSeries.Haar.TotalMass.59430626._hygCtx._hyg.15"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem New.isCompact_U_norm_le (T : ℝ) : IsCompact {y : U J | ‖(y : Matrix n n ℂ)‖ ≤ T} := by sorry

lemma New.measure_sublevel_ne_zero (ν : Measure S) [TopologicalSpace S] [ν.IsOpenPosMeasure]
    {f : S → ℝ} {r : ℝ} (h_one : f 1 < r := by simp) (hf : Continuous f := by fun_prop) :
    ν {s : S | f s ≤ r} ≠ 0 := by sorry

namespace New.DiscreteSeries

theorem measure_ball_le_covering (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    (j : S →* U J) (y : U J) {D R K : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) (hK : 3 * D * R ^ 2 ≤ K) :
    ν {s : S | ‖((j s * y : U J) : Matrix n n ℂ)‖ ≤ R} ≤
      ENNReal.ofReal (K ^ (2 * card n ^ 2)) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ D⁻¹} := by sorry

lemma measure_ball_ne_top_of_isProperMap (ν : Measure S) [MeasurableMul S]
    [ν.IsMulRightInvariant] {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν]
    (hj : IsProperMap j) (R : ℝ) : ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ R} ≠ ⊤ := by sorry

theorem integral_decay_le (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν] [BorelSpace S] [Nonempty n]
    (hj : IsProperMap j) {c : ℕ} (hc : 8 * card n ^ 2 < c) (y : U J) :
    Integrable (fun s : S ↦ (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ν ∧
      ∫ s : S, (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c ∂ν ≤
        16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by sorry

theorem lintegral_decay_le (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν] [BorelSpace S] [Nonempty n]
    (hj : IsProperMap j) {c : ℕ} (hc : 8 * card n ^ 2 < c) (y : U J) :
    ∫⁻ s : S, ENNReal.ofReal ((2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ∂ν ≤
      ENNReal.ofReal (16 ^ c) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by sorry

end New.DiscreteSeries

end HaarCovering
