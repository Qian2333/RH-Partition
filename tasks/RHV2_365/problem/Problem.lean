import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Lib.General.NumberTheory.FrobeniusOrbits

namespace New

open Matrix MeasureTheory ComplexConjugate ComplexOrder U

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

theorem weightMinors_unitary_inv (g : USign ε) (w : n → ℤ) :
    weightMinors w (g : Matrix n n ℂ)⁻¹ = conj (weightMinors w g) := by sorry

theorem weightMinors_unitary_neg (g : USign ε) (w : n → ℤ) :
    weightMinors (-w) g = conj (weightMinors w g) := by sorry

instance {J : Matrix n n ℂ} : SigmaCompactSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes.4216430495._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes.4216430495._hygCtx._hyg.6", "J"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
theorem dsCoeff_one : l.dsCoeff 1 = 1 := by sorry

theorem dsCoeff_polar (hg : l.HasGap h) (p q : maxCompactU ε) {z : USign ε}
    (hz : (z : Matrix n n ℂ).PosDef) :
    l.dsCoeff ((p * z * q⁻¹ : USign ε) : Matrix n n ℂ) =
      (∫ u : maxCompactU ε, weightMinors l.lowestKType (p * u.val) *
          conj (weightMinors l.lowestKType (q * u)) /
          weightMinors (-paramAddRho l) ((u : Matrix n n ℂ)ᴴ * z * u) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by sorry

theorem dsCoeff_inv (hg : l.HasGap h) (g : USign ε) : l.dsCoeff ↑g⁻¹ = conj (l.dsCoeff g) := by sorry

@[simp]
theorem dsCoeff_neg (hg : l.HasGap h) (g : USign ε) : (-l).dsCoeff g = conj (l.dsCoeff g) := by sorry

theorem dsCoeff_of_mem_blockDiagAlg (hg : l.HasGap h) {a : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε)
    (ha_det : a.det ≠ 0) : l.dsCoeff a = weightMinors l.lowestKType a := by sorry

theorem dsCoeff_of_mem_maxCompactU (hg : l.HasGap h) {k : U (signMatrix ε)}
    (hk : k ∈ maxCompactU ε) : l.dsCoeff k = weightMinors l.lowestKType k := by sorry

end New

section KTypeProjection

open Matrix MeasureTheory ComplexConjugate Norms.L2Operator ComplexOrder New DiscreteSeries

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

theorem New.exists_order_dotProduct_eq_natCast {β : n → ℤ} (h_cone : β ≠ 0 → β ∉ l.rootCone) :
    ∃ (o : n → ℤ) (N : ℕ),
      (∀ i j : n, l j < l i → o i < o j) ∧ (N : ℤ) = o ⬝ᵥ β ∧ (N = 0 ↔ β = 0) := by sorry

private theorem New.injective_and_lt_of_reverses_order (hg : l.HasGap h) {o : n → ℤ}
    (ho : ∀ i j : n, l j < l i → o i < o j) :
    o.Injective ∧ ∀ i j : n, o i < o j → l j < l i := by sorry

variable [DecidableEq n]

theorem New.analyticAt_integral_conj_weightMinors_mul_dsCoeff (ν : n → ℤ) (x b : USign ε) :
    AnalyticAt ℂ
      (fun z : Matrix n n ℂ ↦ ∫ k : maxCompactU ε,
        conj (weightMinors ν k) * l.dsCoeff (x * k * z) ∂haarK ε) b := by sorry

private theorem New.integral_circle_weightMinors_div {o ν Λ μ : n → ℤ} {N : ℕ} (ho : o.Injective)
    (hν : IsKDominant ε o ν) (hμ : IsKDominant 1 (-o) μ) (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ))
    (hN_zero : N = 0 ↔ ν = Λ) (j k : maxCompactU ε) (u : ℂ) {w y C : Matrix n n ℂ}
    {A : ℂ → Matrix n n ℂ} (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_acc : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).IsAccretive) :
    ∫ θ : UnitAddCircle,
        (let t : maxCompactU ε := diagTorusK fun i : n ↦ θ.toCircle ^ o i
        weightMinors ν (k * t * j⁻¹).val * (u * conj (weightMinors Λ (k * t).val) /
          weightMinors μ (w * ((t : Matrix n n ℂ)ᴴ * y * t)))) =
      u * conj (weightMinors Λ j) / weightMinors μ w *
        (weightMinors Λ k * conj (weightMinors Λ k) / weightMinors μ y) *
          if ν = Λ then 1 else 0 := by sorry

private theorem New.eventually_forall_accretive_circleFactorization {o μ : n → ℤ}
    (ho : (-o).Injective) (hμ : IsKDominant 1 (-o) μ) (x : USign ε) :
    let S (y : Matrix n n ℂ) (k : maxCompactU ε) : Matrix n n ℂ := (k : Matrix n n ℂ)ᴴ * y * k
    ∀ᶠ b : USign ε in nhds 1, ∀ k : maxCompactU ε,
      (∀ j : maxCompactU ε, (S ((blockDiagPart ε x)⁻¹ * x) j * S b k).IsAccretive) ∧
      (S b k).IsAccretive ∧
      ∃ (A : ℂ → Matrix n n ℂ) (C : Matrix n n ℂ),
        IsCircleFactorization 1 (-o) μ (S b k) A C ∧
          ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompactU ε,
            (S ((blockDiagPart ε x)⁻¹ * x) j * A s).IsAccretive := by sorry

omit [DecidableEq n] in

private theorem New.exists_order_isKDominant_dotProduct_eq_natCast (hg : l.HasGap h) {ν : n → ℤ}
    (hν : IsKDominant ε (-l) ν) (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∃ (o : n → ℤ) (N : ℕ), o.Injective ∧ IsKDominant ε o ν ∧
      IsKDominant 1 (-o) (-paramAddRho l) ∧ (N : ℤ) = o ⬝ᵥ (ν - l.lowestKType) ∧
      (N = 0 ↔ ν = l.lowestKType) := by sorry

private theorem New.eventually_integral_conj_weightMinors_mul_dsCoeff (hg : l.HasGap h)
    (x : USign ε) {ν : n → ℤ} (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∀ᶠ b : USign ε in nhds 1,
      ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
        l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) *
          if ν = l.lowestKType then 1 else 0 := by sorry

private theorem New.integral_conj_weightMinors_mul_dsCoeff_eq_mul_ite (hg : l.HasGap h)
    (x b : USign ε) {ν : n → ℤ} (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
      l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) *
        if ν = l.lowestKType then 1 else 0 := by sorry

theorem New.integral_conj_weightMinors_lowestKType_mul_dsCoeff (hg : l.HasGap h) (x b : USign ε) :
    ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
      l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) := by sorry

theorem New.integral_conj_weightMinors_mul_dsCoeff_eq_zero (hg : l.HasGap h) (x b : USign ε)
    {ν : n → ℤ} (hν : IsKDominant ε (-l) ν) (h_cone : ν - l.lowestKType ∉ l.rootCone) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε = 0 := by sorry

end KTypeProjection
