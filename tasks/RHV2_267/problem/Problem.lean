import Lib.General.NumberTheory.CoefficientRings
import Lib.PadicHodge.TateSen

namespace New.Period

open Filter Module Submodule LinearMap Fintype Finset Set RingHomClass FaithfulSMul

variable {p : ℕ} [ThePrime p] {Γ R T : Type*}
  {ι : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [OverGp Γ p]
  {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

noncomputable def evalOnBasis (b : Basis ι R T) : (T →ₛₗ[toRingHom γ] ℂ_[p]) ≃ₗ[ℂ_[p]] ι → ℂ_[p] :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ LinearMap.id.flip (b i)) <| by
    refine ⟨fun f g hfg ↦ b.ext (congrFun hfg), fun c ↦ ?_⟩

    let := γ.toAlgebra
    exact ⟨⟨(b.constr ℕ c).toAddHom, (b.constr ℕ c).map_smul'⟩, funext (b.constr_basis ℕ c)⟩

instance : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.3341691876._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (γ) in

lemma exists_algHom_lift [Algebra.IsAlgebraic ℤ_[p] R] :
    ∃ δ : R →ₐ[ℤ_[p]] PadicAlgCl p, ∀ r : R, γ r = δ r := by sorry

lemma mem_hodgeTateMaps_of_span [Algebra.IsAlgebraic ℤ_[p] R] {ι : Sort*} {s : ι → T}
    (hs : span R (Set.range s) = ⊤) {f : T →ₛₗ[toRingHom γ] ℂ_[p]} {u : ℤ}
    (h_gen : ∀ i : ι,
      ∀ᶠ g : Γ in nearOne Γ, f (ρ g (s i)) = (χ g ^ (-u)).val • toGp g • f (s i)) :
    f ∈ hodgeTateMaps ρ γ u := by sorry

variable [F : Module.Finite R T]

instance : Module.Finite ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p]) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.4001878339._hygCtx._hyg.5", "R", "T", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.4001878339._hygCtx._hyg.15", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.4001878339._hygCtx._hyg.18", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.4001878339._hygCtx._hyg.21", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.4001878339._hygCtx._hyg.25", "γ", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma hodgeTateMaps.mem_span_same_weight {k : ι → ℤ} {f : ι → T →ₛₗ[toRingHom γ] ℂ_[p]}
    (hf : ∀ i : ι, f i ∈ hodgeTateMaps ρ γ (k i)) {u : ℤ} {φ : T →ₛₗ[toRingHom γ] ℂ_[p]}
    (hφ : φ ∈ hodgeTateMaps ρ γ u) (hφ_span : φ ∈ span ℂ_[p] (Set.range f)) :
    φ ∈ span (PadicAlgCl p) (f '' {i : ι | k i = u}) := by sorry

instance finite_hodgeTateMaps (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps ρ γ u) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.5", "Γ", "R", "T", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.12", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.15", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.18", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.21", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.25", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateForms.1963914415._hygCtx._hyg.32", "ρ", "γ", "F", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma hasJumps_of_basis [Fintype ι] {u : ι → ℤ} {b : Basis ι ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p])}
    (hb_mem : ∀ i : ι, b i ∈ hodgeTateMaps ρ γ (u i)) :
    HasJumps ρ γ (univ.val.map u) := by sorry

end New.Period
