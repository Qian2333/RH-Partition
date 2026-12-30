import Lib.General.Measure.IdempotentKernel

section QuotientMeasureDefs

open MeasureTheory Measure

variable {H X G : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H)
  (μ : Measure X) [Group G] (N : Subgroup G)

@[to_additive]
abbrev Subgroup.IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ N, γ * g ∈ C

@[simp]
abbrev Subgroup.FixesLeft {W : Sort*} (F : G → W) : Prop := ∀ γ ∈ N, ∀ g : G, F (γ * g) = F g

namespace New

@[to_additive IsAddCutoff]
def IsCutoff (β : X → ENNReal) : Prop := Measurable β ∧ ∀ x : X, ∫⁻ h : H, β (h • x) ∂ν = 1

@[to_additive chosenAddCutoff]
noncomputable abbrev chosenCutoff : X → ENNReal := Classical.epsilon (IsCutoff ν)

@[to_additive addOrbitMeasure]
noncomputable abbrev orbitMeasure : Measure X := μ.withDensity (chosenCutoff ν)

@[to_additive HasAddCutoff]
abbrev HasCutoff (X : Type*) [MeasurableSpace X] [SMul H X] : Prop :=
  Fact (∃ β : X → ENNReal, IsCutoff (X := X) ν β)

@[to_additive isAddCutoff_chosenAddCutoff]
lemma isCutoff_chosenCutoff [h_cutoff : HasCutoff ν X] :
    IsCutoff ν (chosenCutoff ν : X → ENNReal) := by sorry

@[to_additive measurable_chosenAddCutoff]
lemma measurable_chosenCutoff [HasCutoff ν X] : Measurable (chosenCutoff ν : X → ENNReal) := by sorry

@[to_additive lintegral_chosenAddCutoff_vadd]
lemma lintegral_chosenCutoff_smul [HasCutoff ν X] (x : X) :
    ∫⁻ h : H, chosenCutoff ν (h • x) ∂ν = 1 := by sorry

@[to_additive]
instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

@[to_additive]
instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

@[to_additive]
noncomputable abbrev _root_.Subgroup.quotMeasure [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Measure G :=
  orbitMeasure (@count N _) μ

end New

end QuotientMeasureDefs

section QuotientMeasure

open MeasureTheory Measure ProbabilityTheory

variable {H X W Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W]
  {F : X → Y} {f : X → W}

namespace New

to_additive_name_hint Quot AddQuot

@[to_additive identDistrib_addOrbitMeasure_of_unfold]
lemma identDistrib_orbitMeasure_of_unfold [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H}
    {μ : Measure X} {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L}
    [SFinite ρ] [c : HasCutoff ν X] {σ : L → H} (hσ_pres : MeasurePreserving σ ρ ν) {T : Z → X}
    {m : Measure Z} [SFinite m]
    (h_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F)
    (hT : Measurable T) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m := by sorry

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal}

@[to_additive]
instance {S : Subgroup H} : MeasurableSMul₂ S X := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["H", "X", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2339344344._hygCtx._hyg.6", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2339344344._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2339344344._hygCtx._hyg.36", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2339344344._hygCtx._hyg.39", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2339344344._hygCtx._hyg.46", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[to_additive]
lemma measurePreserving_smul_prod (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x : X ↦ ∫⁻ h : H, β (h • x) ∂ν.inv) := by sorry

@[to_additive]
lemma IsCutoff.measurePreserving [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by sorry

lemma identDistrib_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β) (hF : Measurable F)
    (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (orbitMeasure ν μ) (μ.withDensity β) := by sorry

lemma IsCutoff.ae_cutoff_lt_top [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    ∀ᵐ x : X ∂μ, β x < ⊤ := by sorry

lemma IsCutoff.integral_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β)
    (h_inv : ∀ (h : H) (y : X), f (h • y) = f y) (hf : Measurable f := by fun_prop) :
    ∫ y : X, f y ∂orbitMeasure ν μ = ∫ y : X, (β y).toReal • f y ∂μ := by sorry

@[to_additive measurePreserving_addOrbitMeasure]
lemma measurePreserving_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((orbitMeasure ν μ).prod ν) μ := by sorry

lemma dense_of_ae_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] [TopologicalSpace X]
    [BorelSpace X] [μ.IsOpenPosMeasure]
    {p : X → Prop} (h_stable : ∀ (h : H) (x : X), p x → p (h • x))
    (h_ae : ∀ᵐ x : X ∂orbitMeasure ν μ, p x) :
    Dense {x : X | p x} := by sorry

@[to_additive lintegral_addOrbitMeasure_lintegral]
lemma lintegral_orbitMeasure_lintegral [IsInvInvariant ν] [c : HasCutoff ν X] {f : X → ENNReal}
    (hf : Measurable f) :
    ∫⁻ x : X, ∫⁻ h : H, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x : X, f x ∂μ := by sorry

end New

end QuotientMeasure

section CutoffExistence

open MeasureTheory Measure Set ENNReal

namespace New

variable {I H X G : Type*} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

lemma measurePreserving_count (e : I ≃ H) : MeasurePreserving e count count := by sorry

lemma integral_count_eq_tsum (f : I → ℂ) : ∫ x : I, f x ∂count = ∑' x : I, f x := by sorry

lemma tsum_toReal_smul_of_tsum_eq_one {I : Type*} {f : I → ℝ≥0∞} (h : ∑' x : I, f x = 1) (z : ℂ) :
    ∑' x : I, (f x).toReal • z = z := by sorry

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

open scoped Classical in

@[to_additive hasAddCutoff_of_proper]
instance hasCutoff_of_proper [TopologicalSpace X] [c : SigmaCompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] [ProperSMul H X] [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    HasCutoff ν X := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["H", "X", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.24", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.37", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.40", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.44", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.47", "ν", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.53", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.57", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.60", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.63", "c", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.68", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.71", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.74", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.78", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4168413344._hygCtx._hyg.81"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[to_additive
]
instance [DiscreteTopology H] : IsHaarMeasure (count (α := H)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["H", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.21", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.37", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.44", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.60", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2586864651._hygCtx._hyg.63"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G where
  toFun := fun (q, u) ↦ u * q.out⁻¹
  invFun γ :=

    (↑γ⁻¹, ⟨γ⁻¹⁻¹ * (↑γ⁻¹ : G ⧸ N).out, QuotientGroup.eq.1 (↑γ⁻¹ : G ⧸ N).out_eq.symm⟩)
  left_inv x := by aesop
  right_inv x := by aesop

omit [TopologicalSpace G] in
lemma cosetProdEquiv_apply (q : G ⧸ N) (u : N) :
    cosetProdEquiv N (q, u) = (u : G) * q.out⁻¹ := by sorry

omit [TopologicalSpace G] in

lemma cosetProdEquiv_symm_apply_fst (γ : G) :
    ((cosetProdEquiv N).symm γ).1 = ((γ⁻¹ : G) : G ⧸ N) := by sorry

omit [TopologicalSpace G] in

lemma cosetProdEquiv_symm_apply_snd (γ : G) :
    (((cosetProdEquiv N).symm γ).2 : G) = γ * ((γ⁻¹ : G) : G ⧸ N).out := by sorry

instance : DiscreteTopology (Γ.subgroupOf N) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3147360998._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3147360998._hygCtx._hyg.27", "Γ", "N", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3147360998._hygCtx._hyg.34"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : DiscreteTopology ↥(Γ ⊓ N) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1134036172._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1134036172._hygCtx._hyg.27", "Γ", "N", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1134036172._hygCtx._hyg.34"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

@[to_additive]
instance : Countable Γ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3720211794._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3720211794._hygCtx._hyg.27", "Γ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3720211794._hygCtx._hyg.34", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3720211794._hygCtx._hyg.69"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : SecondCountableTopology N := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "X", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2538190156._hygCtx._hyg.83", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2538190156._hygCtx._hyg.86", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2538190156._hygCtx._hyg.92", "N"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance locallyCompactSpace_of_isClosed [hN : IsClosed (X := X) N] : LocallyCompactSpace N := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "X", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2784932272._hygCtx._hyg.83", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2784932272._hygCtx._hyg.89", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2784932272._hygCtx._hyg.92", "N", "hN"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[to_additive addCutoff]
instance hasCutoff_count : HasCutoff (count (α := Γ)) G := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.27", "Γ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.34", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.63", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.66", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.69", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.72", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.75", "inst._@.Lib.Adelic.QuotientMeasure.Basic.4288111955._hygCtx._hyg.78"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma quotMeasure_bot : Subgroup.quotMeasure ⊥ μ = μ := by sorry

lemma integrable_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) := by sorry

lemma integral_quotMeasure_tsum_eq {f : G → ℂ} (hf : Integrable f μ) :
    ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ := by sorry

lemma integral_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) ∧
      ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ := by sorry

end New

end CutoffExistence

section QuotientTransport

open MeasureTheory ProbabilityTheory New

variable {H X H' Y Z : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace H']
  [MeasurableSpace Y] [MeasurableSpace Z] [Group H] [MulAction H X] [MeasurableInv H]
  [MeasurableSMul₂ H X] {ν : Measure H} [SFinite (α := H) ν] [ν.IsInvInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]

@[to_additive identDistrib_addOrbitMeasure_comp]
lemma New.identDistrib_orbitMeasure_comp [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'}
    {μ' : Measure Y} [HasCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (h_equiv : ∀ (a : H) (x : X), T (a • x) = (σ a : H') • T x)
    {F : Y → Z} (hF_inv : ∀ (a : H') (y : Y), F (a • y) = F y) (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (T x)) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := by sorry

lemma New.identDistrib_orbitMeasure_mul_right [Group X] [MeasurableMul₂ X] [IsScalarTower H X X]
    [μ.IsMulRightInvariant] (g : X) {F : X → Z} (hF_inv : ∀ (h : H) (y : X), F (h • y) = (F y : Z))
    (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (x * g)) F (orbitMeasure ν μ) (orbitMeasure ν μ) := by sorry

end QuotientTransport

section Unimodular

open MeasureTheory Set Measure NeZero

namespace New

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

@[to_additive ne_addQuot]
instance : NeZero (Γ.quotMeasure μ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.3", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.6", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.12", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.18", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.21", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.24", "μ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.29", "Γ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.2862335356._hygCtx._hyg.34"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isMulRightInvariant_of_finite_covolume (_h_finite : IsFiniteMeasure (Γ.quotMeasure μ)) :
    IsMulRightInvariant μ := by sorry

instance [CompactSpace G] : IsMulRightInvariant μ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.3", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.6", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.12", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.18", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.21", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.24", "μ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.29", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1393066320._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [IsMulRightInvariant μ] : IsInvInvariant μ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.3", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.6", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.9", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.12", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.15", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.21", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.24", "μ", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.29", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3758663258._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (μ)

@[to_additive isFiniteMeasure_addOrbitMeasure]
lemma isFiniteMeasure_quotMeasure_of_cocompact :
    Γ.IsCocompact → IsFiniteMeasure (Γ.quotMeasure μ) := by sorry

omit [T2Space G] in

lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν : Measure G} [SFinite ν]
    (_hν : ν.IsMulRightInvariant) :
    ∃ d : ENNReal, ν = d • μ := by sorry

end New

end Unimodular

namespace New

section PeriodicMean

variable {B A : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  (B₀ : AddSubgroup B) [CompactSpace (B ⧸ B₀)]
  (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

def IsContPeriodic : Prop := Continuous F ∧ ∀ᵉ (γ ∈ B₀) (x : B), F (γ + x) = F x

scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _

open IsDualFamily MeasureTheory QuotientAddGroup Function

instance : BorelSpace (B ⧸ B₀) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["B", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3566539281._hygCtx._hyg.4", "inst._@.Lib.Adelic.QuotientMeasure.Basic.3566539281._hygCtx._hyg.7", "B₀"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsProbabilityMeasure (α := B ⧸ B₀) (Measure.addHaarMeasure ⊤) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["B", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1252274039._hygCtx._hyg.4", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1252274039._hygCtx._hyg.7", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1252274039._hygCtx._hyg.10", "B₀", "inst._@.Lib.Adelic.QuotientMeasure.Basic.1252274039._hygCtx._hyg.15"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def quotMean : ℂ := ∫ q : B ⧸ B₀, F q.out ∂Measure.addHaarMeasure ⊤

lemma norm_quotMean_le {F : B → ℂ} {C : ℝ} (h : ∀ x : B, ‖F x‖ ≤ C) : ‖quotMean B₀ F‖ ≤ C := by sorry

variable {B₀ F}

@[simp]
lemma quotMean_const_mul (c : ℂ) (F : B → ℂ) :
    quotMean B₀ (fun x : B ↦ c * F x) = c * quotMean B₀ F := by sorry

@[simp]
lemma quotMean_const (c : ℂ) : quotMean B₀ (fun _ : B ↦ c) = c := by sorry

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in

lemma IsContPeriodic.apply_out_mk (h : IsContPeriodic B₀ F) (x : B) :
    F (mk x : B ⧸ B₀).out = F x := by sorry

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in

lemma IsContPeriodic.continuous_out (h : IsContPeriodic B₀ F) :
    Continuous fun q : B ⧸ B₀ ↦ F q.out := by sorry

lemma IsContPeriodic.integrable_out (h : IsContPeriodic B₀ F) :
    Integrable (fun q : B ⧸ B₀ ↦ F q.out) (Measure.addHaarMeasure ⊤) := by sorry

lemma quotMean_translate (h : IsContPeriodic B₀ F) (a : B) :
    quotMean B₀ (fun x : B ↦ F (x + a)) = quotMean B₀ F := by sorry

lemma quotMean_quotMean (h : IsContPeriodic B₀ F) [SecondCountableTopology A] {A' : Type*}
    [AddCommGroup A'] [TopologicalSpace A'] [IsTopologicalAddGroup A'] (A₁ : AddSubgroup A')
    [CompactSpace (A' ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ)
    (h₀ : ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
    quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b))) = quotMean B₀ F := by sorry

lemma quotMean_comp (h : IsContPeriodic B₀ F) (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ)
    (hφ : Continuous φ := by
      simp
      fun_prop) :
    quotMean A₀ (fun a : A ↦ F (φ a)) = quotMean B₀ F := by sorry

end PeriodicMean

section PeriodicUnfolding

open MeasureTheory Measure QuotientAddGroup IsDualFamily

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B] (B₀ : AddSubgroup B)
  (μ : Measure B) [CompactSpace (B ⧸ B₀)] [DiscreteTopology B₀] [μ.IsAddHaarMeasure]
  [IsFiniteMeasure (B₀.quotMeasure μ)]

lemma average_quotMeasure_eq_quotMean {F : B → ℂ} (hF : IsContPeriodic B₀ F) :
    ⨍ x : B, F x ∂B₀.quotMeasure μ = quotMean B₀ F := by sorry

lemma quotMean_tsum_eq_integral {F G : B → ℂ} (hF : Integrable F μ) (hG : IsContPeriodic B₀ G)
    (h_sum : ∀ x : B, HasSum (fun γ : B₀ ↦ (F (γ +ᵥ x) : ℂ)) (G x)) :
    quotMean B₀ G = ((B₀.quotMeasure μ).real Set.univ)⁻¹ • ∫ x : B, F x ∂μ := by sorry

end PeriodicUnfolding

end New
