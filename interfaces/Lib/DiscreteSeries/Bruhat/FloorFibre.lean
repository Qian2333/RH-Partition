import Lib.DiscreteSeries.Bruhat.ComplexPlace
import Lib.General.Measure.FibreMeasure

namespace New.Floors

open Matrix MeasureTheory Measure RealPlace FloorGroups

variable {𝔰 : Shape}

lemma inclMatrix_sumElim_mulVec {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι]
    (f : α → ι) (g : β → ι) (t : α → ℂ) (v : β → ℂ) :
    inclMatrix ℂ (Sum.elim f g) *ᵥ Sum.elim t v = inclMatrix ℂ f *ᵥ t + inclMatrix ℂ g *ᵥ v := by sorry

lemma leFibreMeasure_coords {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]
    [DecidableEq β] [DecidableEq ι] {f : α → ι} {g : β → ι} (hf : f.Injective)
    (hg : g.Injective) (h_compl : Set.range g = (Set.range f)ᶜ) (c : α → ℂ) :
    LeFibreMeasure volume volume (fun y : ι → ℂ ↦ y ∘ f) c
      (volume.map fun v : β → ℂ ↦ inclMatrix ℂ f *ᵥ c + inclMatrix ℂ g *ᵥ v) := by sorry

lemma involutive_oppositeIndex : (oppositeIndex (𝔰 := 𝔰)).Involutive := by sorry

lemma range_oppositeIndex_val (p : 𝔰.BesselIndex → Prop) :
    (Set.range fun i : Subtype p ↦ oppositeIndex i.1) =
      {i : 𝔰.BesselIndex | p (oppositeIndex i)} := by sorry

noncomputable def skewOfLevel (t : ℝ) : skewAdjoint ℂ :=
  ⟨(t / 2 : ℝ) * .I, by simp [skewAdjoint.mem_iff]⟩

@[fun_prop]
lemma continuous_skewOfLevel : Continuous skewOfLevel := by sorry

lemma measurePreserving_skewOfLevel :
    MeasurePreserving skewOfLevel ((2 : ENNReal)⁻¹ • volume) complexPlace.skewMeasure := by sorry

lemma skewUnitMul_eq_skewOfLevel (Γ : ℂ) (hΓ : star Γ = Γ) :
    Place.skewUnitMul Γ hΓ = skewOfLevel Γ.re := by sorry

lemma measurePreserving_half_add :
    MeasurePreserving (fun p : ℝ × skewAdjoint ℂ ↦ (p.1 / 2 + p.2 : ℂ))
      (((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure) volume := by sorry

lemma leFibreMeasure_quadricMeasure {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (hT : Tᴴ = T) (t₀ : ℝ) :
    LeFibreMeasure volume volume (fun v : Fin 2 ⊕ ι → ℂ ↦ (star v ⬝ᵥ planeSumGram T *ᵥ v).re) t₀
      ((2 : ENNReal)⁻¹ • Place.quadricMeasure T (skewOfLevel t₀)) := by sorry

lemma leFibreMeasure_floorQuadric (b : Fin 𝔰.n) (t₀ : ℝ) :
    LeFibreMeasure (floorVolume b) volume
      (fun y : 𝔰.BesselIndex → ℂ ↦ (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re) t₀
      ((2 : ENNReal)⁻¹ • (complexBasis 𝔰).floorQuadricMeasure b (skewOfLevel t₀)) := by sorry

lemma J₁_mulVec_apply_eq_oppositeIndex {i : 𝔰.BesselIndex} (hi : floorOf i < 𝔰.ϱ)
    (y : 𝔰.BesselIndex → ℂ) : (𝔰.J₁ *ᵥ y) i = y (oppositeIndex i) := by sorry

lemma leFibreMeasure_frameVector (b : Fin 𝔰.n) :
    LeFibreMeasure volume volume
      (fun y : 𝔰.BesselIndex → ℂ ↦
        (fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ (𝔰.J₁ *ᵥ y) i, (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re))
      (fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ 𝔰.J₁ i.1 (𝔰.besselFrame b),
        (𝔰.J₁ (𝔰.besselFrame b) (𝔰.besselFrame b)).re)
      ((2 : ENNReal)⁻¹ • (complexBasis 𝔰).floorQuadricMeasure b) := by sorry

noncomputable def dualPoint (a : Fin 𝔰.ϱ)
    (p : ℂ × ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ)) : 𝔰.BesselIndex → ℂ :=
  Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ p.2 + p.1 • Pi.single (.inl a) 1

@[fun_prop]
lemma continuous_dualPoint (a : Fin 𝔰.ϱ) : Continuous (dualPoint a) := by sorry

lemma re_form_dualPoint (a : Fin 𝔰.ϱ) (μ : ℂ) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) :
    (star (dualPoint a (μ, v)) ⬝ᵥ 𝔰.J₁ *ᵥ dualPoint a (μ, v)).re = 2 * μ.re +
      (star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v).re := by sorry

lemma leFibreMeasure_dualPoint (a : Fin 𝔰.ϱ) :
    LeFibreMeasure volume volume
      (fun (y : 𝔰.BesselIndex → ℂ) (i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a}) ↦
        (𝔰.J₁ *ᵥ y) i)
      (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ 𝔰.J₁ i.1 (eStar a))
      (volume.map (dualPoint a)) := by sorry

lemma re_skewAdjoint_complex (β : skewAdjoint ℂ) : (β : ℂ).re = 0 := by sorry

lemma lintegral_map_dualPoint (a : Fin 𝔰.ϱ)
    {q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) → ℂ} (_hq : Continuous q)
    {K : (𝔰.BesselIndex → ℂ) → ENNReal} (hK : Measurable K) :
    ∫⁻ y : 𝔰.BesselIndex → ℂ, K y ∂volume.map (dualPoint a) =
      ∫⁻ v : { i : 𝔰.BesselIndex // a + 1 ≤ floorOf i } → ℂ,
        ∫⁻ p : ℝ × skewAdjoint ℂ, K (dualPoint a (p.1 / 2 + p.2 - q v, v))
        ∂((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure := by sorry

lemma leFibreMeasure_heisenbergMeasure (a : Fin 𝔰.ϱ) :
    LeFibreMeasure (volume.map (dualPoint a)) volume
      (fun y : 𝔰.BesselIndex → ℂ ↦ (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re) 0
      ((2 : ENNReal)⁻¹ • (complexPlace.heisenbergMeasure a).map
        fun u : 𝔰.G₁ ↦ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ Pi.single (eStar a) 1) := by sorry

lemma leFibreMeasure_dualVector (a : Fin 𝔰.ϱ) :
    LeFibreMeasure volume volume
      (fun y : 𝔰.BesselIndex → ℂ ↦
        (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ (𝔰.J₁ *ᵥ y) i,
          (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re))
      (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ 𝔰.J₁ i.1 (eStar a), 0)
      ((2 : ENNReal)⁻¹ • (complexPlace.heisenbergMeasure a).map
        fun u : 𝔰.G₁ ↦ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ Pi.single (eStar a) 1) := by sorry

lemma inv_mconv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] : (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by sorry

instance : (volume.map (embedH (𝔰 := 𝔰))).IsInvInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (l : ℕ) : (complexPlace.heisenbergMeasure l : Measure 𝔰.G₁).IsInvInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰", "l"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Floors
