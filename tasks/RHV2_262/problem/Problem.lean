import Lib.DiscreteSeries.Bessel.Basic
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives

section UnipotentMeasure

namespace New.RealPlace

open Matrix MeasureTheory Measure ENNReal BesselIndex Norms.L2Operator Subgroup Fintype Complex
  Function Finset Floors.FloorGroups Fin

variable {𝔰 : Shape}

lemma mem_besselU0_iff_apply {u : 𝔰.G₁} :
    u ∈ besselU0 ↔ ∀ i j : 𝔰.BesselIndex, level j ≤ level i ∨ j ∈ Set.range 𝔰.besselFrame →
      u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j := by sorry

@[fun_prop]
lemma continuous_embedH : Continuous (embedH (𝔰 := 𝔰)) := by sorry

class IsUnimodularHaar {S : Subgroup 𝔰.G₁} (ν : Measure S) : Prop extends ν.IsHaarMeasure,
  ν.IsMulRightInvariant, ν.IsInvInvariant, SigmaFinite ν, HasCutoff ν 𝔰.G₁

theorem exists_dilation {T : ℝ} (hT : 1 ≤ T) :
    ∃ d : 𝔰.G₁,

      (∀ (u : 𝔰.G₁) (i j : 𝔰.BesselIndex),
        (d⁻¹ * u * d).val.val i j = T ^ (level i - level j : ℤ) * u.val.val i j) ∧

      ∀ u ∈ besselU, ‖(d⁻¹ * u * d).val.val‖ ≤ 1 + 𝔰.r ^ 2 * (‖u.val.val‖ / T) := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma measurePreserving_conj_bessel {S : Subgroup 𝔰.G₁} {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {μ : Measure S} {s : (𝔰.middleGram (1 : ℂ)).G} [IsHaarMeasure μ]
    (h_norm : besselS ≤ normalizer S) (hs : s ∈ besselS) :
    MeasurePreserving (fun u : S ↦ ⟨s * u.val * s⁻¹, (h_norm hs u).mp u.2⟩) μ μ := by sorry

open scoped Classical in

theorem exists_measurePreserving_freeEntries {S : Subgroup 𝔰.G₁}
    {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    {g : 𝔰.G₁} (hg : g ∈ besselU) :
    ∃ T : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) → (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving T ∧ ∀ u ∈ S, freeEntries p (u * g) = T (freeEntries p u) := by sorry

open scoped Classical in

theorem IsUnimodularHaar.of_freeEntries {S : Subgroup 𝔰.G₁}
    {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    (h_norm : besselS ≤ normalizer S.carrier) (h_le : S ≤ besselU) {ν : Measure S}
    (h_inj : Injective fun u : S ↦ freeEntries p u)
    (hν : MeasurePreserving (fun u : S ↦ freeEntries p u) ν) :
    IsUnimodularHaar ν := by sorry

@[fun_prop]
lemma continuous_unipotentOf : Continuous (unipotentOf (𝔰 := 𝔰)) := by sorry

@[fun_prop]
theorem continuous_liftUnitriangular : Continuous (liftUnitriangular (𝔰 := 𝔰)) := by sorry

lemma isFreeEntry_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry (a, i) ↔ ¬level i ≤ level (.inl a : 𝔰.BesselIndex) ∧ level i < 2 * 𝔰.ϱ - a := by sorry

lemma isFreeEntry₀_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry₀ (a, i) ↔
      ¬(level i ≤ level (Sum.inl a : 𝔰.BesselIndex) ∨ i ∈ Set.range 𝔰.besselFrame) ∧
        level i < 2 * 𝔰.ϱ - a := by sorry

open scoped Classical in

lemma sum_isFreeEntry₀_add_sum_diag (w : Fin 𝔰.ϱ × 𝔰.BesselIndex → ℝ) (y : Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ)
    (h_pair : ∀ a b : Fin 𝔰.ϱ, a < b → w (a, eStar b) = y b a + y a b) :
    ∑ x : Subtype IsFreeEntry₀, w x.val + ∑ a : Fin 𝔰.ϱ, y a a =
      ∑ a : Fin 𝔰.ϱ, ∑ i : 𝔰.κ, w (a, 𝔰.indexX₀ i) + ∑ a : Fin 𝔰.ϱ, ∑ b : Fin 𝔰.ϱ, y b a := by sorry

open scoped Classical in

lemma exists_measurePreserving_linearEquiv_freeEntries :
    ∃ E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving E ∧
      ∀ q : 𝔰.UnipotentParams, E q = freeEntries IsFreeEntry₀
        (𝔰.isotropicCols * (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ)) := by sorry

open scoped Classical in

lemma exists_freeEntries_unipotentOf_eq_shear :
    ∃ (E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))
      (c : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ),
      MeasurePreserving E ∧ Continuous c ∧
      ∀ q : 𝔰.UnipotentParams,
        freeEntries IsFreeEntry₀ (unipotentOf q : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
          E (q.1, q.2 + c q.1) := by sorry

theorem injective_freeEntries_besselU0 :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by sorry

open scoped Classical in

theorem measurePreserving_freeEntries_besselHaar₀ :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar₀ := by sorry

open scoped Classical in

theorem injective_measurePreserving_freeEntries₀ :
    (Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) ∧
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar₀ := by sorry

instance isUnimodularHaar_besselHaar₀ : IsUnimodularHaar 𝔰.besselHaar₀ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem injective_freeEntries_besselU :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by sorry

open scoped Classical in

lemma exists_measurableEquiv_freeEntries_eq_prod :
    ∃ regroup : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) ≃ᵐ
        UpperEntries 𝔰.n × (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving regroup ∧
      ∀ M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ, regroup (freeEntries IsFreeEntry M) =
        (fun y : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2} ↦
          M (𝔰.besselFrame y.val.1) (𝔰.besselFrame y.val.2), freeEntries IsFreeEntry₀ M) := by sorry

open scoped Classical in

theorem measurePreserving_freeEntries_besselHaar :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) 𝔰.besselHaar := by sorry

instance : IsUnimodularHaar 𝔰.besselHaar := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def eichlerMatrix (ω : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ) (μ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + 𝔰.isotropicCols * ωᴴ * 𝔰.definiteColsᴴ - 𝔰.definiteCols * ω * 𝔰.dualColsᴴ -
    𝔰.isotropicCols * μ * 𝔰.dualColsᴴ

lemma eichlerMatrix_mul (ω ω' : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ) (μ μ' : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    eichlerMatrix ω μ * eichlerMatrix ω' μ' = eichlerMatrix (ω + ω') (μ + μ' + ωᴴ * ω') := by sorry

lemma coe_unipotentOf_eq_eichlerMatrix (q : 𝔰.UnipotentParams) :
    (unipotentOf q).val.val = eichlerMatrix q.1ᴴ ((2⁻¹ : ℂ) • (q.1 * q.1ᴴ) - skewOfReal q.2) := by sorry

def eichlerVectors (u : 𝔰.G₁) : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.definiteColsᴴ * u.val.val * 𝔰.dualCols)

def eichlerScalars (u : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.isotropicColsᴴ * u.val.val * 𝔰.dualCols)

@[fun_prop]
lemma continuous_eichlerVectors : Continuous (eichlerVectors (𝔰 := 𝔰)) := by sorry

@[fun_prop]
lemma continuous_eichlerScalars : Continuous (eichlerScalars (𝔰 := 𝔰)) := by sorry

section

variable {u : 𝔰.G₁} {ω : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ} {μ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}

lemma eichlerVectors_eq_of_coe_eq (hu : u.val.val = eichlerMatrix ω μ) : eichlerVectors u = ω := by sorry

lemma eichlerScalars_eq_of_coe_eq (hu : u.val.val = eichlerMatrix ω μ) : eichlerScalars u = μ := by sorry

end

lemma eichlerVectors_unipotentOf (q : 𝔰.UnipotentParams) : eichlerVectors (unipotentOf q) = q.1ᴴ := by sorry

lemma eichlerScalars_unipotentOf (q : 𝔰.UnipotentParams) :
    eichlerScalars (unipotentOf q) = (2⁻¹ : ℂ) • (q.1 * q.1ᴴ) - skewOfReal q.2 := by sorry

lemma coe_eq_eichlerMatrix_of_mem_besselU0 {u : 𝔰.G₁} (hu : u ∈ besselU0) :
    u.val.val = eichlerMatrix (eichlerVectors u) (eichlerScalars u) := by sorry

lemma coe_mul_eq_eichlerMatrix {u v : 𝔰.G₁} (hu : u ∈ besselU0) (hv : v ∈ besselU0) :
    (u * v).val.val = eichlerMatrix (eichlerVectors u + eichlerVectors v)
      (eichlerScalars u + eichlerScalars v + (eichlerVectors u)ᴴ * eichlerVectors v) := by sorry

def homogeneousBall (ρ : ℝ) : Set (𝔰.middleGram (1 : ℂ)).besselU0 :=
  {u : besselU0 (T := 𝔰.middleGram (1 : ℂ)) |
    ‖eichlerVectors (u : 𝔰.G₁)‖ ≤ ρ ∧ ‖eichlerScalars (u : 𝔰.G₁)‖ ≤ ρ ^ 2}

lemma isClosed_homogeneousBall (ρ : ℝ) : IsClosed (homogeneousBall (𝔰 := 𝔰) ρ) := by sorry

lemma mul_mem_homogeneousBall {ρ ρ' : ℝ} {u v : (𝔰.middleGram (1 : ℂ)).besselU0}
    (hu : u ∈ homogeneousBall ρ) (hv : v ∈ homogeneousBall ρ') :
    u * v ∈ homogeneousBall (ρ + ρ') := by sorry

theorem besselHaar₀_homogeneousBall {ρ : ℝ} (hρ : 0 < ρ) :
    𝔰.besselHaar₀ (homogeneousBall ρ) =
      .ofReal (ρ ^ (2 * 𝔰.ϱ * (𝔰.k + 𝔰.ϱ))) * 𝔰.besselHaar₀ (homogeneousBall 1) := by sorry

lemma besselHaar₀_homogeneousBall_ne_zero {ρ : ℝ} (hρ : 0 < ρ) :
    𝔰.besselHaar₀ (homogeneousBall ρ) ≠ 0 := by sorry

lemma mem_homogeneousBall_of_norm_le {t : ℝ} {u : (𝔰.middleGram (1 : ℂ)).besselU0}
    (hu : ‖(u : 𝔰.G₁).val.val‖ ≤ t) : u ∈ homogeneousBall t := by sorry

lemma norm_le_of_mem_homogeneousBall {ρ : ℝ} {u : (𝔰.middleGram (1 : ℂ)).besselU0}
    (hu : u ∈ homogeneousBall ρ) : ‖(u : 𝔰.G₁).val.val‖ ≤ (1 + ρ) ^ 2 := by sorry

lemma isCompact_homogeneousBall (ρ : ℝ) : IsCompact (homogeneousBall (𝔰 := 𝔰) ρ) := by sorry

lemma besselHaar₀_homogeneousBall_add_le {t : ℝ} (ht : 0 < t) :
    𝔰.besselHaar₀ (homogeneousBall (𝔰.r ^ 2 * t + t)) ≤
      3 * 𝔰.besselHaar₀ (homogeneousBall (𝔰.r ^ 2 * t)) := by sorry

open scoped Pointwise in

lemma mem_homogeneousBall_of_mul_mem_smul {ρ T : ℝ} {u : (𝔰.middleGram (1 : ℂ)).besselU0}
    {y : 𝔰.G₁} (hy : ‖y.val.val‖ ≤ T)
    (huy : (u : 𝔰.G₁) * y ∈ homogeneousBall (𝔰 := 𝔰) ρ • {g : 𝔰.G₁ | ‖g.val.val‖ ≤ T}) :
    u ∈ homogeneousBall (ρ + T ^ 2) := by sorry

structure IsTube (T : ℝ) (B : Set 𝔰.G₁) (Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0) : Prop where

  isCompact : IsCompact B

  measurableSet : MeasurableSet Ω

  measure_ne_zero : 𝔰.besselHaar₀ Ω ≠ 0

  measure_ne_top : 𝔰.besselHaar₀ Ω ≠ ∞

  norm_le : ∀ y ∈ B, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T ^ 10

  mul_mem : ∀ u ∈ Ω, ∀ y : 𝔰.G₁,
    ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T → (u : 𝔰.G₁) * y ∈ B

  measure_slice_le : ∀ y : 𝔰.G₁,
    𝔰.besselHaar₀ {u : (𝔰.middleGram (1 : ℂ)).besselU0 | (u : 𝔰.G₁) * y ∈ B} ≤
      3 * 𝔰.besselHaar₀ Ω

lemma IsTube.lintegral_indicator_le {T : ℝ} {B : Set 𝔰.G₁}
    {Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0} (h_tube : IsTube T B Ω) (y : 𝔰.G₁) :
    ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, B.indicator 1 ((u : 𝔰.G₁) * y) ∂𝔰.besselHaar₀ ≤
      3 * 𝔰.besselHaar₀ Ω := by sorry

open scoped Pointwise in

theorem exists_tube {T : ℝ} (hT : 8 * 𝔰.r ≤ T) :
    ∃ (B : Set 𝔰.G₁) (Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0), IsTube T B Ω := by sorry

end New.RealPlace

end UnipotentMeasure

section RealMeasures

open MeasureTheory

instance New.sigmaFinite_G₁ {𝔰 : Shape} {μ : Measure 𝔰.G₁} [μ.IsHaarMeasure] : SigmaFinite μ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰", "μ", "inst._@.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure.2020506829._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end RealMeasures
