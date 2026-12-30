import Lib.Adelic.TraceFormula.TestFunction
import Lib.DiscreteSeries.Haar.CayleyChart

open Set Topology Filter MeasureTheory Pointwise

namespace New

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).1 x = f.1 ((j g)⁻¹ * x * j g) := by sorry

instance TestFunction.isSmoothRep_conjugate [WeaklyLocallyCompactSpace G] (j : Γ →ₜ* G) :
    IsSmoothRep (conjugate j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "Γ", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.4", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.7", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.10", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.13", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.16", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.19", "inst._@.Lib.Adelic.TraceFormula.FibreIntegral.1227044536._hygCtx._hyg.22", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.1 x := by sorry

lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.1 := by sorry

lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.1 := by sorry

lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.1 μ := by sorry

variable [T2Space Y] [T2Space Z]

def TestFunction.tensor (a : TestFunction Y) (b : TestFunction Z) : TestFunction (Y × Z) :=
  ⟨fun p : Y × Z ↦ a.1 p.1 * b.1 p.2,
    ((isLocallyConstant a).comp_continuous continuous_fst).mul
      ((isLocallyConstant b).comp_continuous continuous_snd),
    HasCompactSupport.intro ((hasCompactSupport a).isCompact.prod (hasCompactSupport b).isCompact)
      fun p hp ↦ by
      rcases not_and_or.1 hp with ha | hb
      · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hb, mul_zero],
    subset_univ _⟩

lemma TestFunction.tensor_apply (a : TestFunction Y) (b : TestFunction Z) (y : Y) (z : Z) :
    (tensor a b).1 (y, z) = a.1 y * b.1 z := by sorry

def TestFunction.partialApply (Ψ : TestFunction (Y × Z)) (y : Y) : TestFunction Z :=
  ⟨fun z : Z ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.snd (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_snd⟩

lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.1 (y, z)) μ := by sorry

noncomputable def TestFunction.setIndicator {V : Set Y} (hV_open : IsOpen V)
    (hV_compact : IsCompact V) : TestFunction Y :=
  ⟨V.indicator 1,
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant,
    HasCompactSupport.intro hV_compact fun _ hy ↦ indicator_of_notMem hy _, subset_univ _⟩

lemma TestFunction.setIndicator_apply {V : Set Y} (hV_open : IsOpen V) (hV_compact : IsCompact V)
    (y : Y) : (setIndicator hV_open hV_compact).1 y = V.indicator 1 y := by sorry

end Space

section Extension

lemma exists_isCompact_isOpen_superset_subset {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {S U : Set G} (hS : IsCompact S)
    (hU : IsOpen U) (hSU : S ⊆ U) : ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ S ⊆ V ∧ V ⊆ U := by sorry

lemma exists_isCompact_isOpen_preimage_eq {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    {A : Set C} (hA_open : IsOpen A) (hA_compact : IsCompact A) :
    ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ ∀ x : C, (x : G) ∈ V ↔ x ∈ A := by sorry

theorem TestFunction.exists_extension {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    (F : TestFunction C) : ∃ f : TestFunction G, ∀ x : C, f.1 x = F.1 x := by sorry

end Extension

open New.TestFunction

structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where

  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f

  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.1 y = 0) → I f = 0

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ} [WeaklyLocallyCompactSpace G]
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f := by sorry

lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).1 (x * j (κ i)) = 0 := by sorry

end Mean

section Haar

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {Y : Type} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Γ] [T2Space Y] in

lemma TestFunction.exists_isOpen_subgroup_forall_mul_right_eq (Ψ : TestFunction (Γ × Y)) :
    ∃ S : Subgroup Γ, IsOpen (S : Set Γ) ∧
      ∀ o ∈ S, ∀ (g : Γ) (y : Y), Ψ.1 (g * o, y) = Ψ.1 (g, y) := by sorry

lemma TestFunction.exists_eq_sum_tensor {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ))
    (hK_compact : IsCompact (K : Set Γ)) (Ψ : TestFunction (Γ × Y)) :
    ∃ (O : Subgroup Γ) (hO_open : IsOpen (O : Set Γ)) (hO_compact : IsCompact (O : Set Γ))
      (cosets : Finset (Γ ⧸ O)) (ψ : Γ ⧸ O → TestFunction Y),
      Ψ = ∑ q ∈ cosets, tensor (translate (q.out, 1) (indicator hO_open hO_compact)) (ψ q) := by sorry

theorem TestFunction.map_eq_zero_of_integral_eq_zero [MeasurableSpace Γ] [BorelSpace Γ]
    {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {X : Set Y} {Λ : TestFunction (Γ × Y) →ₗ[ℂ] ℂ}
    (h_left : ∀ (a : Γ) (Ψ Ψ' : TestFunction (Γ × Y)),
      (∀ (g : Γ) (y : Y), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) → Λ Ψ' = Λ Ψ)
    (h_zero : ∀ Ψ : TestFunction (Γ × Y), (∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) → Λ Ψ = 0)
    {Ψ : TestFunction (Γ × Y)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0) : Λ Ψ = 0 := by sorry

end Haar

structure IsSlice (j : Γ →ₜ* G) (H : Subgroup Γ) (C X : Set G) : Prop where

  isClosed_subgroup : IsClosed (H : Set Γ)

  isClosed : IsClosed C

  mem_iff : ∀ x : G, x ∈ C ↔ ∃ g : Γ, (j g)⁻¹ * x * j g ∈ X

  conj_mem_iff : ∀ y ∈ X, ∀ g : Γ, (j g)⁻¹ * y * j g ∈ X ↔ g ∈ H

  eventually_exists_conj_mem :
    ∀ O ∈ 𝓝 (1 : Γ), ∀ y ∈ X, ∀ᶠ x : G in 𝓝[C] y, ∃ o ∈ O, (j o)⁻¹ * x * j o ∈ X

omit [IsTopologicalGroup G] [T2Space G] in

lemma IsSlice.conj_mem {j : Γ →ₜ* G} {H : Subgroup Γ} {C X : Set G} (hX : IsSlice j H C X) {x : G}
    (hx : x ∈ C) (a : Γ) : (j a)⁻¹ * x * j a ∈ C := by sorry

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

noncomputable def fibreIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ∂ν

def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.1 (j g * y * (j g)⁻¹) = fibreIntegral j ν Ψ g y

variable {j : Γ →ₜ* G} {H : Subgroup Γ} {ν : Measure H} {C X : Set G}
  {Ψ Ψ' : TestFunction (Γ × G)} {f f' : TestFunction G} {I : TestFunction G →ₗ[ℂ] ℂ}

lemma isLocallyConstant_fibreIntegral [IsTopologicalGroup G] [IsTopologicalGroup Γ]
    (Ψ : TestFunction (Γ × G)) :
    IsLocallyConstant fun p : Γ × G ↦ fibreIntegral j ν Ψ p.1 p.2 := by sorry

lemma mem_image_tsupport_of_fibreIntegral_ne_zero {g : Γ} {y : G}
    (h_ne : fibreIntegral j ν Ψ g y ≠ 0) :
    j g * y * (j g)⁻¹ ∈ (fun p : Γ × G ↦ j p.1 * p.2 * (j p.1)⁻¹) '' tsupport Ψ.1 := by sorry

lemma IsImage.smul (hf : IsImage j ν X Ψ f) (c : ℂ) : IsImage j ν X (c • Ψ) (c • f) := by sorry

lemma IsImage.conjugate [IsTopologicalGroup G] [T2Space G] (hf : IsImage j ν X Ψ f) {a : Γ}
    (h_left : ∀ (g : Γ) (y : G), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) :
    IsImage j ν X Ψ' (conjugate j a f) := by sorry

lemma IsSlice.isImage_zero (hX : IsSlice j H C X) (h_zero : ∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) :
    IsImage j ν X Ψ 0 := by sorry

lemma IsInvariantDistribution.eq_of_isImage [IsTopologicalGroup G] [T2Space G]
    (hI : IsInvariantDistribution j C I)
    (hX : IsSlice j H C X) (hf : IsImage j ν X Ψ f) (hf' : IsImage j ν X Ψ f') : I f = I f' := by sorry

variable [IsTopologicalGroup Γ] [BorelSpace Γ] [ν.IsHaarMeasure]

lemma fibreIntegral_mul_conj (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) (a : H) :
    fibreIntegral j ν Ψ (g * a) ((j a)⁻¹ * y * j a) = fibreIntegral j ν Ψ g y := by sorry

lemma TestFunction.integrable_mul_conj [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) :
    Integrable (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ν := by sorry

lemma IsImage.add [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (hf : IsImage j ν X Ψ f)
    (hf' : IsImage j ν X Ψ' f') : IsImage j ν X (Ψ + Ψ') (f + f') := by sorry

lemma IsSlice.fibreIntegral_conj_eq (hX : IsSlice j H C X) (Ψ : TestFunction (Γ × G)) {x : G}
    {g g' : Γ} (hg : (j g)⁻¹ * x * j g ∈ X) (hg' : (j g')⁻¹ * x * j g' ∈ X) :
    fibreIntegral j ν Ψ g' ((j g')⁻¹ * x * j g') = fibreIntegral j ν Ψ g ((j g)⁻¹ * x * j g) := by sorry

lemma IsSlice.isLocallyConstant_fibreIntegral_conj [IsTopologicalGroup G] (hX : IsSlice j H C X)
    (Ψ : TestFunction (Γ × G)) {g : C → Γ} (hg : ∀ x : C, (j (g x))⁻¹ * x * j (g x) ∈ X) :
    IsLocallyConstant fun x : C ↦ fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x)) := by sorry

section Main

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  {H : Subgroup Γ} [BorelSpace Γ]
  {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {j : Γ →ₜ* G} {C X : Set G}

theorem IsSlice.exists_isImage (hX : IsSlice j H C X) (ν : Measure H) [ν.IsHaarMeasure]
    (Ψ : TestFunction (Γ × G)) : ∃ f : TestFunction G, IsImage j ν X Ψ f := by sorry

lemma IsInvariantDistribution.exists_linearMap_eq_of_isImage [T2Space Γ]
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ Λ : TestFunction (Γ × G) →ₗ[ℂ] ℂ,
      ∀ (Ψ : TestFunction (Γ × G)) (f : TestFunction G), IsImage j ν X Ψ f → Λ Ψ = I f := by sorry

theorem IsInvariantDistribution.eq_zero_of_isImage [T2Space Γ] {K : Subgroup Γ}
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    {Ψ : TestFunction (Γ × G)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0)
    {f : TestFunction G} (hf : IsImage j ν X Ψ f) : I f = 0 := by sorry

end Main

end New
