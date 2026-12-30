import Lib.Adelic.Witt.WittTheorem

namespace New.Floors

class TraceOne (A : Type*) [CommRing A] [StarRing A] where

  element : A

  element_add_star : element + star element = 1

instance {A : Type*} [Field A] [CharZero A] [StarRing A] : TraceOne A where
  element := 2⁻¹
  element_add_star := by norm_num

open Matrix MeasureTheory Measure ENNReal Sum Ring Units Function Set TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

class Place extends IsTopologicalRing A, ContinuousStar A, LocallyCompactSpace A, PolishSpace A,
  BorelSpace A, (volume : Measure A).IsAddHaarMeasure, TraceOne A where

  skewUnit : Aˣ

  skewMeasure : Measure (skewAdjoint A)

  modulus : A →* ℝ≥0∞

  ψ : AddChar A ℂ

  kernelBound : ℝ≥0∞

  [haar : IsAddHaarMeasure skewMeasure]

  continuous_psi : Continuous ψ

  measurable_modulus : Measurable modulus

  star_skewUnit : star skewUnit.1 = -skewUnit

  measurePreserving_split : MeasurePreserving
    (fun p : skewAdjoint A × skewAdjoint A ↦ element * skewUnit⁻¹ * p.1 + p.2)
    (skewMeasure.prod skewMeasure) volume

  modulus_star_and_neg (x : A) : modulus (star x) = modulus x ∧ modulus (-x) = modulus x

  map_mulVec_volume (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    IsUnit M.det → volume.map (M *ᵥ ·) = (modulus M.det)⁻¹ • volume

  ae_isUnit : ∀ᵐ t : A, IsUnit t

  exists_locallyIntegrable_bound :
    ∃ g : A → ℝ, LocallyIntegrable g volume ∧ ∀ u : Aˣ, (modulus u)⁻¹ ≤ ‖g u‖ₑ ^ 2

  norm_psi (x : A) : ‖ψ x‖ = 1

  exists_plancherel_kernel : ∃ G : A → ℝ,
    Continuous G ∧
    Integrable G ∧
    0 ≤ G ∧
    G 0 = 1 ∧
    ∫⁻ z : A, ‖∫ v : A, G v * ψ (star v * z)‖ₑ ≤ kernelBound

variable {A}

abbrev skewPart (x : A) : skewAdjoint A := ⟨x - star x, by simp [skewAdjoint]⟩

abbrev hermitianMul (x : A) (hx : star x = x) (β : skewAdjoint A) : skewAdjoint A :=
  ⟨x * β, by simp [skewAdjoint, hx]⟩

section

variable [IsTopologicalRing A] [ContinuousStar A] [PolishSpace A]

instance isClosed_skewAdjoint : IsClosed (skewAdjoint A : Set A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.3", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.6", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.9", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.15", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.18", "inst._@.Lib.General.Measure.QuadricDisintegration.2801135591._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : PolishSpace (skewAdjoint A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.3", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.6", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.9", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.15", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.18", "inst._@.Lib.General.Measure.QuadricDisintegration.755446999._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [LocallyCompactSpace A] : LocallyCompactSpace (skewAdjoint A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.3", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.6", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.9", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.15", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.18", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.21", "inst._@.Lib.General.Measure.QuadricDisintegration.1841050219._hygCtx._hyg.24"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

variable [P : Place A] {ι : Type} [Fintype ι] [DecidableEq ι] (u : Aˣ) (T : Matrix ι ι A)
  (b : skewAdjoint A) (μ : Measure (ι → A)) {κ : Type*} [Fintype κ]

lemma measurableEmbedding_units_val : MeasurableEmbedding (val : Aˣ → A) := by sorry

@[fun_prop]
lemma measurable_inverse : Measurable (inverse : A → A) := by sorry

lemma lintegral_eq_mul_lintegral_map {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {f : Z → Z}
    {c : ℝ≥0∞} {g : Z → ℝ≥0∞} (h_map : ζ.map f = c⁻¹ • ζ) (hc_ne_zero : c ≠ 0)
    (hc_ne_top : c ≠ ∞) : ∫⁻ x : Z, g x ∂ζ = c * ∫⁻ x : Z, g x ∂ζ.map f := by sorry

lemma lintegral_congr_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x = g x) :
    lintegral ζ f = lintegral ζ g := by sorry

lemma lintegral_le_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x ≤ g x) :
    lintegral ζ f ≤ lintegral ζ g := by sorry

lemma lintegral_lt_top_of_hasCompactSupport {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {f : Z → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) : ∫⁻ y : Z, f y ∂ζ < ∞ := by sorry

lemma continuous_lintegral_of_compact_support {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace Z] {ζ : Measure Z} [TopologicalSpace Z] [T2Space Z] [BorelSpace Z]
    [IsFiniteMeasureOnCompacts ζ] {k : Set Z} {F : X → Z → NNReal} (hk : IsCompact k)
    (hF : Continuous ↿F) (h_supp : ∀ (x : X) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous fun x : X ↦ ∫⁻ y : Z, F x y ∂ζ := by sorry

omit [MeasureSpace A] [Place A] in

lemma continuous_lintegral_and_lt_top {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [T2Space Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {k : Set Z}
    {F : skewAdjoint A → Z → NNReal} (hk : IsCompact k) (hF : Continuous ↿F)
    (h_supp : ∀ (x : skewAdjoint A) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous (fun x : skewAdjoint A ↦ ∫⁻ y : Z, F x y ∂ζ) ∧
    ∀ x : skewAdjoint A, ∫⁻ y : Z, F x y ∂ζ < ∞ := by sorry

section

omit [DecidableEq ι]

lemma measurePreserving_sumElim : MeasurePreserving fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 := by sorry

@[fun_prop]
lemma measurable_sumElim_pair : Measurable fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 := by sorry

lemma measurePreserving_pair_sumElim :
    MeasurePreserving fun r : A × A × (ι → A) ↦ ![r.1, r.2.1] ⊕ᵥ r.2.2 := by sorry

end

abbrev planeSumGram : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) A := fromBlocks !![0, 1; 1, 0] 0 0 T

instance : BorelSpace (U T) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.3", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.6", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.9", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.12", "P", "ι", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.18", "inst._@.Lib.General.Measure.QuadricDisintegration.4053766901._hygCtx._hyg.21", "T"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace Place

attribute [instance] haar

instance : SigmaFinite P.skewMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Measure.QuadricDisintegration.1200021435._hygCtx._hyg.3", "inst._@.Lib.General.Measure.QuadricDisintegration.1200021435._hygCtx._hyg.6", "inst._@.Lib.General.Measure.QuadricDisintegration.1200021435._hygCtx._hyg.9", "inst._@.Lib.General.Measure.QuadricDisintegration.1200021435._hygCtx._hyg.12", "P"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

attribute [simp] norm_psi modulus_star_and_neg

attribute [fun_prop] continuous_psi measurable_modulus

attribute [simp, grind! .] element_add_star

noncomputable def flatChart : (A × (ι → A)) × skewAdjoint A → Fin 2 ⊕ ι → A
  | ((t, w), a) => ![(star t)⁻¹ʳ * element * (skewUnit⁻¹.val * b - star w ⬝ᵥ T *ᵥ w) + t * a, t] ⊕ᵥ
    w

noncomputable abbrev quadricMeasure : Measure (Fin 2 ⊕ ι → A) :=
  (volume.prod skewMeasure).map (flatChart T b)

structure IsDisintegration (J : Matrix ι ι A) (l : skewAdjoint A → Measure (ι → A)) where

  continuous_and_lt_top {f : (ι → A) → NNReal} : Continuous f → HasCompactSupport f →
      Continuous (∫⁻ x : ι → A, f x ∂l ·) ∧ ∀ b : skewAdjoint A, ∫⁻ x : ι → A, f x ∂l b < ∞

  lintegral_eq (f : A × (ι → A) → ℝ≥0∞) : Measurable f →
      ∫⁻ x : ι → A, f (star x ⬝ᵥ J *ᵥ x, x) ∂μ =
        ∫⁻ b : skewAdjoint A, ∫⁻ x : ι → A, f (skewUnit⁻¹.1 * b, x) ∂l b ∂skewMeasure

lemma modulus_star (x : A) : P.modulus (star x) = P.modulus x := by sorry

lemma measurePreserving_mulVec (T : Matrix ι ι A) (h_det_norm : star T.det * T.det = 1) :
    MeasurePreserving (T *ᵥ ·) := by sorry

variable {T b μ}

@[simp]
lemma modulus_inv (u : Aˣ) : P.modulus ↑u⁻¹ = (P.modulus u)⁻¹ := by sorry

@[simp]
lemma modulus_ne_zero_and_ne_top (u : Aˣ) : P.modulus u ≠ 0 ∧ P.modulus u ≠ ∞ := by sorry

lemma modulus_ne_zero (u : Aˣ) : P.modulus u ≠ 0 := by sorry

lemma modulus_ne_top (u : Aˣ) : P.modulus u ≠ ∞ := by sorry

lemma map_mul_volume (u : Aˣ) : volume.map (u.val * ·) = (P.modulus u)⁻¹ • volume := by sorry

@[simp]
lemma star_skewUnit_inv : star P.skewUnit⁻¹.val = -P.skewUnit⁻¹.val := by sorry

lemma map_skewMeasure_hermitianMul (hu : star u.val = u) :
    skewMeasure.map (hermitianMul u.val hu) = P.modulus u ^ (-(1 / 2) : ℝ) • skewMeasure := by sorry

lemma map_skewMeasure_mul_unit (hu : star u.val = u) :
    skewMeasure.map (fun β : skewAdjoint A ↦ skewPart (P.element * u * β.val)) =
      (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • skewMeasure := by sorry

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] (u : Aˣ) {T : Matrix ι ι A} {b : skewAdjoint A}
  {μ : Measure (ι → A)} {κ : Type} [Fintype κ]

@[fun_prop]
lemma measurable_flatChart :
    Measurable fun p : skewAdjoint A × (A × (ι → A)) × skewAdjoint A ↦ flatChart T p.1 p.2 := by sorry

@[simps] def skewUnitMul (Γ : A)
    (hΓ : star Γ = Γ := by apply IsHermitian.apply IsHermitianUnit.conjTranspose_eq) :
      skewAdjoint A :=
  ⟨P.skewUnit * Γ, by simp [skewAdjoint, star_skewUnit, hΓ]⟩

lemma form_flatChart (hT : Tᴴ = T) {p : (A × (ι → A)) × skewAdjoint A} (hp : IsUnit p.1.1) :
    star (flatChart T b p) ⬝ᵥ planeSumGram T *ᵥ flatChart T b p = skewUnit⁻¹.val * b := by sorry

lemma skewMeasure_le_of_sub_mem {S : Set (skewAdjoint A)} {C : Set A} {x : ℝ≥0∞}
    (h_sub : ∀ p ∈ S ×ˢ S, ∀ q ∈ S ×ˢ S,
      u * (P.element * skewUnit⁻¹.val * ((p - q).1 : A) + ((p - q).2 : A)) ∈ C)
    (h_vol : (P.modulus u)⁻¹ * volume C ≤ x ^ 2) : skewMeasure S ≤ x := by sorry

lemma IsDisintegration.isFiniteMeasureOnCompacts {l : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (b : skewAdjoint A) : IsFiniteMeasureOnCompacts (l b) := by sorry

lemma IsDisintegration.unique {l l' : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (hl' : IsDisintegration μ T l') : l b = l' b := by sorry

lemma IsDisintegration.map [DecidableEq ι] {l : skewAdjoint A → Measure (ι → A)} {M : Matrix κ ι A}
    {J : Matrix κ κ A} {L : Matrix ι κ A} (hl : IsDisintegration μ T l) (hJ : Mᴴ * J * M = T)
    (hL : L * M = 1) :
    IsDisintegration (μ.map (M *ᵥ ·)) J fun b : skewAdjoint A ↦ (l b).map (M *ᵥ ·) := by sorry

lemma lintegral_iSup_fibre_lt_top {K : Set (Fin 2 ⊕ ι → A)} (hK : IsCompact K) :
    ∫⁻ p : A × (ι → A), ⨆ b : skewAdjoint A,
      skewMeasure {a : skewAdjoint A | flatChart T b (p, a) ∈ K} < ∞ := by sorry

lemma lintegral_form_eq_lintegral_flatChart (hT : Tᴴ = T)
    {f : A × (Fin 2 ⊕ ι → A) → ℝ≥0∞} (hf : Measurable f) (t : Aˣ) (w : ι → A) :
    ∫⁻ s : A, f (star (![s, t.val] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t.val] ⊕ᵥ w),
        ![s, t.val] ⊕ᵥ w) =
      ∫⁻ b : skewAdjoint A, ∫⁻ a : skewAdjoint A,
        f (skewUnit⁻¹.val * b, flatChart T b ((t.val, w), a)) ∂skewMeasure ∂skewMeasure := by sorry

lemma continuous_lintegral_flatChart (hT : Tᴴ = T) {f : (Fin 2 ⊕ ι → A) → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) {p : A × (ι → A)} (hp : IsUnit p.1) :
    Continuous fun b : skewAdjoint A ↦
      ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure := by sorry

lemma lintegral_flatChart_le {f : (Fin 2 ⊕ ι → A) → NNReal} (hf : Continuous f)
    (hf_supp : HasCompactSupport f) (b : skewAdjoint A) (p : A × (ι → A)) :
    ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure ≤ ofNNReal (iSup f) *
      ⨆ β : skewAdjoint A, skewMeasure {a : skewAdjoint A | flatChart T β (p, a) ∈ tsupport f} := by sorry

lemma isDisintegration_quadricMeasure (hT : Tᴴ = T) :
    IsDisintegration volume (planeSumGram T) (quadricMeasure T) := by sorry

end Place

end New.Floors
