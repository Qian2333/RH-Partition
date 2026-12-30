import Lib.SiegelWeil.Mass

noncomputable section

section RationalNear

open NumberField New.Space

lemma New.exists_principal_near_of_mem_differentIdeal {E : Type} [Field E] [CMType E] {d : 𝓞 E}
    (hd : d ≠ 0) (hd_diff : d ∈ differentIdeal ℤ (𝓞 E)) (z : InfinitePlace E → ℂ) (y : 𝔸f E) :
    ∃ a : E,
      y - algebraMap E (𝔸f E) a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖z w - Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * ‖Φ w d‖ := by sorry

end RationalNear

namespace New

section LocalComponents

open RestrictedProduct

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))

@[simps!]
noncomputable def evalPlaces : 𝔸f E →+* LocProd P := RingHom.pi fun w ↦ evalAt w.1

open scoped Classical in

noncomputable def adeleOfLocal : LocProd P →ₙ+* 𝔸f E where
  toFun y :=
    inclusion _ _ (𝓖 := Filter.principal Pᶜ) (by simp)
      (RestrictedProduct.mk (fun w ↦ if h : w ∈ P then y ⟨w, h⟩ else 0) (by aesop))
  map_mul' x y := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]
  map_zero' := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]
  map_add' x y := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]

open scoped Classical in
lemma adeleOfLocal_apply (y : LocProd P) (w : FinPlace E) :
    adeleOfLocal P y w = if h : w ∈ P then y ⟨w, h⟩ else 0 := by sorry

@[fun_prop]
lemma continuous_adeleOfLocal : Continuous (adeleOfLocal P) := by sorry

@[fun_prop]
lemma continuous_evalPlaces : Continuous (evalPlaces P) := by sorry

@[simp]
lemma evalPlaces_adeleOfLocal (x : LocProd P) : evalPlaces P (adeleOfLocal P x) = x := by sorry

lemma adeleOfLocal_evalPlaces (x : 𝔸f E) : adeleOfLocal P (evalPlaces P x) = idem P * x := by sorry

end LocalComponents

section SemilocalPlace

open Filling NumberField FinitePlace MeasureTheory Valued Pi Pointwise SemilocalField Floors ENNReal
  Function Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

def integralOff : Subring (𝔸f E) := ⨅ w ∉ S, (LocInt w).toSubring.comap (evalAt w)

abbrev ratToPlaces : E →+* LocProd S := (evalPlaces S).comp (algebraMap E (𝔸f E))

abbrev Filling.ratIntegralOff : Subring E := (integralOff S).comap (algebraMap E (𝔸f E))

lemma mem_integralOff {x : 𝔸f E} :
    x ∈ integralOff S ↔ ∀ w : FinPlace E, w ∉ S → v (x w) ≤ 1 := by sorry

lemma isOpen_integralOff : IsOpen (integralOff S : Set (𝔸f E)) := by sorry

lemma evalAt_adeleOfLocal_of_notMem {w : FinPlace E} (hw : w ∉ S) (x : LocProd S) :
    evalAt w (adeleOfLocal S x) = 0 := by sorry

@[simp]
lemma adeleOfLocal_mem_integralOff (x : LocProd S) : adeleOfLocal S x ∈ integralOff S := by sorry

lemma adeleOfLocal_evalPlaces_mul (a : LocProd S) (b : 𝔸f E) :
    adeleOfLocal S (evalPlaces S b * a) = b * adeleOfLocal S a := by sorry

lemma mem_Ô_iff {x : 𝔸f E} :
    x ∈ Ô E ↔ evalPlaces S x ∈ (O : Subring (LocProd S)) ∧ x ∈ integralOff S := by sorry

lemma locProd_O_eq_map_evalPlaces : (O : Subring (LocProd S)) = (Ô E).map (evalPlaces S) := by sorry

lemma sub_adeleOfLocal_mem_iff {x : 𝔸f E} :
    x - adeleOfLocal S (evalPlaces S x) ∈ Ô E ↔ x ∈ integralOff S := by sorry

instance : IsOpenUnits (LocProd S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2212784712._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2212784712._hygCtx._hyg.6", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma idealZeta_locProd_le (μ : ℕ) : idealZeta (O : Subring (LocProd S)) μ ≤ idealZeta (Ô E) μ := by sorry

lemma map_evalPlaces_restrict_volume :
    (volume.restrict (integralOff S : Set (𝔸f E))).map (evalPlaces S) =
      volÔ E • (volume : Measure (LocProd S)) := by sorry

lemma denomIndex_ne_zero (a : LocProd S) : denomIndex (O : Subring (LocProd S)) a ≠ 0 := by sorry

lemma volume_setOf_le_sqrt_inv_norm_sub_one_le {w : FinPlace E} {a : LocField w} (ha : 1 < ‖a‖)
    {t : ℝ} (ht : 0 < t) :
    volume {x : LocField w | t ≤ ‖√(‖x‖⁻¹ - 1)‖} ≤ .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) := by sorry

lemma locallyIntegrable_one_add_sqrt_inv_norm_sub_one (w : FinPlace E) :
    LocallyIntegrable fun x : LocField w ↦ 1 + √(‖x‖⁻¹ - 1) := by sorry

lemma genIndex_eq_inv_prod_norm (x : LocProd S) : genIndex x = (∏ w : S, ‖x w‖)⁻¹ := by sorry

lemma sqrt_genIndex_le_prod_norm [IsTotallyComplex E] [PlaceEmbedding E] {y : E} (hy_ne : y ≠ 0)
    (hy_int : y ∈ ratIntegralOff S) :
    √(genIndex (ratToPlaces S y)) ≤ ∏ v : InfinitePlace E, ‖Φ v y‖ := by sorry

abbrev _root_.Finset.StarStable [IsCMField E] : Prop := Fact (∀ w ∈ S, star w ∈ S)

variable {S} in
lemma star_mem_of_starStable [IsCMField E] [hS : S.StarStable] {w : FinPlace E} (hw : w ∈ S) :
    star w ∈ S := by sorry

variable [IsCMField E] [S.StarStable]

instance : StarRing (LocProd S) :=
  starRingOfInvolution
    (.pi fun w ↦ (conjLoc (star_star w.val)).comp
      (evalRingHom _ (⟨star w.val, star_mem_of_starStable w.prop⟩ : S)))
    fun x ↦ by
      obtain ⟨y, rfl⟩ : ∃ y : 𝔸f E, evalPlaces S y = x := ⟨_, evalPlaces_adeleOfLocal S x⟩
      simp [funext_iff, ← finAdele_star_apply]

@[simp]
lemma star_evalPlaces (x : 𝔸f E) : star (evalPlaces S x) = evalPlaces S (star x) := by sorry

lemma adeleOfLocal_star (x : LocProd S) : adeleOfLocal S (star x) = star (adeleOfLocal S x) := by sorry

instance : ContinuousStar (LocProd S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.3163518849._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.3163518849._hygCtx._hyg.6", "S", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.3163518849._hygCtx._hyg.14", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.3163518849._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasPrimitiveRoot5040 E] : IsAdelic (O : Subring (LocProd S)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2487951741._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2487951741._hygCtx._hyg.6", "S", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2487951741._hygCtx._hyg.14", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2487951741._hygCtx._hyg.17", "inst._@.Lib.Adelic.Adeles.SemilocalProducts.2487951741._hygCtx._hyg.19"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end SemilocalPlace

end New

end
