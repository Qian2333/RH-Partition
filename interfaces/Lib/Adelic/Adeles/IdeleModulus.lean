import Lib.ClassField.Places.Ideles
import Lib.Weil.DualPair.Kronecker

section AdelicAbs

open NumberField FinitePlace MonoidHom Valued

namespace New

variable {E : Type*} [Field E] [NumberField E] {x : (𝔸 E)ˣ}

noncomputable def ideleAbs : (𝔸 E)ˣ →* ℝ where
  toFun x := (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) *
    ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), ‖(x : 𝔸 E).2 w‖
  map_one' := by simp
  map_mul' x y := by

    have h_finite (z : (𝔸 E)ˣ) : (Function.mulSupport fun w ↦ ‖(z : 𝔸 E).2 w‖).Finite := by
      refine (finite_setOf_valued_val_ne_one (z.map (snd _ (𝔸f E)))).subset ?_
      simp +contextual [norm_def, not_imp_not]
    simp [sq, field, finprod_mul_distrib (h_finite x) (h_finite y), Finset.prod_mul_distrib]

lemma ideleAbs_apply (x : (𝔸 E)ˣ) :
    ideleAbs x =
      (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) * ∏ᶠ w : FinPlace E, ‖(x : 𝔸 E).2 w‖ := by sorry

@[simp]
lemma ideleAbs_nonneg_and_ne_zero : 0 ≤ ideleAbs x ∧ ideleAbs x ≠ 0 := by sorry

@[simp]
lemma ideleAbs_pos : 0 < ideleAbs x := by sorry

lemma ideleAbs_eq_prod_of_v_eq_one (hx_unit : ∀ w : FinPlace E, v ((x : 𝔸 E).2 w) = 1) :
    ideleAbs x = ∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2 := by sorry

lemma ideleAbs_finIdeleIncl_eq_one {y : (𝔸f E)ˣ} (hy : y ∈ idelesUnitOff ∅) :
    ideleAbs (finIdeleIncl y) = 1 := by sorry

@[fun_prop]
lemma continuous_ideleAbs : Continuous (ideleAbs (E := E)) := by sorry

lemma finprod_norm_algebraMap_apply (x : E) :
    ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) x w‖ = ∏ᶠ w : FinitePlace E, w x := by sorry

lemma ideleAbs_toAdele [IsTotallyComplex E] [PlaceEmbedding E] (x : Eˣ) :
    ideleAbs (E := E) (x.map (toAdele (E := E))) = 1 := by sorry

variable [IsCMField E]

@[simp]
lemma ideleAbs_star : ideleAbs (star x) = ideleAbs x := by sorry

lemma ideleAbs_eq_one_of_mem_unitary (hx : (x : 𝔸 E) ∈ unitary (𝔸 E)) : ideleAbs x = 1 := by sorry

end New

end AdelicAbs

section AdelicModulus

open NumberField Fintype MeasureTheory RingHom Matrix Prod Measure WithZero Valued LinearMap Units
  Valuation IsUniformizer IsRankOneDiscrete Subgroup FinitePlace Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

lemma v_uniformizer_inv_mul_le_one_iff {y : IsDedekindDomain.HeightOneSpectrum.adicCompletion E w} :
    v ((uniformizer w).val⁻¹ * y) ≤ 1 ↔ v y < 1 := by sorry

lemma norm_locField_eq_q_zpow {x : LocField w} (hx : x ≠ 0) : ‖x‖ = w.q ^ (v x).log := by sorry

lemma eq_norm_inv_of_uniformizer (χ : (LocField w)ˣ →* ℝ)
    (hχ : ∀ {x : (LocField w)ˣ}, v x.val = exp (-1) → χ x = w.q) {x : (LocField w)ˣ} :
    χ x = ‖x.val‖⁻¹ := by sorry

lemma isValuationPair_Ô : IsValuationPair (Ô E) := by sorry

instance [IsCMField E] : IsStarStable (Ô E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.IdeleModulus.3212656123._hygCtx._hyg.4", "inst._@.Lib.Adelic.Adeles.IdeleModulus.3212656123._hygCtx._hyg.7", "inst._@.Lib.Adelic.Adeles.IdeleModulus.3212656123._hygCtx._hyg.18"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def finIdeleAbs : (𝔸f E)ˣ →* ℝ := ideleAbs.comp finIdeleIncl

lemma finIdeleAbs_apply (x : (𝔸f E)ˣ) : finIdeleAbs x = ∏ᶠ w : FinPlace E, ‖x.val w‖ := by sorry

@[simp]
lemma finIdeleAbs_principalIdele (x : Eˣ) :
    finIdeleAbs (principalIdele (x : Eˣ)) = |Algebra.norm ℚ x.val|⁻¹ := by sorry

@[simp]
lemma finIdeleAbs_locIdele (x : (LocField w)ˣ) : finIdeleAbs (locIdele w x) = ‖x.val‖ := by sorry

lemma reduceAt_surjective (w : FinPlace E) : Function.Surjective (reduceAt w) := by sorry

lemma genIndex_locIdele_of_v_eq_exp_neg_one {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    genIndex (locIdele w x).val = w.q := by sorry

lemma genIndex_eq_inv_finIdeleAbs (a : (𝔸f E)ˣ) : genIndex a.val = (finIdeleAbs a)⁻¹ := by sorry

lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ := by sorry

lemma map_mulVec_haar_finAdele (μ : Measure (n → 𝔸f E)) [IsAddHaarMeasure μ] (a : GL n (𝔸f E)) :
    μ.map (fun x : n → 𝔸f E ↦ a.val *ᵥ x) = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ := by sorry

lemma volume_map_mulVec_adele (a : GL n (𝔸 E)) :
    volume.map (fun x : n → 𝔸 E ↦ a.val *ᵥ x) = ENNReal.ofReal (ideleAbs a.det)⁻¹ • volume := by sorry

@[simp]
lemma det_star [IsCMField E] (a : GL n (𝔸 E)) : (star a).det = star a.det := by sorry

lemma volume_map_mul_mul_adele (a : GL n (𝔸 E)) (b : GL Unit (𝔸 E)) :
    volume.map (fun x : Matrix n Unit (𝔸 E) ↦ a.val * x * b.val) =
      ENNReal.ofReal (ideleAbs (b.det ^ card n * a.det))⁻¹ • volume := by sorry

end New

end AdelicModulus

section IndexOfRationals

variable {E : Type*} [Field E] [NumberField E]

@[simp]
lemma New.genIndex_algebraMap (x : E) : genIndex (x : 𝔸f E) = |↑(Algebra.norm ℚ x)| := by sorry

lemma New.genIndex_natCast [NumberField.IsCMField E]
    (k : ℕ) : genIndex (k : 𝔸f E) = (k ^ Core.numInfPlaces E) ^ 2 := by sorry

end IndexOfRationals

section AdeleNorm

open Module Algebra NumberField Units

namespace New

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance : Free (𝔸f K) (𝔸f L) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "L", "inst._@.Lib.Adelic.Adeles.IdeleModulus.2150754226._hygCtx._hyg.4", "inst._@.Lib.Adelic.Adeles.IdeleModulus.2150754226._hygCtx._hyg.7", "inst._@.Lib.Adelic.Adeles.IdeleModulus.2150754226._hygCtx._hyg.10", "inst._@.Lib.Adelic.Adeles.IdeleModulus.2150754226._hygCtx._hyg.13", "inst._@.Lib.Adelic.Adeles.IdeleModulus.2150754226._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Module.Finite (𝔸f K) (𝔸f L) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "L", "inst._@.Lib.Adelic.Adeles.IdeleModulus.208130557._hygCtx._hyg.4", "inst._@.Lib.Adelic.Adeles.IdeleModulus.208130557._hygCtx._hyg.7", "inst._@.Lib.Adelic.Adeles.IdeleModulus.208130557._hygCtx._hyg.10", "inst._@.Lib.Adelic.Adeles.IdeleModulus.208130557._hygCtx._hyg.13", "inst._@.Lib.Adelic.Adeles.IdeleModulus.208130557._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable abbrev adeleNorm : 𝔸f L →* 𝔸f K := Algebra.norm (S := 𝔸f L) (𝔸f K)

@[fun_prop]
lemma continuous_adeleNorm : Continuous (adeleNorm K L) := by sorry

@[simp]
lemma adeleNorm_algebraMap (x : L) : adeleNorm K L x = Algebra.norm K x := by sorry

lemma adeleNorm_finAdeleIncl (a : 𝔸f K) :
    adeleNorm K L (finAdeleIncl K L a) = a ^ finrank K L := by sorry

lemma finAdeleIncl_adeleNorm [IsGalois K L] :
    ∀ y : 𝔸f L, finAdeleIncl K L (adeleNorm K L y) = ∏ σ : Gal(L/K), adeleMap σ y := by sorry

variable {L} in

noncomputable def localNorm (w : FinPlace L) : (LocField w)ˣ →* (LocField (FinPlace.below K w))ˣ :=
  ((ideleAt (w.below K)).comp (map (adeleNorm K L))).comp (locIdele w)

variable {K L}

lemma adeleNorm_mem_Ô {y : 𝔸f L} (hy : y ∈ Ô L) : adeleNorm K L y ∈ Ô K := by sorry

lemma adeleNorm_locIdele (w : FinPlace L) (y : (LocField w)ˣ) :
    (locIdele w y).map (adeleNorm K L) = locIdele (FinPlace.below K w) (localNorm K w y) := by sorry

lemma v_adeleNorm_eq_one {y : (𝔸f L)ˣ} (hy : y ∈ idelesUnitOff ∅)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Valued.v (adeleNorm K L y.val v) = 1 := by sorry

variable [IsCMField K] [IsCMField L]

@[simp]
lemma adeleNorm_star (z : 𝔸f L) : adeleNorm K L (star z) = star (adeleNorm K L z) := by sorry

lemma units_map_adeleNorm_star (w : (𝔸f L)ˣ) :
    map (adeleNorm K L) (star w) = star (w.map (adeleNorm K L)) := by sorry

end New

end AdeleNorm

section NormAbsValue

open NumberField WithZeroMulInt FinitePlace Algebra Valued HeightOneSpectrum

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {w : FinPlace L}

lemma finIdeleAbs_adeleNorm (y : (𝔸f L)ˣ) :
    finIdeleAbs (Units.map (adeleNorm K L) y) = finIdeleAbs y := by sorry

@[simp]
lemma norm_localNorm (y : (LocField w)ˣ) : ‖(localNorm K w y).val‖ = ‖y.val‖ := by sorry

lemma v_localNorm {f : ℕ} (hf : (w.below K).q ^ f = w.q) (y : (LocField w)ˣ) :
    v (localNorm K w y).val = v y.val ^ f := by sorry

end New

end NormAbsValue
