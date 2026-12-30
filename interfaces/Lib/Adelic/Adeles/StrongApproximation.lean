import Lib.Adelic.Unitary.Defs
import Lib.General.Analysis.FourierTransforms
import Lib.General.NumberTheory.EmbeddingsAndDifferent

namespace New

open NumberField Matrix Function Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

instance {E : Type*} [Field E] [NumberField E] : Nontrivial (𝔸f E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.4116458425._hygCtx._hyg.29", "inst._@.Lib.Adelic.Adeles.StrongApproximation.4116458425._hygCtx._hyg.32"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace Space

lemma adeleMatrix_ratEmbed (γ : U V.J) :
    (V.ratEmbed γ).adeleMatrix = V.x⁻¹ * ((γ : GL n E) : Matrix n n E).map toAdele * V.x := by sorry

@[local simp]
noncomputable def xFin : GL n (𝔸f E) := V.x.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))

lemma coe_embFin (γ : U V.J) : (V.embFin γ : GL n (𝔸f E)) =
    V.xFin⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) (γ : GL n E) * V.xFin := by sorry

@[simp]
lemma _root_.New.stdSpace_embFin (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).val = GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ := by sorry

instance fact_embFin_injective : Fact (Injective V.embFin) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.197273824._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.StrongApproximation.197273824._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Adeles.StrongApproximation.197273824._hygCtx._hyg.10", "inst._@.Lib.Adelic.Adeles.StrongApproximation.197273824._hygCtx._hyg.13", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma ratEmbed_injective : Injective V.ratEmbed := by sorry

instance discreteTopology_Gamma : DiscreteTopology V.Γ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.1532942273._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.StrongApproximation.1532942273._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Adeles.StrongApproximation.1532942273._hygCtx._hyg.10", "inst._@.Lib.Adelic.Adeles.StrongApproximation.1532942273._hygCtx._hyg.13", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {S : Subgroup (U V.J)} : DiscreteTopology (Subgroup.map V.ratEmbed S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3280699302._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3280699302._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3280699302._hygCtx._hyg.10", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3280699302._hygCtx._hyg.13", "s", "V", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Space

end New

namespace New

open NumberField RingOfIntegers AddChar FractionalIdeal Finset Variety Algebra Int InfinitePlace

variable {E : Type*} [Field E] [NumberField E]

lemma isOfFinOrder_ψf (x : 𝔸f E) : IsOfFinOrder (ψf E x : ℂ) := by sorry

@[fun_prop]
lemma continuous_ψf : Continuous (ψf E) := by sorry

lemma stdAddChar_eq_mul_ψf (x : 𝔸 E) :
    stdAddChar E x = Real.fourierChar (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2 := by sorry

@[fun_prop]
lemma continuous_stdAddChar : Continuous (stdAddChar E) := by sorry

lemma exists_ψf_eq_fourierChar (x : 𝔸f E) : ∃ q : ℚ, ψf E x = Real.fourierChar q := by sorry

lemma forall_ψf_mul_eq_one_iff {x : 𝔸f E} :
    (∀ u ∈ Ô E, ψf E (u * x) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * x ∈ Ô E := by sorry

lemma eq_zero_of_forall_mul_integral {a : 𝔸f E} (h_int : ∀ x : 𝔸f E, x * a ∈ Ô E) : a = 0 := by sorry

lemma eq_of_forall_ψf_mul_eq {a b : 𝔸f E} (hab : ∀ t : 𝔸f E, ψf E (t * a) = ψf E (t * b)) :
    a = b := by sorry

lemma ψf_star [IsCMField E] (x : 𝔸f E) : ψf E (star x) = ψf E x := by sorry

variable [IsTotallyComplex E] [PlaceEmbedding E]

lemma abs_norm_eq_prod_norm_sq (x : E) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ v : InfinitePlace E, ‖Φ v x‖ ^ 2 := by sorry

lemma one_le_prod_norm_Φ {y : E} (hy_int : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ v : InfinitePlace E, ‖Φ v y‖ := by sorry

lemma trace_eq_sum_Φ (x : E) : trace ℚ E x = ∑ w : InfinitePlace E, 2 * (Φ w x).re := by sorry

@[simp]
lemma stdAddChar_toAdele (x : E) : stdAddChar E (toAdele x) = 1 := by sorry

lemma exists_eq_Φ_of_forall_sum_re_rat {z : InfinitePlace E → ℂ}
    (h_trace : ∀ b : E, ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * z w).re = q) :
    ∃ a : E, z = fun w : InfinitePlace E ↦ Φ w a := by sorry

lemma mem_ratAdeles_of_stdAddChar_eq_one {x : 𝔸 E}
    (hx : ∀ a : E, stdAddChar E (toAdele a * x) = 1) :
    x ∈ ratAdeles E := by sorry

lemma eq_zero_of_forall_stdAddChar_eq_one {x : 𝔸 E} (hx : ∀ u : 𝔸 E, stdAddChar E (u * x) = 1) :
    x = 0 := by sorry

end New

section AdeleSelfDual

open NumberField Matrix Circle

namespace New

variable {E m n : Type*} [Field E] [NumberField E]

lemma ψf_inv_two_mul_add_star [IsCMField E] (x : 𝔸f E) :
    ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x := by sorry

lemma stdAddChar_inv_two_mul_add_star {E : Type*} [Field E] [CMType E] (x : 𝔸 E) :
    stdAddChar E (toAdele 2⁻¹ * (x + star x)) = stdAddChar E x := by sorry

variable [IsTotallyComplex E] [PlaceEmbedding E] [Fintype m] [Fintype n]

instance isDualFamily_ratAdeles :
    IsDualFamily (ratAdeles E) (fun (a : E) (x : 𝔸 E) ↦ stdAddChar E (toAdele a * x)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.801468212._hygCtx._hyg.5", "inst._@.Lib.Adelic.Adeles.StrongApproximation.801468212._hygCtx._hyg.8", "inst._@.Lib.Adelic.Adeles.StrongApproximation.801468212._hygCtx._hyg.11", "inst._@.Lib.Adelic.Adeles.StrongApproximation.801468212._hygCtx._hyg.14"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

open scoped Classical in

instance isDualFamily_ratMatrices :
    IsDualFamily (ratMatrices E m n) (fun (a : Matrix n m E) (x : Matrix m n (𝔸 E)) ↦
      stdAddChar E (trace (a.map toAdele * x))) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "m", "n", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.5", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.8", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.11", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.14", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.17", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3678363962._hygCtx._hyg.20"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end AdeleSelfDual

namespace New

open Set QuotientAddGroup Rat MeasureTheory IsDualFamily

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [PlaceEmbedding E]

instance : Infinite (FinPlace E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.637500620._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.StrongApproximation.637500620._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable abbrev Exchange.idemAdele (S : Set (FinPlace E)) :
    (NumberField.InfinitePlace E → ℂ) × 𝔸f E := ((0, idem S) : 𝔸 E)

lemma eq_zero_of_forall_stdAddChar_mul_idemAdele {S : Set (FinPlace E)} (hS : S.Nonempty) {r : E}
    (hr : ∀ u : 𝔸 E, stdAddChar E (toAdele r * (Exchange.idemAdele S * u)) = 1) : r = 0 := by sorry

lemma strong_approximation {S : Set (FinPlace E)} (hS : S.Nonempty) :
    DenseRange fun p : E × 𝔸 E ↦ toAdele p.1 + Exchange.idemAdele S * p.2 := by sorry

lemma denseRange_Φ : DenseRange (RingHom.pi Φ : E →+* NumberField.InfinitePlace E → ℂ) := by sorry

end New

lemma New.Exchange.denseRange_rat_matrix_add {E m n : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {S : Set (FinPlace E)} (hS : S.Nonempty) (x : GL n (𝔸 E)) :
    DenseRange fun p : Matrix n m E × Matrix n m (𝔸 E) ↦
      x⁻¹.val * p.1.map toAdele + idemAdele (E := E) S • p.2 := by sorry

section OneSidedPoisson

open MeasureTheory Measure Complex QuotientAddGroup NumberField Finset Circle

namespace New

lemma IsDualFamily.quotMean_stdAddChar_mul_integral {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {F : 𝔸 E → ℝ} (hF : Integrable F)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) (ξ : E) :
    (quotMean (ratAdeles E) fun z : 𝔸 E ↦
        stdAddChar E (toAdele ξ * z) * ∫ x : 𝔸 E, (η ↑(z + x) * F x : ℂ)) =
      (quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * ofReal (η z)) *
        ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) := by sorry

lemma IsDualFamily.integral_mul_le_of_sum_norm_le {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q)
    (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) :
    ∫ x : 𝔸 E, η x * F x ≤ (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * S := by sorry

lemma IsDualFamily.mul_le_integral_mul_of_le_sum {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {c : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hF_nonneg : 0 ≤ F) {T : Finset (ratAdeles E)} {η : C(𝔸 E ⧸ ratAdeles E, ℝ)}
    (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q) (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1)
    (hη_pos : 0 < ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤)
    (hη_supp : ∀ x : 𝔸 E, η x ≠ 0 → ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ c ≤ ∑ t ∈ T, F (t + u)) :
    (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * c ≤ ∫ x : 𝔸 E, η x * F x := by sorry

lemma IsDualFamily.sum_le_of_fourier {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (T : Finset (ratAdeles E)) (hT : ∀ t ∈ T, LowerSemicontinuousAt F t)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S) :
    ∑ t ∈ T, F t ≤ S := by sorry

end New
end OneSidedPoisson

section Codifferent

open NumberField AddSubgroup AddChar MeasureTheory Measure New Ideal

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

def New.selfAdjointCodifferent (M : 𝔸f E) : AddSubgroup (selfAdjoint (𝔸f E)) where
  carrier := {z : selfAdjoint (𝔸f E) | ∀ x ∈ Ô E, ψf E (M * z * x) = 1}
  add_mem' := by simp +contextual [mul_add, add_mul, map_add_eq_mul]
  zero_mem' := by simp
  neg_mem' := by simp +contextual [map_neg_eq_inv]

lemma New.isOpen_selfAdjointCodifferent (M : 𝔸f E) : (selfAdjointCodifferent E M).IsOpen := by sorry

lemma New.isCompact_selfAdjointCodifferent {M : 𝔸f E} (hM : IsUnit M) :
    IsCompact (selfAdjointCodifferent E M : Set (selfAdjoint (𝔸f E))) := by sorry

noncomputable instance : MeasureSpace (selfAdjoint (𝔸f E)) where
  volume := addHaarMeasure ⟨⟨selfAdjointCodifferent E 1,
    isCompact_selfAdjointCodifferent E isUnit_one⟩,
    by simp [(isOpen_selfAdjointCodifferent E 1).interior_eq]⟩

instance : IsAddHaarMeasure (volume : Measure (selfAdjoint (𝔸f E))) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3927054123._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3927054123._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.StrongApproximation.3927054123._hygCtx._hyg.9"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma New.volume_selfAdjointCodifferent_one :
    volume (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))) = 1 := by sorry

end Codifferent
