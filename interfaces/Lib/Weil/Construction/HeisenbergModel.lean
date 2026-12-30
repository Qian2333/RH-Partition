import Lib.General.Analysis.HolomorphicIntegrals

noncomputable section

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

structure New.Heisenberg where

  β : W → W → ℂ

  add_left (x x' y : W) : β (x + x') y = β x y * β x' y

  add_right (x y y' : W) : β x (y + y') = β x y * β x y'

  self_eq_one (x : W) : β x x = 1

  norm_eq_one (x y : W) : ‖β x y‖ = 1

  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace New.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where

  ρ : W → X →L[ℂ] X

  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v

  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖

  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

class IsVacuum where

  cont : Continuous e

  apply_zero : e 0 = 1

  apply_neg (x : W) : e (-x) = e x

  conj_apply (x : W) : conj (e x) = e x

  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x

  integrable : Integrable e μ

structure MultiplierAction (G : Type*) [Group G] [TopologicalSpace G] [DistribMulAction G W]
    (c : G → G → ℂ := 1) where

  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y

  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ

  Δ : G → ℂ

  continuous_delta : Continuous Δ

  Δ_one : Δ 1 = 1

  Δ_inv (g : G) : Δ g⁻¹ = conj (Δ g)

  cocycle (g h : G) :
      Δ g * Δ h * Δ (g * h)⁻¹ *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end New.Heisenberg

end Heisenberg

section HeisenbergBasic

open MeasureTheory Complex

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

attribute [fun_prop] cont Rep.cont

@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := by sorry

@[simp]
lemma beta_zero_left : H.β 0 y = 1 := by sorry

@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := by sorry

@[simp]
lemma beta_zero_right : H.β y 0 = 1 := by sorry

@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := by sorry

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := by sorry

@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := by sorry

@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := by sorry

lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 := by sorry

lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by sorry

end New.Heisenberg

end HeisenbergBasic

namespace New.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

@[simps]
def moveBy : H.Rep X where
  ρ := (R.ρ <| g • ·)
  mul := by simp [A.beta_smul, mul]
  norm_map := by simp [norm_map]
  cont := by fun_prop

@[simp]
lemma moveBy_one : R.moveBy A 1 = R := by sorry

end New.Heisenberg.Rep

section Model

open MeasureTheory ComplexConjugate Subtype LinearMap DFunLike

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {H} in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in
include he in

lemma IsVacuum.norm_beta_mul_le_one (x y : W) : ‖H.β y x * e (x - y)‖ ≤ 1 := by sorry

variable {H} in
include he in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in

lemma IsVacuum.norm_mul_beta_mul_le (x y : W) (a : ℂ) : ‖a * (H.β y x * e (x - y))‖ ≤ ‖a‖ := by sorry

lemma IsVacuum.integrable_mul_kernel (x : W) {f : W → ℂ} (hf : Integrable f μ) :
    Integrable (fun y : W ↦ f y * (H.β y x * e (x - y))) μ := by sorry

variable [μ.IsAddHaarMeasure]

def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) where
  carrier := {v : W → ℂ | Integrable v μ ∧ ∀ x : W, ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x}
  add_mem' := by simp_all [add_mul, integrable_mul_kernel, integral_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_assoc, Integrable.smul, integral_const_mul]

def IsVacuum.Model : Type _ := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

instance : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ where
  toFun v := v.2.1.toL1
  map_add' := by tauto
  map_smul' := by tauto

instance : NormedAddCommGroup he.Model :=
  .induced _ _ he.toL1 fun v w h ↦ Subtype.ext <| funext fun x ↦ by

    rw [← v.prop.2 x, ← w.prop.2 x]
    exact integral_congr_ae (.mul_right (by simp_all [IsVacuum.toL1, coe]))

instance : NormedSpace ℂ he.Model := .induced ..

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

@[simp]
lemma add_apply : (v + w) x = v x + w x := by sorry

@[simp]
lemma smul_apply (c : ℂ) : (c • v) x = c * v x := by sorry

@[simp]
lemma zero_apply : (0 : Model H) x = 0 := by sorry

@[ext]
lemma ext {v w : Model H} : (∀ x : W, v x = w x) → v = w := by sorry

lemma norm_eq_integral_norm : ‖v‖ = ∫ x : W, ‖v x‖ ∂μ := by sorry

lemma Model.integrable : Integrable (⇑v) μ := by sorry

lemma Model.integral_mul_beta_mul_eq : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x := by sorry

end

omit [μ.IsAddHaarMeasure] in

@[local simp]
lemma norm_apply_le : ‖v x‖ ≤ ‖v‖ := by sorry

section

omit [μ.IsAddHaarMeasure]

@[fun_prop]
lemma continuous : Continuous v := by sorry

def heisenbergRep : H.Rep he.Model :=

  let ρ (y : W) : he.Model →ₗᵢ[ℂ] he.Model :=
    { toFun v :=
        ⟨fun x ↦ H.β y x * v.1 (x - y),
          (v.2.1.comp_sub_right y).bdd_mul (c := 1) (by fun_prop) (by simp [norm_eq_one]),
          fun x ↦ by

            rw [← integral_add_right_eq_self _ y]
            simp [↓← v.2.2 (x - _), ← integral_const_mul, sub_eq_add_neg, add_right, self_eq_one,
              add_left]
            ac_nf⟩
      map_add' v w := ext fun x ↦ mul_add (H.β y x) (v (x - y)) (w (x - y))
      map_smul' c v := ext fun x ↦ mul_left_comm (H.β y x) c (v (x - y))
      norm_map' v := by simp [↓norm_eq_integral_norm, coe, integral_sub_right_eq_self (‖v.1 ·‖),
        norm_eq_one] }
  { ρ y := (ρ y).toContinuousLinearMap
    mul := by
      simp [↓he.ext_iff, ↓smul_apply, ρ, coe, sub_eq_add_neg, add_right, add_left]
      grind
    norm_map y := (ρ y).norm_map
    cont := by

      refine continuous_prod_of_continuous_lipschitzWith' _ _ (fun y ↦ (ρ y).lipschitzWith) fun v ↦
        continuous_iff_continuousAt.2 fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have h_int (w : he.Model) : Integrable (‖w ·‖) μ := w.2.1.norm

      have h_cont : Continuous fun t : W ↦ ∫ x : W, ‖ρ t v x‖ - ‖(ρ t v + -ρ a v) x‖ ∂μ := by
        refine continuous_of_dominated (fun t ↦ ((h_int _).sub (h_int _)).1) ?_ (h_int (-ρ a v))
          (.of_forall ?_)
        · simp [(abs_norm_sub_norm_le ..).trans]
        · simp [↓add_apply, ρ, coe]
          fun_prop
      simpa [norm_map, integral_sub, h_int, ← norm_eq_integral_norm, ← sub_eq_add_neg] using
        (h_cont.tendsto a).const_sub ‖v‖ }

abbrev heisenbergOp : Model H →L[ℂ] Model H := heisenbergRep.ρ x

def vacElem : Model H := ⟨e, he.integrable, by simpa [he.apply_zero] using he.twisted_conv 0⟩

def valueAt : Model H →L[ℂ] ℂ := mkContinuous (by use! (· x) <;> simp) 1 (by simp [coe])

def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y)
    (hK : ∀ x : X, Continuous (K · x)) (hC : ∀ (y : W) (x : X), ‖K y x‖ ≤ ‖x‖) :
    he.Model →SL[σ] X →L[ℂ] Y :=

  have h_dom (v : he.Model) (x : X) : Integrable (fun y : W ↦ ‖v y‖ * ‖x‖) μ :=
    v.2.1.norm.mul_const ‖x‖
  have h_int (v : he.Model) (x : X) : Integrable (fun y : W ↦ σ (v y) • K y x) μ :=
    (h_dom v x).mono'
      ((σ.isometry.continuous.comp' (continuous v)).fun_smul (hK x)).aestronglyMeasurable
      (by simp [hC, norm_smul, mul_le_mul])
  mkContinuous₂
    (mk₂'ₛₗ σ (RingHom.id ℂ) (fun v x ↦ ∫ y : W, σ (v y) • K y x ∂μ)
      (by simp [add_smul, h_int, integral_add]) (by simp [← integral_smul, smul_smul])
      (by simp [h_int, integral_add]) (by simp [← integral_smul, mul_comm, smul_smul]))
    1 fun v x ↦ by
      simpa [norm_eq_integral_norm, integral_mul_const] using
        norm_integral_le_of_norm_le (h_dom v x) (by simp [hC, norm_smul, mul_le_mul])

def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  kernelIntegral (starRingEnd ℂ) valueAt continuous norm_apply_le

@[simp]
lemma valueAt_apply : valueAt x v = v x := by sorry

@[simp]
lemma vacElem_apply : he.vacElem x = e x := by sorry

end

@[simp]
lemma heisenbergOp_apply (y : W) : heisenbergOp y v x = H.β y x * v (x - y) := by sorry

attribute [irreducible] heisenbergRep

omit [μ.IsAddHaarMeasure] in

lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ := by sorry

omit [μ.IsAddHaarMeasure] in
@[local simp]
lemma modelInner_apply : modelInner v w = ∫ x : W, conj (v x) * w x ∂μ := by sorry

omit [μ.IsAddHaarMeasure] in

lemma conj_modelInner : conj (modelInner v w) = modelInner w v := by sorry

lemma modelInner_heisenbergOp :
    modelInner (heisenbergOp x v) (heisenbergOp x w) = modelInner v w := by sorry

@[simp]
lemma modelInner_heisenbergOp_vacElem : modelInner (heisenbergOp x vacElem) v = v x := by sorry

omit [μ.IsAddHaarMeasure] in
lemma modelInner_self : modelInner v v = ∫ x : W, ‖v x‖ ^ 2 ∂μ := by sorry

lemma eq_zero_of_modelInner_self {v : he.Model} (h : he.modelInner v v = 0) : v = 0 := by sorry

end IsVacuum

instance : CompleteSpace he.Model := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["W", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.6", "H", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.11", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.14", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.17", "inst._@.Lib.Weil.Construction.HeisenbergModel.1305820455._hygCtx._hyg.20", "μ", "e", "he"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

def Rep.integrated : he.Model →L[ℂ] X →L[ℂ] X :=
  he.kernelIntegral (RingHom.id ℂ) R.ρ (by fun_prop) (by simp [norm_map])

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
lemma Rep.integrated_apply : R.integrated v f = ∫ y : W, v y • R.ρ y f ∂μ := by sorry

omit [μ.IsAddHaarMeasure] in

lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y : W, v y • T (R.ρ y f) ∂μ := by sorry

@[simp]
lemma Rep.integrated_heisenbergOp :
    R.integrated (he.heisenbergOp x v) f = R.ρ x (R.integrated v f) := by sorry

omit [μ.IsAddHaarMeasure] in

lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ (y : W) (f : X), T (R.ρ y f) = R'.ρ y (T f)) :
    T (R.integrated v f) = R'.integrated v (T f) := by sorry

namespace IsVacuum

omit [μ.IsAddHaarMeasure] in

lemma integrated_apply_eq_integral (R : H.Rep (Model H)) :
    R.integrated v w x = ∫ y : W, v y * R.ρ y w x ∂μ := by sorry

lemma integrated_vacElem : he.heisenbergRep.integrated v vacElem = v := by sorry

lemma map_eq_integral (T : Model H →L[ℂ] Y) :
    T v = ∫ y : W, v y • T (heisenbergOp y vacElem) ∂μ := by sorry

lemma hom_ext {L L' : Model H →L[ℂ] Y}
    (h : ∀ y : W, L (heisenbergOp y vacElem) = L' (heisenbergOp y vacElem)) : L = L' := by sorry

@[simp]
lemma integrated_eq_smul : he.heisenbergRep.integrated v w = w 0 • v := by sorry

lemma eq_smul_one_of_commute (T : Model H →L[ℂ] Model H)
    (hT : ∀ y : W, Commute T (heisenbergOp y)) :
    T = T vacElem 0 • 1 := by sorry

lemma exists_lift {K : W → X} (hK : Continuous K) {C : ℝ} (hC : ∀ y : W, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ (M : X →L[ℂ] Y) (N : Model H →L[ℂ] Y),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ v : Model H, M (L v) = N v := by sorry

lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z : Type*} {m : MeasurableSpace Z}
    {ν : Measure Z} (B : Z → Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_int : ∀ v w : Model H, Integrable (fun z : Z ↦ B z v w) ν)
    (hB_inv : ∀ (x : W) (f g : Model H),
      ∫ z : Z, B z (heisenbergOp x f) (heisenbergOp x g) ∂ν = ∫ z : Z, B z f g ∂ν)
    (v w : Model H) :
    ∫ z : Z, B z v w ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * modelInner v w := by sorry

lemma form_eq_mul_modelInner [LocallyCompactSpace W] (B : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_inv : ∀ (x : W) (f g : Model H), B (heisenbergOp x f) (heisenbergOp x g) = B f g)
    (v w : Model H) : B v w = B vacElem vacElem * modelInner v w := by sorry

end IsVacuum

end New.Heisenberg

end Model

end
