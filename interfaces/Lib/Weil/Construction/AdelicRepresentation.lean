import Lib.Adelic.Unitary.RationalPoints
import Lib.Weil.Construction.FiniteCocycle
import Lib.Weil.Fock.Basic

noncomputable section

namespace New

section AdelicSum

open NumberField Matrix WeilData Fock Finset Fintype Prod Complex stdLattice Real

variable (E : Type*) [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

lemma WeilData.conj_scaleIdele_mul (w : InfinitePlace E) :
    starRingEnd ℂ ((scaleIdele E).val.1 w) * (scaleIdele E).val.1 w * (2 * π * (Φ w j).im) = 1 := by sorry

abbrev realSigns : InfinitePlace E × n → ℤˣ := fun p ↦ s p.2

open scoped Classical in

def adelicSum :
    (adelicHeisenberg E s).OrthogonalSum (realHeisenberg (realSigns E s))
      (stdLattice.finHeisenberg E n)
      vacuumFn where

  equiv.toAddEquiv :=
    { toFun y i := scaleIdele E * (fun w ↦ y.1 (w, i), y.2 i)
      invFun x := (fun p ↦ ((scaleIdele E)⁻¹ * x p.2).1 p.1, fun i ↦ ((scaleIdele E)⁻¹ * x i).2)
      left_inv y := by simp [-fst_mul, -snd_mul]
      right_inv x := by simp [-fst_mul, -snd_mul]
      map_add' x y := by simp [funext_iff, ← mul_add, -fst_mul, -snd_mul] }
  beta_equiv x y := by
    have conj_j (σ : E →+* ℂ) : -σ j = starRingEnd ℂ (σ j) := by
      simpa [star_j] using map_star_complex σ j

    simp [adelicHeisenberg, realHeisenberg, stdLattice.finHeisenberg, stdAddChar, fourierChar,
      stdForm, signMatrix,
      ← sum_sub_distrib, map_ofNat, ← sum_neg_distrib, re_eq_add_conj, sum_mul, mul_sum, dotProduct,
      mulVec_diagonal, fst_sum, snd_sum, val_scaleIdele_snd, sum_prod_type, sum_div, half,
      selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, im_eq_sub_conj, I_sq]
  vac_equiv y := by

    simp [vacuumFn, finVac, realVac, neg_div, mul_pow, ← conj_mul', mem_stdLattice,
      ↓sum_prod_type_right, val_scaleIdele_snd, mul_sum, dotProduct, sum_div, half,
        selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, stdLattice.traceOneAdele]

variable {E s}

lemma adeleMatrix_mulVec_adelicSum (g : G E s) (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
    g.adeleMatrix *ᵥ (adelicSum E s).equiv y =
      (adelicSum E s).equiv ((blockU g.1).val.val *ᵥ y.1, g.2.val.val *ᵥ y.2) := by sorry

end AdelicSum

section AdelicAction

open Matrix MeasureTheory Measure U NumberField Fock Heisenberg G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

def weilMultiplier : ℂ := (∏ w : InfinitePlace E, realMultiplier (g.1 w)) * finMultiplier g.2

set_option synthInstance.maxSize 999

def vacuumMeasure : Measure (n → 𝔸 E) :=
  ((normalizedVolume (InfinitePlace E × n)).prod (latticeMeasure E n)).map (adelicSum E 1).equiv
  deriving IsAddHaarMeasure

instance isVacuum_vacuumFn : (adelicHeisenberg E s).IsVacuum vacuumMeasure vacuumFn := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Construction.AdelicRepresentation.2617949477._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.AdelicRepresentation.2617949477._hygCtx._hyg.6", "inst._@.Lib.Weil.Construction.AdelicRepresentation.2617949477._hygCtx._hyg.9", "n", "inst._@.Lib.Weil.Construction.AdelicRepresentation.2617949477._hygCtx._hyg.13", "inst._@.Lib.Weil.Construction.AdelicRepresentation.2617949477._hygCtx._hyg.16", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (g : G E s)

instance : DistribMulAction (G E s) (n → 𝔸 E) := .compHom _ toUnitary.toMonoidHom

@[simp]
lemma smul_eq_adeleMatrix_mulVec (x : n → 𝔸 E) : g • x = g.adeleMatrix *ᵥ x := by sorry

instance : ContinuousSMul (G E s) (n → 𝔸 E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.Weil.Construction.AdelicRepresentation.665783655._hygCtx._hyg.13", "inst._@.Lib.Weil.Construction.AdelicRepresentation.665783655._hygCtx._hyg.16", "s", "E", "inst._@.Lib.Weil.Construction.AdelicRepresentation.665783655._hygCtx._hyg.31", "inst._@.Lib.Weil.Construction.AdelicRepresentation.665783655._hygCtx._hyg.34", "inst._@.Lib.Weil.Construction.AdelicRepresentation.665783655._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

@[simps Δ]
def adelicAction : (adelicHeisenberg E s).MultiplierAction vacuumMeasure vacuumFn (G E s) where
  Δ := New.weilMultiplier
  beta_smul := by simp [adelicHeisenberg, adeleMatrix, ↓form_mulVec_mulVec]
  measurePreserving g :=

    MeasurePreserving.of_semiconj ⟨by fun_prop, rfl⟩
      (MeasurePreserving.prod ((realAction (realSigns E s)).measurePreserving (blockU g.1))
        (finAction.measurePreserving g.2))
      (fun y ↦ (adeleMatrix_mulVec_adelicSum g y).symm) (by fun_prop)
  continuous_delta := Continuous.mul (by fun_prop [realMultiplier]) finAction.continuous_delta.snd'
  Δ_one := by simp [New.weilMultiplier, realMultiplier, finMultiplier_eq_one_of_mem]
  Δ_inv := by simp [New.weilMultiplier, realMultiplier, finMultiplier_inv, ← principalMinor_coe_inv]
  cocycle g h := by

    have h_mul := congr_arg₂ (· * ·)
      ((realAction (realSigns E s)).cocycle (blockU g.1) (blockU h.1)) (finAction.cocycle g.2 h.2)
    simpa only [New.weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv,
      smul_eq_adeleMatrix_mulVec, ← map_add, OrthogonalSum.beta_equiv, realAction,
      (adelicSum E s).integral_eq_integral_prod, adeleMatrix_mulVec_adelicSum,
        OrthogonalSum.vac_equiv,
      ← integral_prod_mul, mul_mul_mul_comm _ _ (_ * _), mul_mul_mul_comm _ (realVac _),
      mul_mul_mul_comm _ (realMultiplier _)] using! h_mul.trans (one_mul 1)

lemma weilMultiplier_inv : weilMultiplier g⁻¹ = starRingEnd ℂ (weilMultiplier g) := by sorry

lemma weilMultiplier_ne_zero : weilMultiplier g ≠ 0 := by sorry

end AdelicAction

end New

namespace New

open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E)

def 𝒮 (_ : Space E n s) : Type _ := Model (adelicHeisenberg E s)
  deriving NormedAddCommGroup, NormedSpace ℂ, CompleteSpace

namespace Space

def heisenbergRep : (adelicHeisenberg E s).Rep (𝒮 V) := IsVacuum.heisenbergRep

abbrev ϱ : 𝒮 V →L[ℂ] 𝒮 V := V.heisenbergRep.ρ y

def ω : G E s →* 𝒮 V →L[ℂ] 𝒮 V := weilRep adelicAction

def dataInner : 𝒮 V →L⋆[ℂ] 𝒮 V →L[ℂ] ℂ := modelInner

def vacElem : 𝒮 V := IsVacuum.vacElem

end Space

def realVec : (InfinitePlace E × n → ℂ) →+ n → 𝔸 E :=
  AddMonoidHom.mk' (fun y i ↦ ((scaleIdele E).1.1 * fun w ↦ y (w, i), 0)) <| by
    simp [mul_add, funext_iff]

def realCoord (p : InfinitePlace E × n) : ℂ := (y p.2).1 p.1 / (scaleIdele E).val.1 p.1

abbrev finCoord (i : n) : 𝔸f E := α⁻¹.val * (y i).2

def finVec (x : n → 𝔸f E) (i : n) : (InfinitePlace E → ℂ) × 𝔸f E := ((0, α.val * x i) : 𝔸 E)

omit [Fintype n] [DecidableEq n] in

lemma realVec_realCoord_add : realVec (realCoord y) + (fun i : n ↦ (0, (y i).2)) = y := by sorry

@[simp]
lemma adelicSum_real_eq_realVec (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ) :
    (adelicSum E (n := n) s).equiv (y, 0) = realVec y := by sorry

lemma _root_.Circle.coe_prod {ι : Type*} (t : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ t, f i : Circle) : ℂ) = ∏ i ∈ t, (f i : ℂ) := by sorry

lemma adelicHeisenberg_beta_eq_prod :
    (adelicHeisenberg E s).β x y =
      ∏ i : n,
        (adelicHeisenberg E fun _ : Unit ↦ s i).β (fun _ : Unit ↦ x i) fun _ : Unit ↦ y i := by sorry

omit [DecidableEq n] in

lemma vacuumFn_eq_prod : vacuumFn x = ∏ i : n, vacuumFn fun _ : Unit ↦ x i := by sorry

end New

namespace New.Space

open Matrix ComplexConjugate Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

lemma dataInner_apply : V.dataInner f f' = modelInner f f' := by sorry

lemma map_eq_integral_dataInner {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (T : 𝒮 V →L[ℂ] Y) :
    T f = ∫ y : n → 𝔸 E, V.dataInner (V.ϱ y V.vacElem) f • T (V.ϱ y V.vacElem) ∂vacuumMeasure := by sorry

@[fun_prop]
lemma continuous_omega : Continuous fun p : G E s × 𝒮 V ↦ V.ω p.1 p.2 := by sorry

lemma omega_rho : V.ω g (V.ϱ x f) = V.ϱ (g.adeleMatrix *ᵥ x) (V.ω g f) := by sorry

lemma dataInner_rho : V.dataInner (V.ϱ x f) (V.ϱ x f') = V.dataInner f f' := by sorry

lemma dataInner_omega : V.dataInner (V.ω g f) (V.ω g f') = V.dataInner f f' := by sorry

lemma eq_zero_of_dataInner_self {f : 𝒮 V} : V.dataInner f f = 0 → f = 0 := by sorry

lemma dataInner_vacElem_vacElem : V.dataInner V.vacElem V.vacElem = 1 := by sorry

lemma dataInner_vacElem_rho_vacElem : V.dataInner V.vacElem (V.ϱ y V.vacElem) = vacuumFn y := by sorry

lemma dataInner_vacElem_omega_vacElem :
    V.dataInner V.vacElem (V.ω g V.vacElem) = (conj (weilMultiplier g))⁻¹ := by sorry

lemma norm_omega_le : ‖V.ω g‖ ≤ ‖V.vacElem‖ * ‖weilMultiplier g‖ := by sorry

lemma dataInner_omega_vacElem_rho :
    V.dataInner (V.ω g V.vacElem) (V.ϱ y (V.ω g V.vacElem)) = vacuumFn (g⁻¹.adeleMatrix *ᵥ y) := by sorry

lemma dataInner_omega_vacElem_omega (h : G E s) :
    V.dataInner (V.ω h V.vacElem) (V.ω g (V.ω h V.vacElem)) =
      (conj (weilMultiplier (h⁻¹ * g * h)))⁻¹ := by sorry

lemma ext_of_vacElem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {T T' : 𝒮 V →L[ℂ] Y}
    (h_eq : ∀ y : n → 𝔸 E, T (V.ω g (V.ϱ y V.vacElem)) = T' (V.ω g (V.ϱ y V.vacElem))) :
    T = T' := by sorry

end New.Space

namespace New.Space

open Matrix WeilData Function MeasureTheory ComplexConjugate ComplexOrder Heisenberg IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ)

noncomputable def ratVectors : AddSubgroup (n → 𝔸 E) := V.vecAtPoint.toAddMonoidHom.range

omit [WeilData E] in

lemma mem_ratVectors_iff {y : n → 𝔸 E} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ New.ratVectors E n := by sorry

instance : CompactSpace ((n → 𝔸 E) ⧸ V.ratVectors) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Construction.AdelicRepresentation.389235793._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.AdelicRepresentation.389235793._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.Construction.AdelicRepresentation.389235793._hygCtx._hyg.13", "inst._@.Lib.Weil.Construction.AdelicRepresentation.389235793._hygCtx._hyg.16", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma beta_vecAtPoint_eq_one (x y : n → E) :
    (adelicHeisenberg E s).β (V.vecAtPoint x) (V.vecAtPoint y) = 1 := by sorry

def IsRatInvariant : Prop :=
  ∀ᵉ (γ ∈ V.ratVectors) (v : Model (adelicHeisenberg E s)), ℓ (heisenbergOp γ v) = ℓ v

def IsThetaFunctional : Prop :=
  V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x : n → 𝔸 E ↦
    θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1

variable {V ℓ ℓ' θ}

lemma IsThetaFunctional.isRatInvariant (h : V.IsThetaFunctional θ) : V.IsRatInvariant θ := by sorry

lemma IsThetaFunctional.quotMean_eq_one (h : V.IsThetaFunctional θ) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1 := by sorry

lemma isDualFamily_beta_sq :
    IsDualFamily V.ratVectors fun (γ : n → E) (x : n → 𝔸 E) ↦
      (adelicHeisenberg E s).β x (V.vecAtPoint γ) ^ 2 := by sorry

lemma summable_modelInner (f' f : Model (adelicHeisenberg E s)) :
    Summable fun γ : n → E ↦ modelInner f' (heisenbergOp (V.vecAtPoint γ) f) := by sorry

namespace IsRatInvariant

lemma isContPeriodic (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ)
    (f' f : Model (adelicHeisenberg E s)) :
    IsContPeriodic V.ratVectors fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f')) := by sorry

lemma quotMean_eq_mul_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦ ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f'))) =
      c * modelInner f' f := by sorry

lemma hasSum_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    HasSum (fun γ : n → E ↦ c * modelInner f' (heisenbergOp (V.vecAtPoint γ) f))
      (ℓ f * conj (ℓ' f')) := by sorry

end IsRatInvariant

private lemma tendsto_sum_modelInner_heisenbergOp (V : Space E n s)
    (u : Model (adelicHeisenberg E s)) :
    Filter.Tendsto
      (fun (S : Finset (n → E)) (f : Model (adelicHeisenberg E s)) ↦
        (∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ)) f)
      Filter.atTop (nhds fun f : Model (adelicHeisenberg E s) ↦
        ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f)) := by sorry

private noncomputable def ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    Model (adelicHeisenberg E s) →L[ℂ] ℂ :=
  continuousLinearMapOfTendsto
    (fun S : Finset (n → E) ↦ ∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ))
    (tendsto_sum_modelInner_heisenbergOp V u)

private lemma ratSum_apply (V : Space E n s) (u f : Model (adelicHeisenberg E s)) :
    V.ratSum u f = ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f) := by sorry

private lemma isRatInvariant_ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    V.IsRatInvariant (V.ratSum u) := by sorry

lemma exists_isThetaFunctional : ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
  V.IsThetaFunctional θ := by sorry

namespace IsThetaFunctional

lemma exists_eq_apply_smul (hθ : V.IsThetaFunctional θ) :
    ∃ u : Model (adelicHeisenberg E s), ∀ ℓ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
      V.IsRatInvariant ℓ →
      ℓ = ℓ u • θ := by sorry

lemma eq_smul (hθ : V.IsThetaFunctional θ) (hℓ : V.IsRatInvariant ℓ) : ∃ c : ℂ, ℓ = c • θ := by sorry

lemma injective_apply_heisenbergOp (hθ : V.IsThetaFunctional θ) :
    Injective fun (f : Model (adelicHeisenberg E s)) (x : n → 𝔸 E) ↦ θ (heisenbergOp x f) := by sorry

end IsThetaFunctional

end New.Space

namespace New

open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

def lineTheta (c : ℤˣ) (a : 𝔸 E) : ℂ :=
  (signedSpace E fun _ ↦ c).exists_isThetaFunctional.choose
    (heisenbergOp (fun () ↦ a) IsVacuum.vacElem)

lemma exists_isThetaFunctional_signedSpace :
    ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
      (signedSpace E s).IsThetaFunctional θ ∧
      ∀ x : n → 𝔸 E, θ (heisenbergOp x IsVacuum.vacElem) = ∏ i : n, lineTheta (s i) (x i) := by sorry

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

namespace Space

lemma IsThetaFunctional.comp {V₁ : Space E n' s'} {θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ}
    {σ : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomInvPair σ σ] (h : V.IsThetaFunctional θ)
    (T : Model (adelicHeisenberg E s') →SL[σ] Model (adelicHeisenberg E s))
    (φ : (n' → 𝔸 E) ≃ₜ+ (n → 𝔸 E)) (hφ : ∀ x ∈ V₁.ratVectors, φ x ∈ V.ratVectors)
    (hρ : ∀ (x : n' → 𝔸 E) (v : Model (adelicHeisenberg E s')),
      T (heisenbergOp x v) = heisenbergOp (φ x) (T v))
    (h_norm : modelInner (T IsVacuum.vacElem) (T IsVacuum.vacElem) = 1) :
    V₁.IsThetaFunctional (σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL θ ∘SL T) := by sorry

def rawTheta : 𝒮 V →L[ℂ] ℂ :=
  if h : ∃ g : G E s, ∀ γ ∈ V.ratVectors, G.adeleMatrix g *ᵥ γ ∈ (signedSpace E s).ratVectors then
    exists_isThetaFunctional_signedSpace.choose ∘L V.ω h.choose
  else
    V.exists_isThetaFunctional.choose

def θ : 𝒮 V →L[ℂ] ℂ := V.rawTheta ∘L V.ϱ 0

lemma theta_eq_rawTheta : V.θ = V.rawTheta := by sorry

lemma isThetaFunctional_rawTheta : V.IsThetaFunctional V.rawTheta := by sorry

instance : FunLike (𝒮 V) (n → 𝔸 E) ℂ where
  coe f x := V.rawTheta (V.ϱ x f)
  coe_injective := V.isThetaFunctional_rawTheta.injective_apply_heisenbergOp

def integrated : Model (realHeisenberg (realSigns E s)) →L[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  (V.heisenbergRep.left (adelicSum E s)).integrated

def finHeisenbergOp (x : n → 𝔸f E) : 𝒮 V →L[ℂ] 𝒮 V := stdLattice.semichar x • V.ϱ (finVec x)

def projOn (S : Set (FinPlace E)) : 𝒮 V →L[ℂ] 𝒮 V :=
  strongIntegral ((latticeMeasure E n).restrict (stdLattice E n)) fun y ↦
    V.finHeisenbergOp (idem S.conjClosure • y)

abbrev projReal : 𝒮 V →L[ℂ] 𝒮 V := V.integrated Fock.vacVector

def ratMap (V' : Space E n' s') (i : Matrix n n' E) : Matrix n n' (𝔸 E) :=
  V.x⁻¹.val * i.map (toAdele (E := E)) * V'.x.val

end Space

end New

namespace New.Space

open Matrix ComplexConjugate Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (c : ℂ) (x y : n → 𝔸 E) (f f' : 𝒮 V)

lemma apply_eq_rawTheta : f x = V.rawTheta (V.ϱ x f) := by sorry

lemma rho_apply : V.ϱ y f x = (adelicHeisenberg E s).β x y * f (x + y) := by sorry

lemma theta_apply : V.θ f = f 0 := by sorry

lemma add_apply : (f + f') x = f x + f' x := by sorry

lemma smul_apply : (c • f) x = c * f x := by sorry

lemma zero_apply : (0 : 𝒮 V) x = 0 := by sorry

@[ext]
lemma data_ext {f f' : 𝒮 V} : (∀ x : n → 𝔸 E, f x = f' x) → f = f' := by sorry

instance : ContinuousEval (𝒮 V) (n → 𝔸 E) ℂ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Construction.AdelicRepresentation.609047002._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.AdelicRepresentation.609047002._hygCtx._hyg.6", "inst._@.Lib.Weil.Construction.AdelicRepresentation.609047002._hygCtx._hyg.9", "n", "inst._@.Lib.Weil.Construction.AdelicRepresentation.609047002._hygCtx._hyg.13", "inst._@.Lib.Weil.Construction.AdelicRepresentation.609047002._hygCtx._hyg.16", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma apply_vecAtPoint_add (γ : n → E) (x : n → 𝔸 E) :
    (adelicHeisenberg E s).β (V.vecAtPoint γ) x * f (V.vecAtPoint γ + x) = f x := by sorry

lemma dataInner_eq_quotMean :
    V.dataInner f f' = quotMean V.ratVectors fun x : n → 𝔸 E ↦ f' x * conj (f x) := by sorry

attribute [simp] rho_apply theta_apply add_apply smul_apply zero_apply dataInner_rho dataInner_omega
  dataInner_vacElem_vacElem dataInner_vacElem_rho_vacElem dataInner_vacElem_omega_vacElem

lemma theta_rho : V.θ (V.ϱ y f) = f y := by sorry

lemma norm_apply_le : ‖f x‖ ≤ ‖V.θ‖ * ‖f‖ := by sorry

lemma hasSum_dataInner :
    HasSum (fun γ : n → E ↦ V.dataInner f' (V.ϱ (V.vecAtPoint γ) f)) (V.θ f * conj (V.θ f')) := by sorry

end New.Space

end
