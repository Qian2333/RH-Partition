import Lib.Shimura.Uniformisation.AdelicFrames
import Lib.Weil.Construction.ThetaJets

open NumberField Complex ComplexConjugate Pointwise

namespace New

open WeilData stdLattice Space ThetaTori

section FockForm

variable (X : Type) [Fintype X]

noncomputable def fockForm : RealComplexForm (X → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ (star u))
      map_add' u v := ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' r u := ContinuousLinearMap.ext fun z ↦ by simp [star_trivial] }

variable {X}

lemma fockForm_apply (u z : X → ℂ) : fockForm X u z = star u ⬝ᵥ z := by sorry

lemma re_fockForm_comm (u z : X → ℂ) : (fockForm X u z).re = (fockForm X z u).re := by sorry

lemma isAppellHumbert_fockForm : IsAppellHumbert (L := ⊥) (fockForm X) 1 := by sorry

lemma isPosRiemann_fockForm : IsPosRiemann (fockForm X) := by sorry

end FockForm

section Dictionary

variable {E n : Type} [Field E] [CMType E] [WeilData E]

lemma realImage_apply (γ : n → E) (x : InfinitePlace E × n) :
    realImage γ x = Φ x.1 (γ x.2) / (scaleIdele E : 𝔸 E).1 x.1 := by sorry

lemma scaleIdele_fst_ne_zero (w : InfinitePlace E) : (scaleIdele E : 𝔸 E).1 w ≠ 0 := by sorry

noncomputable def realImageHom : (n → E) →+ InfinitePlace E × n → ℂ :=
  .mk' realImage fun γ γ' ↦ funext fun x ↦ by simp [realImage_apply, add_div]

lemma realImage_add (γ γ' : n → E) : realImage (γ + γ') = realImage γ + realImage γ' := by sorry

lemma realImage_neg (γ : n → E) : realImage (-γ) = -realImage γ := by sorry

lemma realImage_zero : realImage (0 : n → E) = 0 := by sorry

lemma injective_realImageHom : Function.Injective (realImageHom (E := E) (n := n)) := by sorry

variable (E n) in

noncomputable def idealLattice : AddSubgroup (n → E) :=
  (stdLattice E n).comap finiteImage.toAddMonoidHom

lemma mem_idealLattice {γ : n → E} : γ ∈ idealLattice E n ↔ finiteImage γ ∈ stdLattice E n := by sorry

lemma smul_mem_idealLattice {δ : E} (hδ : ↑δ ∈ Ô E) {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    δ • γ ∈ idealLattice E n := by sorry

lemma mem_inv_smul_idealLattice {δ : E} (hδ : δ ≠ 0) {y : n → E} :
    y ∈ δ⁻¹ • idealLattice E n ↔ δ • y ∈ idealLattice E n := by sorry

variable [Fintype n]

noncomputable def ratShift (γ : n → E) : Module.End ℂ ((InfinitePlace E × n → ℂ) → ℂ) :=
  (fockForm (InfinitePlace E × n)).thetaShift (realImage γ)

noncomputable def ratRiemannForm (γ γ' : n → E) : ℝ :=
  (fockForm (InfinitePlace E × n)).riemannForm (realImage γ) (realImage γ')

noncomputable def ratPhase (γ γ' : n → E) : ℂ := exp (2 * Real.pi * I * ratRiemannForm γ γ')

variable {F : (InfinitePlace E × n → ℂ) → ℂ}

lemma ratShift_zero : ratShift (0 : n → E) F = F := by sorry

lemma ratShift_ratShift (γ γ' : n → E) :
    ratShift γ (ratShift γ' F) =
      exp (Real.pi * I * ratRiemannForm γ γ') • ratShift (γ + γ') F := by sorry

lemma ratRiemannForm_swap (γ γ' : n → E) : ratRiemannForm γ' γ = -ratRiemannForm γ γ' := by sorry

lemma ratShift_comm (γ γ' : n → E) :
    ratShift γ (ratShift γ' F) = ratPhase γ γ' • ratShift γ' (ratShift γ F) := by sorry

variable [DecidableEq n]

lemma realHeisenberg_beta_mul_selfDualAddChar_eq_one (γ γ' : n → E) :
    (Fock.realHeisenberg fun _ : InfinitePlace E × n ↦ 1).β (realImage γ) (realImage γ') *
      selfDualAddChar E (half * star (finiteImage γ') ⬝ᵥ finiteImage γ) = 1 := by sorry

lemma exp_ratRiemannForm (γ γ' : n → E) :
    exp (Real.pi * I * ratRiemannForm γ γ') =
      selfDualAddChar E (half * star (finiteImage γ') ⬝ᵥ finiteImage γ) := by sorry

lemma ratPhase_eq (γ γ' : n → E) :
    ratPhase γ γ' = selfDualAddChar E (star (finiteImage γ') ⬝ᵥ finiteImage γ) := by sorry

lemma ratPhase_add_right (γ y y' : n → E) :
    ratPhase γ (y + y') = ratPhase γ y * ratPhase γ y' := by sorry

lemma ratPhase_add_left (γ γ' y : n → E) :
    ratPhase (γ + γ') y = ratPhase γ y * ratPhase γ' y := by sorry

lemma ratPhase_smul_left (δ : E) (γ y : n → E) :
    ratPhase (star δ • γ) y = ratPhase γ (δ • y) := by sorry

lemma mem_idealLattice_iff_ratPhase {γ : n → E} :
    γ ∈ idealLattice E n ↔ ∀ y ∈ idealLattice E n, ratPhase γ y = 1 := by sorry

lemma mem_star_smul_idealLattice_iff {δ : E} (hδ : δ ≠ 0) {γ : n → E} :
    γ ∈ star δ • idealLattice E n ↔ ∀ y ∈ δ⁻¹ • idealLattice E n, ratPhase γ y = 1 := by sorry

noncomputable def signedShift (γ : n → E) : Module.End ℂ ((InfinitePlace E × n → ℂ) → ℂ) :=
  semichar (finiteImage γ) • ratShift γ

omit [DecidableEq n] in
lemma signedShift_apply (γ : n → E) :
    signedShift γ F = semichar (finiteImage γ) • ratShift γ F := by sorry

lemma semichar_finiteImage_add {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {γ γ' : n → E} (hγ : γ ∈ idealLattice E n) (hγ' : γ' ∈ idealLattice E n) :
    semichar (finiteImage (γ + γ')) =
      semichar (finiteImage γ) * semichar (finiteImage γ') *
        exp (Real.pi * I * ratRiemannForm γ γ') := by sorry

lemma signedShift_add {γ γ' : n → E} (hγ : γ ∈ idealLattice E n) (hγ' : γ' ∈ idealLattice E n) :
    signedShift (γ + γ') F = signedShift γ (signedShift γ' F) := by sorry

structure IsThetaFunction (Y : AddSubgroup (n → E)) (F : (InfinitePlace E × n → ℂ) → ℂ) :
    Prop where

  differentiable : Differentiable ℂ F

  signedShift_eq : ∀ γ ∈ Y, signedShift γ F = F

omit [DecidableEq n] in
lemma semichar_neg (x : n → 𝔸f E) : semichar (-x) = semichar x := by sorry

lemma canonicalMultiplier_realImage
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) (γ : n → E) :
    canonicalMultiplier (fockForm (InfinitePlace E × n)) b (realImage γ) =
      (semichar (finiteImage γ))⁻¹ := by sorry

lemma normalizedShift_realImage
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) (γ : n → E) :
    normalizedShift (fockForm (InfinitePlace E × n)) b (realImage γ) = signedShift γ := by sorry

omit [Fintype n] [DecidableEq n] in

lemma im_traceOne_mul_normSq_realImage (γ : n → E) (x : InfinitePlace E × n) :
    (Φ x.1 (traceOne : E)).im * normSq (realImage γ x) = Real.pi * normSq (Φ x.1 (γ x.2)) := by sorry

lemma semichar_finiteImage_eq_exp (γ : n → E) :
    semichar (finiteImage γ) =
      exp (-(Real.pi * I * (∑ x : InfinitePlace E × n, normSq (Φ x.1 (γ x.2)) : ℝ))) := by sorry

lemma exists_semichar_finiteImage_eq_neg_one_zpow {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    ∃ k : ℤ, ∑ x : InfinitePlace E × n, normSq (Φ x.1 (γ x.2)) = k ∧
      semichar (finiteImage γ) = (-1) ^ k := by sorry

variable (E n) in

noncomputable def realLattice : Submodule ℤ (InfinitePlace E × n → ℂ) :=
  ((idealLattice E n).map realImageHom).toIntSubmodule

omit [Fintype n] [DecidableEq n] in
lemma mem_realLattice {x : InfinitePlace E × n → ℂ} :
    x ∈ realLattice E n ↔ ∃ γ ∈ idealLattice E n, realImage γ = x := by sorry

instance : IsFullRankLattice (realLattice E n) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Weil.Construction.ThetaDictionary.2238304176._hygCtx._hyg.4", "inst._@.Lib.Weil.Construction.ThetaDictionary.2238304176._hygCtx._hyg.7", "inst._@.Lib.Weil.Construction.ThetaDictionary.2238304176._hygCtx._hyg.10", "inst._@.Lib.Weil.Construction.ThetaDictionary.2238304176._hygCtx._hyg.13", "inst._@.Lib.Weil.Construction.ThetaDictionary.2238304176._hygCtx._hyg.32"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Dictionary

section StandardSpace

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {F : (InfinitePlace E × n → ℂ) → ℂ} {ε : n → ℤˣ} (V : Space E n ε)

noncomputable def Space.entireThetaHom : 𝒮 V →ₗ[ℂ] (InfinitePlace E × n → ℂ) → ℂ where
  toFun := entireTheta
  map_add' φ φ' := funext fun z ↦ by simp [entireTheta, add_div]
  map_smul' c φ := funext fun z ↦ by simp [entireTheta, mul_div_assoc]

lemma Space.entireThetaHom_apply (φ : 𝒮 V) : V.entireThetaHom φ = entireTheta φ := by sorry

lemma Space.injective_entireThetaHom : Function.Injective V.entireThetaHom := by sorry

lemma Space.entireTheta_vacElem_ne_zero : entireTheta V.vacElem ≠ 0 := by sorry

variable [V.IsStd]

lemma Space.entireTheta_rho (γ : n → E) (φ : 𝒮 V) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) φ) = ratShift (-γ) (entireTheta φ) := by sorry

lemma Space.range_apply_finVec_eq_range_ratShift_entireTheta {φ : 𝒮 V} (hφ : φ ∈ V.finitePart) :
    Set.range (fun x : n → 𝔸f E ↦ φ (finVec x)) =
      Set.range (fun γ : n → E ↦ ratShift γ (entireTheta φ) 0) := by sorry

lemma Space.entireTheta_finHeisenbergOp (γ : n → E) (φ : 𝒮 V) :
    entireTheta (V.finHeisenbergOp (finiteImage γ) φ) = signedShift (-γ) (entireTheta φ) := by sorry

lemma Space.isThetaFunction_vacElem :
    IsThetaFunction (idealLattice E n) (entireTheta V.vacElem) := by sorry

lemma mem_thetaSpace_iff_isThetaFunction
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) {G : (InfinitePlace E × n → ℂ) → ℂ} :
    G ∈ RealComplexForm.thetaSpace (L := realLattice E n)
        (canonicalMultiplier (fockForm (InfinitePlace E × n)) b)
        (fockForm (InfinitePlace E × n)) ↔
      IsThetaFunction (idealLattice E n) G := by sorry

lemma isAppellHumbert_realLattice
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) :
    IsAppellHumbert (L := realLattice E n) (fockForm (InfinitePlace E × n))
      (canonicalMultiplier (fockForm (InfinitePlace E × n)) b) := by sorry

lemma dualLattice_fockForm_le_realLattice {χ : (InfinitePlace E × n → ℂ) → ℂ}
    (h_AH : IsAppellHumbert (L := realLattice E n) (fockForm (InfinitePlace E × n)) χ) :
    RealComplexForm.dualLattice (L := realLattice E n) (fockForm (InfinitePlace E × n)) ≤
      realLattice E n := by sorry

lemma finrank_thetaSpace_realLattice
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) :
    Module.finrank ℂ (RealComplexForm.thetaSpace (L := realLattice E n)
      (canonicalMultiplier (fockForm (InfinitePlace E × n)) b)
      (fockForm (InfinitePlace E × n))) = 1 := by sorry

theorem Space.isThetaFunction_iff :
    IsThetaFunction (idealLattice E n) F ↔ ∃ c : ℂ, c • entireTheta V.vacElem = F := by sorry

end StandardSpace

end New
