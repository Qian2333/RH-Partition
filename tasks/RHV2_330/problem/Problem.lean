import Lib.Weil.Construction.FiniteMultiplier

noncomputable section

namespace New

open NumberField Filter MeasureTheory Matrix ComplexConjugate AddSubgroup QuotientAddGroup
  OpenAddSubgroup Quotient stdLattice Submodule AddChar Set Prod

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (n : Type*) [Fintype n] [DecidableEq n] (S : Set (FinPlace E))

def integralBox : AddSubgroup (n → 𝔸f E) :=
  (stdLattice E n).comap (idem S • AddMonoidHom.id (n → 𝔸f E))

open scoped Classical in

def boxIndicator (x : n → 𝔸f E) : ℂ := if x ∈ integralBox n S then (1 : ℂ) else 0

variable {n}

@[local grind]
class IsSchwartzBruhat (Ψ : (n → 𝔸f E) → ℂ) where

  idem_smul (x : n → 𝔸f E) : Ψ (idem S • x) = Ψ x

  locally_constant : IsLocallyConstant Ψ

  compact_support : ∃ C : Set (n → 𝔸f E), IsCompact C ∧ ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C

@[simps! apply_val_fst]
def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ :=
  finIdeleIncl.comp (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))

abbrev cosetIndicator (t : (𝔸f E)ˣ) (z x : n → 𝔸f E) : ℂ := boxIndicator n S (t⁻¹.val • (x - z))

variable {S} (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

open scoped Classical in
omit [IsCMField E] [Fintype n] [DecidableEq n] in
@[simp]
lemma boxIndicator_apply (x : n → 𝔸f E) :
    boxIndicator n S x = (if x ∈ integralBox n S then 1 else 0) := by sorry

omit [IsCMField E] [Fintype n] [DecidableEq n] in
lemma mem_integralBox {x : n → 𝔸f E} : x ∈ integralBox n S ↔ ∀ i : n, idem S * x i ∈ Ô E := by sorry

omit [IsCMField E] [DecidableEq n] in
lemma isOpen_integralBox : (integralBox n S).IsOpen := by sorry

open scoped Classical in

@[simp]
lemma detOn_apply (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    (detOn S g.val).val.2 w = (if w ∈ S then (g.atPlace w).val.det else 1) := by sorry

lemma detOn_eq_prod (T : Finset (FinPlace E)) :
    detOn T g.val = ∏ w ∈ T, locFullIdele w (g.atPlace w).det := by sorry

end

attribute [local grind] IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E)) (g : Gf E n) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

def schrodingerAct [WeilData E] (y : n → 𝔸f E) : Module.End ℂ ((n → 𝔸f E) → ℂ) :=
  LinearMap.pi fun x ↦ selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) • LinearMap.proj
    (x + y)

omit [DecidableEq n] in

lemma schrodingerAct_apply [WeilData E] (y x : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y f x = selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) * f
      (x + y) := by sorry

abbrev schrodingerCombination [WeilData E] : ((n → 𝔸f E) →₀ ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ :=
  Finsupp.lift ((n → 𝔸f E) → ℂ) ℂ (n → 𝔸f E) (schrodingerAct S · (boxIndicator n S))

def localInner (Ψ Ψ' : (n → 𝔸f E) → ℂ) : ℂ :=
  ∫ x : n → 𝔸f E in integralBox n Sᶜ, conj (Ψ x) * Ψ' x ∂latticeMeasure E n

variable {S}

omit [Fintype n] [DecidableEq n] in

lemma integralBox_compl_inter :
    SetLike.coe (integralBox n Sᶜ) ∩ integralBox n S = stdLattice E n := by sorry

lemma isLocallyConstant_selfDualAddChar [WeilData E] : IsLocallyConstant (selfDualAddChar E) := by sorry

open scoped Classical in

instance isSchwartzBruhat_boxIndicator : IsSchwartzBruhat S (boxIndicator n S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.3945718609._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.3945718609._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.3945718609._hygCtx._hyg.10", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace IsSchwartzBruhat

section

omit [DecidableEq n]

lemma comp {m : Type*} [Fintype m] {A : Matrix n m (𝔸f E)} (B : Matrix m n (𝔸f E))
    (h_left_inv : ∀ y : m → 𝔸f E, B *ᵥ A *ᵥ y = y) (y : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : m → 𝔸f E ↦ Ψ (A *ᵥ x + y) := by sorry

instance comp_add (y : n → 𝔸f E) : IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (x + y) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1609400224._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1609400224._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1609400224._hygCtx._hyg.10", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1609400224._hygCtx._hyg.13", "S", "Ψ", "hΨ", "y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance comp_mulVec (g : GL n (𝔸f E)) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (g.val *ᵥ x) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1358890974._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1358890974._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1358890974._hygCtx._hyg.10", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.1358890974._hygCtx._hyg.13", "S", "Ψ", "hΨ", "g"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma eq_sum_cosetIndicator (t : (𝔸f E)ˣ)
    (h_per : ∀ x : n → 𝔸f E, Ψ x ≠ 0 → ∀ y : n → 𝔸f E,
      t⁻¹.val • (y - x) ∈ integralBox n S → Ψ y = Ψ x) :
    ∃ A : Finset (n → 𝔸f E), (∀ q ∈ A, Ψ q ≠ 0) ∧ Ψ = ∑ q ∈ A, Ψ q • cosetIndicator S t q := by sorry

open scoped Pointwise in

lemma integrableOn_mul {F : (n → 𝔸f E) → ℂ} (hF : Continuous F) :
    IntegrableOn (fun x : n → 𝔸f E ↦ F x * Ψ x) (integralBox n Sᶜ) (latticeMeasure E n) := by sorry

lemma mem_of_cosets (P : Submodule ℂ ((n → 𝔸f E) → ℂ))
    (h_small : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ U ∈ nhds y,
      ∀ (t : (𝔸f E)ˣ) (z : n → 𝔸f E), t.val ∈ Ô E →
        (∀ x : n → 𝔸f E, t⁻¹.val • (x - z) ∈ integralBox n S → idem S • x ∈ U) →
        cosetIndicator S t z ∈ P) :
    Ψ ∈ P := by sorry

end

end IsSchwartzBruhat

open scoped Classical in

instance (t : (𝔸f E)ˣ) (z : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ cosetIndicator S t z x := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.2753045888._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.2753045888._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.2753045888._hygCtx._hyg.10", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.2753045888._hygCtx._hyg.13", "S", "t", "z"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

include hS in

lemma idem_mul_star : idem S * star (idem S) = 0 := by sorry

include hS in

lemma idem_conjClosure_eq_add_star : idem S.conjClosure = idem S + star (idem S) := by sorry

variable [WeilData E]

section

omit [DecidableEq n]

include hS in

lemma schrodingerAct_schrodingerAct (y y' : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y (schrodingerAct S y' f) =
      (stdLattice.finHeisenberg E n).β (idem S.conjClosure • y) (idem S.conjClosure • y') •
        schrodingerAct S (y + y') f := by sorry

include hS in

lemma semichar_smul_schrodingerAct (y : n → 𝔸f E) (Ψ : (n → 𝔸f E) → ℂ) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y Ψ =
      fun x : n → 𝔸f E ↦
        selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) * Ψ (x + y) := by sorry

include hS in

lemma schrodingerAct_boxIndicator {y : n → 𝔸f E} (hy : y ∈ integralBox n S.conjClosure) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y (boxIndicator n S) =
      boxIndicator n S := by sorry

end

namespace IsSchwartzBruhat

include hS in
omit [DecidableEq n] in

lemma schrodingerAct_idem (y : n → 𝔸f E) :
    schrodingerAct S (idem S • y) Ψ = fun x : n → 𝔸f E ↦ Ψ (x + y) := by sorry

include hS in
omit [DecidableEq n] in

lemma schrodingerAct_star_idem_smul (y : n → 𝔸f E) :
    schrodingerAct S (star (idem S) • y) Ψ =
      fun x : n → 𝔸f E ↦ selfDualAddChar E (star y ⬝ᵥ idem S • x) * Ψ x := by sorry

include hS in

instance (y : n → 𝔸f E) : IsSchwartzBruhat S (schrodingerAct S y Ψ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.728294106._hygCtx._hyg.3", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.728294106._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.728294106._hygCtx._hyg.10", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.728294106._hygCtx._hyg.13", "S", "Ψ", "hΨ", "inst._@.Lib.Weil.MixedModel.SchwartzBruhat.728294106._hygCtx._hyg.38", "y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma _root_.New.Space.mem_range_schrodingerCombination {S : Set (FinPlace E)}
    (hS : S.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ} (hΦ : IsSchwartzBruhat S Φ) :
    ∃ c : (n → 𝔸f E) →₀ ℂ, schrodingerCombination S c = Φ := by sorry

end IsSchwartzBruhat

end New

end
