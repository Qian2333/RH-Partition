import Lib.ClassField.GaloisCohomology.KummerCyclicClasses
import Lib.ClassField.Places.Ideles
import Lib.GaloisRep.Hilbert90.UnitaryGroups

noncomputable section

namespace New

variable (E : Type*) [Field E] [CMType E]
  (G : Type*) [Monoid G] [TopologicalSpace G]

@[simp]
lemma circleChar_inv_apply (χ : G →ₜ* Circle) (x : G) : χ⁻¹ x = (χ x)⁻¹ := by sorry

def charsTrivialOnPrincipal (f : G → 𝔸 E) : Subgroup (G →ₜ* Circle) where
  carrier := {χ : G →ₜ* Circle | ∀ x : G, f x ∈ toAdele.range → χ x = 1}
  mul_mem' hχ hχ' x hx := by simp [hχ x hx, hχ' x hx]
  one_mem' := by simp
  inv_mem' hχ x hx := by simp [hχ x hx]

abbrev HeckeChar : Type _ := ↥(charsTrivialOnPrincipal E (𝔸 E)ˣ Units.val)

abbrev AutChar : Type _ := ↥(charsTrivialOnPrincipal E (unitary (𝔸 E)) Subtype.val)

variable {E}
  {R : Type*} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R] [ContinuousStar R]

def HeckeChar.finPart : HeckeChar E →* (𝔸f E)ˣ →* ℂˣ :=
  MonoidHom.mk' (fun χ ↦ Circle.toUnits.comp (χ.1.toMonoidHom.comp finIdeleIncl)) (by aesop)

def HeckeChar.atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ℂ :=
  (χ.finPart (locIdele w (uniformizer w))).val

def divStar : Rˣ →ₜ* unitary R where
  toMonoidHom :=
    MonoidHom.mk' (fun x ↦
        ⟨x * star ↑x⁻¹, (x.mul_inv_mem_unitary (star x)).2 (by simp [mul_comm])⟩) <| by
      simp
      grind
  continuous_toFun := by fun_prop

lemma coe_divStar (x : Rˣ) : (divStar x).val = x * star ↑x⁻¹ := by sorry

lemma comp_divStar_mem_charsTrivialOnPrincipal (μ : AutChar E) :
    μ.val.comp divStar ∈ charsTrivialOnPrincipal E (𝔸 E)ˣ Units.val := by sorry

@[simps! -isSimp]
def AutChar.baseChange : AutChar E →* HeckeChar E :=
  MonoidHom.mk' (fun μ ↦ ⟨μ.1.comp divStar, comp_divStar_mem_charsTrivialOnPrincipal μ⟩) fun _ _ ↦
    rfl

lemma AutChar.baseChange_toUnits (ν : AutChar E) (w : unitary (𝔸 E)) :
    ν.baseChange.val (Unitary.toUnits w) = ν.val (w * w) := by sorry

class AutChar.HasWeight (μ : AutChar E) (e : outParam (NumberField.InfinitePlace E → ℤ))
    (ψ : outParam (∀ w : FinPlace E, MulChar (ResField w) ℂ)) where

  finite_ramification : {w : FinPlace E | ψ w ≠ 1}.Finite

  apply_eq (u : unitary (𝔸 E)) (h : (u : 𝔸 E).snd ∈ Ô E) :
      μ.val u = (∏ v : NumberField.InfinitePlace E, (u : 𝔸 E).fst v ^ e v) *
          ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, h⟩)

end New

section CharacterLevels

open NumberField IsCMField Subgroup QuotientGroup

namespace New

variable {E : Type*} [Field E] [CMType E]
  (S : Finset (FinPlace E)) (u : unitary (𝔸 E))

def rationalU1 : Subgroup (unitary (𝔸 E)) where
  toSubmonoid := Submonoid.comap (unitary (𝔸 E)).subtype toAdele.range.toSubsemiring.toSubmonoid

  inv_mem' := fun ⟨x, hx⟩ ↦ ⟨star x, (star_toAdele x).symm.trans (congrArg star hx)⟩

open Prod

def integralU1 {E : Type*} [Field E] [NumberField E] [IsCMField E] (S : Finset (FinPlace E)) :
    Subgroup (unitary (𝔸 E)) :=
  ofDiv {u : unitary (𝔸 E) | ∃ h : (u : 𝔸 E).2 ∈ Ô E, ∀ w ∈ S, reduceAt w ⟨(u : 𝔸 E).2, h⟩ = 1}
    ⟨1, one_mem (Ô E), fun w _ ↦ map_one (reduceAt w)⟩ (by

      rintro u ⟨hu, hu_red⟩ v ⟨hv, hv_red⟩
      have h_int : (u : 𝔸 E).2 * star (v : 𝔸 E).2 ∈ Ô E := mul_mem hu (star_mem_Ô hv)
      refine ⟨h_int, fun w hw ↦ ?_⟩
      simpa [Unitary.star_mul_self_of_mem, hu_red, hv_red, hw, mul_assoc, ← snd_mul,
        ← snd_star] using! (map_mul (reduceAt w) ⟨_, h_int⟩ ⟨_, hv⟩).symm)

private lemma mem_integralU1_iff {S : Finset (FinPlace E)} {u : unitary (𝔸 E)} :
    u ∈ integralU1 S ↔
      ∃ h : (u : 𝔸 E).snd ∈ Ô E, ∀ w : FinPlace E, w ∈ S → reduceAt w ⟨(u : 𝔸 E).snd, h⟩ = 1 := by sorry

variable {E : Type*} [Field E] [NumberField E] in
private lemma reduceAt_eq_one_iff {w : FinPlace E} {x : Ô E} :
    reduceAt w x = 1 ↔ Valued.v (x.val w - 1) < 1 := by sorry

lemma isOpen_integralU1 : (integralU1 S).IsOpen := by sorry

lemma mem_integralU1_of_snd_eq_one {S : Finset (FinPlace E)} (hu : (u : 𝔸 E).snd = 1) :
    u ∈ integralU1 S := by sorry

lemma exists_snd_div_divStar_finIdeleIncl_eq_one :
    ∃ y : (𝔸f E)ˣ, ((u / divStar (finIdeleIncl y) : unitary (𝔸 E)) : 𝔸 E).snd = 1 := by sorry

lemma divStar_eq_of_eq_mul_star {y : (𝔸 E)ˣ} {u : unitary (𝔸 E)}
    (h_eq : (y : 𝔸 E) = (u : 𝔸 E) * star (y : 𝔸 E)) :
    divStar y = u := by sorry

theorem exists_eq_mul_star {K : Type*} [Field K] [StarRing K] {j : K} (hj_ne : j ≠ 0)
    (hj_star : star j = -j) {a : K} (ha_norm : a * star a = 1) :
    ∃ b : K, b ≠ 0 ∧ b = a * star b := by sorry

lemma divStar_surjective : Function.Surjective (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)) := by sorry

lemma AutChar.baseChange_injective :
    Function.Injective (AutChar.baseChange : AutChar E →* HeckeChar E) := by sorry

def reduceU1 {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : FinPlace E) : integralU1 (∅ : Finset (FinPlace E)) →* (ResField w)ˣ :=
  ((reduceAt w).toMonoidHom.comp
    { toFun (u : integralU1 ∅) := ⟨u.val.val.snd, u.property.fst⟩
      map_one' := rfl
      map_mul' := by simp }).toHomUnits

lemma divStar_principalIdele_mem_sup (x : Eˣ) :
    divStar (finIdeleIncl (principalIdele x)) ∈ rationalU1 ⊔ integralU1 S := by sorry

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in

lemma divStar_mem_integralU1_empty {y : (𝔸f E)ˣ} (hy : y ∈ idelesUnitOff ∅) :
    divStar (finIdeleIncl y) ∈ integralU1 (∅ : Finset (FinPlace E)) := by sorry

abbrev AdelicU1ClassGroup {E : Type*} [Field E] [CMType E] (S : Finset (FinPlace E)) :
    Type _ :=
  unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S

lemma exists_mk_divStar_eq (q : unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) :
    ∃ y : (𝔸f E)ˣ, (divStar (finIdeleIncl y) : unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) = q := by sorry

instance finite_u1_classGroup : Finite (unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.Basic.1396778137._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.Basic.1396778137._hygCtx._hyg.6", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma card_u1_classGroup_dvd_classNumber :
    Nat.card (unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 (∅ : Finset (FinPlace E))) ∣
      classNumber E := by sorry

end New

end CharacterLevels

section CharacterExistence

open NumberField Units QuotientGroup Unitary Subgroup Circle CStarRing Function

namespace New

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (u : unitary (𝔸 E)) {S : Finset (FinPlace E)}

lemma mem_integralU1_empty_of_snd_mem_Ô {u : unitary (𝔸 E)} (h : (u : 𝔸 E).snd ∈ Ô E) :
    u ∈ integralU1 (∅ : Finset (FinPlace E)) := by sorry

lemma snd_mem_Ô_of_mem_integralU1 {S : Finset (FinPlace E)} {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 S) : (u : 𝔸 E).snd ∈ Ô E := by sorry

lemma reduceAt_eq_one_of_mem_integralU1 {S : Finset (FinPlace E)} {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 S) {w : FinPlace E} (hw : w ∈ S) :
    reduceAt w ⟨(u : 𝔸 E).snd, snd_mem_Ô_of_mem_integralU1 hu⟩ = 1 := by sorry

lemma val_reduceU1 (w : FinPlace E) {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 (∅ : Finset (FinPlace E))) :
    (reduceU1 w ⟨u, hu⟩ : ResField w) =
      reduceAt w ⟨(u : 𝔸 E).snd, snd_mem_Ô_of_mem_integralU1 hu⟩ := by sorry

@[simp↓]
lemma isUnit_reduceAt_unitary (u : unitary (𝔸 E)) (h : (u : 𝔸 E).snd ∈ Ô E) (w : FinPlace E) :
    IsUnit (reduceAt w ⟨(u : 𝔸 E).snd, h⟩) := by sorry

lemma norm_map_unitary (φ : E →+* ℂ) (γ : unitary E) : ‖φ (γ : E)‖ = 1 := by sorry

@[simp]
lemma norm_unitary_fst (u : unitary (𝔸 E)) (v : InfinitePlace E) : ‖(u : 𝔸 E).fst v‖ = 1 := by sorry

lemma pow_torsionOrder_eq_one (γ : unitary E) (h : IsIntegral ℤ (γ : E)) :
    (γ : E) ^ torsionOrder E = 1 := by sorry

lemma finprod_tame_eq_prod_reduceU1 {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (h : (u : 𝔸 E).snd ∈ Ô E) :
    ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, h⟩) =
      ∏ w ∈ S, ψ w (reduceU1 w ⟨u, mem_integralU1_empty_of_snd_mem_Ô h⟩) := by sorry

end

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

lemma exists_unitary_of_mem_rationalU1 {u : unitary (𝔸 E)} (hu : u ∈ rationalU1) :
    ∃ y : unitary E, toAdele (y : E) = (u : 𝔸 E) := by sorry

namespace AutChar

lemma eq_of_mem_integralU1 {f g : unitary (𝔸 E) → ℂ} (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (h_eq : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      f u = g u * ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩))
    (u : unitary (𝔸 E)) (hu : u ∈ integralU1 S) :
    f u = g u := by sorry

instance HasWeight.one : HasWeight (1 : AutChar E) 0 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.Basic.603995082._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.Basic.603995082._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma HasWeight.mul (h : μ.HasWeight e ψ) (h' : ν.HasWeight e' ψ') :
    (μ * ν).HasWeight (e + e') (ψ * ψ') := by sorry

instance HasWeight.inv [h : μ.HasWeight e ψ] : μ⁻¹.HasWeight (-e) ψ⁻¹ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.Basic.3294888691._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.Basic.3294888691._hygCtx._hyg.6", "ψ", "μ", "e", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma HasWeight.zpow (h : μ.HasWeight e ψ) (n : ℤ) : (μ ^ n).HasWeight (n • e) (ψ ^ n) := by sorry

lemma exists_hasWeight (χ : unitary (𝔸 E) →* ℂ) (h_rat : rationalU1 ≤ χ.ker)
    (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (hχ : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      χ u = (∏ v : InfinitePlace E, (u : 𝔸 E).fst v ^ e v) *
          ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩)) :
    ∃ μ : AutChar E, HasWeight μ e ψ ∧ ∀ u : unitary (𝔸 E), μ.val u = χ u := by sorry

lemma exists_hasWeight_of_prod_eq_one (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (h_one : ∀ (u : unitary E) (hu : algebraMap E (𝔸f E) u ∈ Ô E),
      (∏ v : InfinitePlace E, Φ v (u : E) ^ e v) *
        ∏ w ∈ S, ψ w (reduceAt w ⟨algebraMap E (𝔸f E) u, hu⟩) = 1) :
    ∃ μ : AutChar E, HasWeight μ e ψ := by sorry

noncomputable def tameChars (S : Finset (FinPlace E)) :
    Subgroup (AutChar E × ∀ w : FinPlace E, MulChar (ResField w) ℂ) :=
  ofDiv {μ : AutChar E × ((w : FinPlace E) → MulChar (ResField w) ℂ) |
    HasWeight μ.1 0 μ.2 ∧ ∀ w ∉ S, μ.2 w = 1} ⟨1, HasWeight.one, by simp⟩
    fun _ ⟨hμ, _⟩ _ ⟨hν, _⟩ ↦ ⟨(hμ.mul hν.inv :), by simp_all⟩

lemma exists_mem_tameChars (χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 S) →* ℂ) :

    ∃ μ : tameChars S, ∀ u : unitary (𝔸 E),
      ((μ.val.fst : unitary (𝔸 E) →ₜ* Circle) u : ℂ) = χ ↑u := by sorry

lemma exists_classGroup_char_eq_of_hasWeight_zero {S : Finset (FinPlace E)}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} {μ : AutChar E} (hμ : μ.HasWeight 0 ψ)
    (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1) :
    ∃ χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 S) →* Circle,
      ∀ u : unitary (𝔸 E), χ ↑u = μ.val u := by sorry

instance finite_tameChars : Finite (tameChars S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.Basic.671613939._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.Basic.671613939._hygCtx._hyg.6", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma finite_setOf_hasWeight (e : InfinitePlace E → ℤ)
    (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    {μ : AutChar E | μ.HasWeight e ψ}.Finite := by sorry

lemma HasWeight.isOfFinOrder_apply (h : μ.HasWeight 0 ψ) (u : unitary (𝔸 E)) :
    IsOfFinOrder (μ.val u : ℂ) := by sorry

lemma HasWeight.exists_pow_eq_prod (h : μ.HasWeight e ψ) (hu : (u : 𝔸 E).fst = 1) :
    ∃ n : ℕ, n > 0 ∧ ∃ γ : unitary E,

      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        Valued.v (((u : 𝔸 E).snd ^ n * ((γ : E) : 𝔸f E)) w) = 1) ∧

      (μ.val u : ℂ) ^ n = ∏ v : InfinitePlace E, Φ v (γ : E) ^ e v := by sorry

end AutChar

end New

end CharacterExistence

namespace New.AutChar.HasWeight

variable {E : Type*} [Field E] [CMType E]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

lemma exists_conj (h : μ.HasWeight e ψ) {σ : ℂ ≃+* ℂ}
    {p : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E}
    (hσp : ∀ (v : NumberField.InfinitePlace E) (x : E), σ (Φ v x) = Φ (p v) x) :
    ∃ ν : AutChar E,

      HasWeight ν (e ∘ p.symm) (fun w : FinPlace E ↦ (ψ w).ringHomComp σ) ∧

      ∀ u : unitary (𝔸 E), (u : 𝔸 E).fst = 1 → ν.val u = σ (μ.val u) := by sorry

end New.AutChar.HasWeight

end
