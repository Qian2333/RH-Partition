import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Global.ExistenceTheorem
import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
import Lib.General.NumberTheory.CMFields
import Lib.General.NumberTheory.FrobeniusOrbits

namespace New

section Grunwald

open NumberField QuotientGroup Subgroup QZChar Valued QZ Algebra Nat SUnit MonoidHom Fact

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

private lemma exists_mem_ker_cyclotomicCharMod_smul_ne_of_forall_pow_ne {p : ℕ} [Fact p.Prime]
    {x : Eˣ} (hx : ∀ z : Eˣ, z ^ p ≠ x) {r : Ω} (hr : r ^ p = algebraMap E Ω x) :
    ∃ g : Gal(Ω/E), g ∈ (cyclotomicCharMod Ω p).ker ∧ g • r ≠ r := by sorry

private lemma exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one
    [IsTotallyComplex E] {p : ℕ} (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) {T : Set (FinPlace E)}
    (h_sup : principalIdele.range ⊔ idelesUnitOff T = ⊤) {U : Subgroup (𝔸f E)ˣ}
    (hU_open : U.IsOpen) (h_pow_mem : ∀ b ∈ idelesUnitOff T, b ^ p ∈ U)
    (h_principal : ∀ x : Eˣ, principalIdele x ∈ U → ψ (principalIdele x) = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),
      p • χ = 0 ∧ ∀ a ∈ U, abelianLift χ (artinMap Gal(Ω/E) a) = ψ a := by sorry

omit [Algebra E Ω] in

private lemma locIdele_mem_idelesUnitOff_of_mem_or_v_eq_one {T : Set (FinPlace E)} {u : FinPlace E}
    {x : (LocField u)ˣ} (hu : u ∈ T ∨ v x.val = 1) : locIdele u x ∈ idelesUnitOff T := by sorry

lemma grunwald [IsTotallyComplex E] {p : ℕ} {S : Set (FinPlace E)} (hp : p.Prime)
    (hS : Set.Finite S) (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),

      p • χ = 0 ∧

      ∀ (u : FinPlace E) (x : (LocField u)ˣ),
        u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 →
        abelianLift χ (artinMap Gal(Ω/E) (locIdele u x)) = ψ (locIdele u x) := by sorry

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

noncomputable abbrev QZChar.symmetrise : ↥(QZChar Gal(Ω/E)) :=
  χ + comap ⟨conjGal, continuous_conjGal⟩ χ

noncomputable abbrev QZChar.ideleChar : (𝔸f E)ˣ →* ℂˣ :=
  expUnit.comp ((abelianLift χ).comp (artinMap Gal(Ω/E)))

private lemma QZChar.symmetrise_val_apply (g : Gal(Ω/E)) :
    (symmetrise χ).val g = χ.val g + χ.val (conjGal g) := by sorry

lemma QZChar.abelianLift_symmetrise (a : (𝔸f E)ˣ) :
    abelianLift (symmetrise χ) (artinMap Gal(Ω/E) a) =
      abelianLift χ (artinMap Gal(Ω/E) a) * abelianLift χ (artinMap Gal(Ω/E) (star a)) := by sorry

end Grunwald

section StepField

open NumberField Ideal Algebra ComplexEmbedding Cohomology Subgroup QZChar QZ FractionalIdeal
  RingOfIntegers

variable {E : Type} [Field E] [EmbeddedNumberField E]

section

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

noncomputable abbrev QZChar.stepField : IntermediateField E Ω := fixedFieldOf (ker (symmetrise χ))

instance : IsCMField (stepField χ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.Grunwald.525136381._hygCtx._hyg.3", "inst._@.Lib.ClassField.Grunwald.525136381._hygCtx._hyg.6", "inst._@.Lib.ClassField.Grunwald.525136381._hygCtx._hyg.9", "χ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

open scoped Classical in
open InfinitePlace in

noncomputable instance [CMType E] (χ : QZChar Gal(Ω/E)) : CMTypeOver E (stepField χ) where

  Φ u :=
    let e : stepField χ →+* ℂ := u.embedding
    if e.comp (algebraMap E (stepField χ)) = Φ (u.comap (algebraMap E (stepField χ))) then
      e
    else
      star e
  mk_Φ := by aesop
  eq_chosen_iff := by grind [embedding_mk_eq, Φ_mk_eq_or_star_eq, comap_mk, conjugate_comp,
    star_star]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

instance [h : HasPrimitiveRoot5040 E] : HasPrimitiveRoot5040 (stepField χ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.Grunwald.1971515800._hygCtx._hyg.3", "inst._@.Lib.ClassField.Grunwald.1971515800._hygCtx._hyg.6", "inst._@.Lib.ClassField.Grunwald.1971515800._hygCtx._hyg.9", "χ", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma QZChar.not_dvd_differentIdeal_stepField {u : FinPlace (stepField χ)}
    (h_inertia : ∀ {A : ClosurePlace},
      IsPlaceOver A (u.below E) → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField χ)) := by sorry

private lemma range_intTrace_stepField_eq_top {p : ℕ} (h_rank : Module.finrank E (stepField χ) = p)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ := by sorry

lemma isStep_stepField [HasPrimitiveRoot5040 E] {p : ℕ} (hp : Nat.Prime p) (hχ : p • χ = 0)
    (hχ_sym_ne : symmetrise χ ≠ 0)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    IsStep (stepField χ) (ideleChar χ) ∧ Module.finrank E (stepField χ) = p := by sorry

end StepField

end New

section WeilDataExtension

open NumberField WithZero Valued Ideal IsDedekindDomain HeightOneSpectrum FiniteMultiplicity Finset
  New WeilData RingHom

lemma New.Φ_algebraMap_eq_Φ_comap {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (u : InfinitePlace L) (r : E) :
    Φ u (algebraMap E L r) = Φ (u.comap (algebraMap E L)) r := by sorry

lemma New.prod_Φ_eq_Φ_norm {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (w : InfinitePlace E) (x : L) :
    ∏ u : InfinitePlace L with u.comap (algebraMap E L) = w, Φ u x = Φ w (Algebra.norm E x) := by sorry

lemma New.nonempty_splittingChar_of_cmTypeOver {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [CMTypeOver E L] [SplittingChar E] :
    Nonempty (SplittingChar L) := by sorry

lemma New.multiplicity_star_differentIdeal {L : Type} [Field L] [CMType L] (u : FinPlace L) :
    multiplicity (star u).asIdeal (differentIdeal ℤ (𝓞 L)) =
      multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by sorry

lemma New.multiplicity_differentIdeal_eq_ramificationIdx'_mul_of_not_dvd {E L : Type} [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra E L] (u : FinPlace L)
    (h_not_dvd : ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
      (u.below E).asIdeal.ramificationIdx' u.asIdeal *
        multiplicity (u.below E).asIdeal (differentIdeal ℤ (𝓞 E)) := by sorry

lemma New.WeilData.log_valuation_j_of_star_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (w : FinPlace E) (hw_fix : star w = w) :
    (w.valuation E j).log =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 * (v (α.val w)).log := by sorry

lemma New.nonempty_weilData_of_not_dvd_differentIdeal {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [h : CMTypeOver E L] [WeilData E] [HasPrimitiveRoot5040 L]
    (h_unram : ∀ u : FinPlace L, star u = u → ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    Nonempty (WeilData L) := by sorry

end WeilDataExtension

section GrunwaldStep

open New NumberField Valued QZChar

structure New.GaloisRep.IsStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E] [CMType E]
    {w : FinPlace E} (A : ClosurePlace) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)) : Prop where

  nonempty_weilData : Nonempty (WeilData (stepField ν))

  isStep : IsStep (stepField ν) (ideleChar ν)

  finrank_eq : Module.finrank E (stepField ν) = p

  isSplit : u.IsSplit

  below_eq_iff (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u

  isPlaceOver : IsPlaceOver A u

  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1

  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x

lemma New.GaloisRep.apply_eq_one_of_natCast_mem_asIdeal {E : Type} [Field E] [NumberField E]
    {w : FinPlace E} {p : ℕ} (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1)
    (hpw : (p : 𝓞 E) ∈ w.asIdeal) (x : (LocField w)ˣ) (hx : v x.val = 1) : χ x = 1 := by sorry

private structure New.GaloisRep.IsGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] (w : FinPlace E) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) : Prop where

  nsmul_eq_zero : p • ν = 0

  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1

  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x

  abelianLift_artinMap_locIdele (u : FinPlace E) (x : (LocField u)ˣ)
    (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) (hx : v x.val = 1) :
    abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1

private lemma New.GaloisRep.exists_isGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [HasPrimitiveRoot5040 E] {w : FinPlace E} {p : ℕ} (hw : w.IsSplit) (hp : p.Prime)
    (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ ν : QZChar Gal(Ω/E), IsGrunwaldChar w χ p ν := by sorry

lemma New.GaloisRep.exists_isStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [WeilData E] {w : FinPlace E} {A : ClosurePlace} {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_ne : χ ≠ 1)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by sorry

lemma New.GaloisRep.exists_step_of_local_char {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] {w : FinPlace E} {A : ClosurePlace} [WeilData E] {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    {x₀ : (LocField w)ˣ} (hx₀ : χ x₀ ≠ 1) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by sorry

end GrunwaldStep
