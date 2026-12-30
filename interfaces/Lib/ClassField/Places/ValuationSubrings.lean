import Lib.Adelic.Adeles.Basic
import Lib.ClassField.Places.ProfiniteGalois
import Lib.General.Algebra.AdicCompletion
import Lib.General.Topology

noncomputable section

section Places

open New NumberField IsDedekindDomain.HeightOneSpectrum Pointwise Ideal Cohomology WithZero
  Valuation Nat IsScalarTower RingOfIntegers IsLocalRing Algebra IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

namespace New.Cohomology

variable (A) in

theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A := by sorry

def centrePrime (K : Type*) [Field K] [Algebra K Ω] (A : ValuationSubring Ω) : Ideal (𝓞 K) :=
  (maximalIdeal A).comap
    (((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict A (algebraMap_ringOfIntegers_mem A))

lemma mem_centrePrime {x : 𝓞 K} : x ∈ centrePrime K A ↔ valuationVia K A x < 1 := by sorry

instance {k : Type*} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] :
    (A.valuation.comap <| algebraMap K _).HasExtension (A.valuation.comap (algebraMap k Ω)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "Ω", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.11", "A", "k", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.38", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.41", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.45", "inst._@.Lib.ClassField.Places.ValuationSubrings.2445593183._hygCtx._hyg.49"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem isUniformiser_iff_of_isEquiv (h_equiv : (A.valuation.comap (algebraMap K Ω)).IsEquiv w)
    (h_exists : ∃ p : K, w p = exp (-1)) {π : K} :
    IsUniformiser A π ↔ w π = exp (-1) := by sorry

end Cohomology

instance : (centrePrime K A).IsPrime := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "Ω", "inst._@.Lib.ClassField.Places.ValuationSubrings.2287423946._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ValuationSubrings.2287423946._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ValuationSubrings.2287423946._hygCtx._hyg.11", "A"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

theorem of_le_centrePrime [NumberField K]
    (h_le : v.asIdeal ≤ centrePrime K A) : IsPlaceOver A v := by sorry

lemma isPlaceOver_below {u : FinPlace L} (hu : IsPlaceOver A u) : IsPlaceOver A (u.below K) := by sorry

lemma centrePrime_liesOver (h : IsPlaceOver A v) : (centrePrime Ω A).LiesOver v.asIdeal := by sorry

lemma isEquiv [NumberField K] (h : IsPlaceOver A v) :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by sorry

lemma valuationVia_eq_one_iff [NumberField K] (h : IsPlaceOver A v) {x : K} :
    valuationVia K A x = 1 ↔ v.valuation K x = 1 := by sorry

lemma unique (h : IsPlaceOver A v) (h' : IsPlaceOver A v') : v = v' := by sorry

lemma valuation_natCast_lt_one_iff (h : IsPlaceOver A v) {n : ℕ} : A n < 1 ↔ ↑n ∈ v.asIdeal := by sorry

lemma valuation_natCast_eq_one_iff (h : IsPlaceOver A v) {n : ℕ} : A n = 1 ↔ ↑n ∉ v.asIdeal := by sorry

lemma valuation_q_lt_one [NumberField K] (h : IsPlaceOver A v) : A v.q < 1 := by sorry

lemma isUniformiser_iff [NumberField K] (h : IsPlaceOver A v) {π : K} :
    IsUniformiser A π ↔ v.valuation K π = exp (-1) := by sorry

lemma smul (h : IsPlaceOver A v) [SMulCommClass Γ K Ω] (g : Γ) : IsPlaceOver (g • A) v := by sorry

end IsPlaceOver

lemma FinPlace.isPlaceOver_placeOver [NumberField K] [Algebra K New.Ω] (v : FinPlace K) :
    IsPlaceOver (placeOver v) v := by sorry

private lemma absNorm_span_natCast_rat {p : ℕ} : absNorm (span {(p : 𝓞 ℚ)}) = p := by sorry

private lemma prime_span_natCast_rat {p : ℕ} (hp : p.Prime) : _root_.Prime (span {(p : 𝓞 ℚ)}) := by sorry

def ratPlace {p : ℕ} (hp : p.Prime) : FinPlace ℚ := ofPrime (prime_span_natCast_rat hp)

lemma q_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).q = p := by sorry

lemma valuation_eq_one_of_ne_ratPlace {p : ℕ} (hp : p.Prime) {w : FinPlace ℚ}
    (hw : w ≠ ratPlace hp) : w.valuation ℚ p = 1 := by sorry

lemma valuation_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).valuation ℚ p = exp (-1) := by sorry

lemma isPlaceOver_ratPlace_of_valuation_lt_one {p : ℕ} (hp : p.Prime) {A : ClosurePlace}
    (hA : A.valuation p < 1) : IsPlaceOver A (ratPlace hp) := by sorry

lemma exists_rat_place_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : FinPlace ℚ,

      (v.q = p ∧ ∀ w : FinPlace ℚ, w ≠ v → w.valuation ℚ p = 1) ∧

      v.valuation ℚ p = exp (-1) ∧

      ∀ A : ClosurePlace, A.valuation p < 1 → IsPlaceOver A v := by sorry

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

instance : Algebra.IsAlgebraic (𝓞 K) Ω := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "Ω", "inst._@.Lib.ClassField.Places.ValuationSubrings.3390131196._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ValuationSubrings.3390131196._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ValuationSubrings.3390131196._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ValuationSubrings.3390131196._hygCtx._hyg.61", "inst._@.Lib.ClassField.Places.ValuationSubrings.3390131196._hygCtx._hyg.74"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsGaloisGroup Γ (𝓞 K) (𝓞 Ω) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "Ω", "Γ", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.15", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.18", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.61", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.67", "G", "inst._@.Lib.ClassField.Places.ValuationSubrings.1789652893._hygCtx._hyg.74"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_isPlaceOver_of_val_ne_one {x : Ω} (hx : x ≠ 0) (hx_val : A x ≠ 1) :
    ∃ v : FinPlace K, IsPlaceOver A v := by sorry

variable {K}

lemma finite_ramified {U : Subgroup Γ} (hU : U.IsOpen) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ A : ValuationSubring Ω, IsPlaceOver (K := K) A v → inertiaGroup Γ A ≤ U := by sorry

variable (Γ)

include h

omit [Algebra.IsAlgebraic K Ω] in

lemma IsPlaceOver.exists_above [Algebra.IsAlgebraic L Ω] :
    ∃ u : FinPlace L, IsPlaceOver A u ∧ u.below K = v := by sorry

lemma IsPlaceOver.exists_smul (hA' : IsPlaceOver A' v) : ∃ g : Γ, g • A = A' := by sorry

end New

end Places

section PadicEmbedding

open NumberField Valued NormedField Valuation ComplexConjugate IntermediateField Module
  IsDenseInducing NNReal

namespace New

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

omit [Fact p.Prime] [CharZero F] [PadicField F p] in
lemma norm_le_one_of_isIntegral {R : Type*} [CommRing R] (ι : R →+* F) {x : R}
    (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 := by sorry

omit [NumberField E] [CharZero F] in
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1 := by sorry

def placeOfEmb : FinPlace E where
  asIdeal := Cohomology.centrePrime E (valuation.comap σ).valuationSubring
  isPrime := Ideal.IsPrime.comap _
  ne_bot h_bot := by

    have h_norm_p : valuation.comap σ (p : E) < 1 := by
      simpa [← NNReal.coe_lt_coe] using norm_p_lt_one
    have h_mem : (p : 𝓞 E) ∈ Cohomology.centrePrime E (valuation.comap σ).valuationSubring :=
      (mem_maximalIdeal_iff E (valuation.comap σ)).mpr h_norm_p
    exact NeZero.ne (p : 𝓞 E) (h_bot.le h_mem)

omit [CharZero F] in

lemma isEquiv_placeOfEmb : (valuation.comap σ).IsEquiv ((placeOfEmb σ).valuation E) := by sorry

omit [CharZero F] in
@[simp]
lemma mem_placeOfEmb (x : 𝓞 E) : x ∈ (placeOfEmb σ).asIdeal ↔ ‖σ x‖ < 1 := by sorry

attribute [irreducible] placeOfEmb

abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) : ℂ →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom

abbrev inducedPrime [PadicIso p] (σ : E →+* ℂ) : FinPlace E := placeOfEmb (ιℓ.toRingHom.comp σ)

omit [CharZero F] in

@[simp high]
lemma natCast_mem_placeOfEmb : (p : 𝓞 E) ∈ (placeOfEmb σ).asIdeal := by sorry

instance : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.3", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.6", "p", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.12", "F", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.16", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.22", "inst._@.Lib.ClassField.Places.ValuationSubrings.3229197847._hygCtx._hyg.25", "σ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_placeOfEmb_extension :
    ∃ φ : LocField (placeOfEmb σ) →+* F,
      Continuous φ ∧
      (∀ x : E, φ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x) ∧
      (∀ x : LocField (placeOfEmb σ), φ x ∈ adjoin ℚ_[p] (Set.range σ)) ∧
      (valuation.comap φ).IsEquiv Valued.v := by sorry

def placeOfEmbExtension : LocField (placeOfEmb σ) →+* F := (exists_placeOfEmb_extension σ).choose

lemma continuous_placeOfEmbExtension : Continuous (placeOfEmbExtension σ) := by sorry

lemma placeOfEmbExtension_algebraMap (x : E) :
    placeOfEmbExtension σ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x := by sorry

lemma placeOfEmbExtension_mem_adjoin (x : LocField (placeOfEmb σ)) :
    placeOfEmbExtension σ x ∈ adjoin ℚ_[p] (Set.range σ) := by sorry

lemma valuation_comap_placeOfEmbExtension_isEquiv :
    (valuation.comap (placeOfEmbExtension σ)).IsEquiv Valued.v := by sorry

def adeleExtension : 𝔸f E →+* F :=
  (placeOfEmbExtension σ).comp (evalAt (placeOfEmb σ))

@[simp]
lemma adeleExtension_algebraMap (x : E) : adeleExtension σ x = σ x := by sorry

@[fun_prop]
lemma continuous_adeleExtension : Continuous (adeleExtension σ) := by sorry

lemma norm_adeleExtension_eq_iff {x : 𝔸f E} (y : 𝔸f E) :
    ‖adeleExtension σ x‖ = ‖adeleExtension σ y‖ ↔ v (x (placeOfEmb σ)) = v (y (placeOfEmb σ)) := by sorry

lemma norm_adeleExtension_le_one {x : 𝔸f E} (hx : x ∈ Ô E) : ‖adeleExtension σ x‖ ≤ 1 := by sorry

variable [IsCMField E]

omit [CharZero F] in

lemma placeOfEmb_comp_star : placeOfEmb (σ.comp conj) = star (placeOfEmb σ) := by sorry

lemma adeleExtension_star :
    ∀ x : 𝔸f E, adeleExtension σ (star x) = adeleExtension (σ.comp conj) x := by sorry

abbrev weightEmbedding {E : Type*} [Field E] [CMType E]
    (ι : ℂ →+* F) (v : InfinitePlace E) : E →+* F :=
  (ι.comp (Φ v)).comp (starRingEnd E)

end New

end PadicEmbedding

section EfgFormula

open NumberField IsDedekindDomain HeightOneSpectrum Ideal New

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [IsGalois K L] (w : FinPlace L)

instance : w.asIdeal.LiesOver (w.below K).asIdeal := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "L", "inst._@.Lib.ClassField.Places.ValuationSubrings.1949860500._hygCtx._hyg.4", "inst._@.Lib.ClassField.Places.ValuationSubrings.1949860500._hygCtx._hyg.7", "inst._@.Lib.ClassField.Places.ValuationSubrings.1949860500._hygCtx._hyg.10", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg :
    {u : FinPlace L | u.below K = w.below K}.ncard *
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) =
      Module.finrank K L := by sorry

end EfgFormula

end
