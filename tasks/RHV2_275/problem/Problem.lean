import Lib.Adelic.Unitary.CongruenceLevels
import Lib.General.Analysis.FiniteFourier
import Lib.Weil.Construction.WeilData

noncomputable section

namespace New

open SplittingChar NumberField Ideal Quotient IsDedekindDomain HeightOneSpectrum WithZero Valued
  RingEquiv

section

variable {E : Type*} [Field E] [NumberField E]

lemma exists_idele_v_eq_exp_neg_multiplicity {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ t : (𝔸f E)ˣ,
      (∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) ∧
      ∀ w : HeightOneSpectrum (𝓞 E), ¬I ≤ w.asIdeal → t.val w = 1 := by sorry

lemma under_span_singleton_of_v_eq {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) {t : Ô E}
    (ht : ∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) :
    (span {t}).under (𝓞 E) = I := by sorry

lemma forall_smul_mem_Ô_iff_of_map_eq_span {I : Ideal (𝓞 E)} {t : 𝔸f E} (ht_mem : t ∈ Ô E)
    (ht : I.map (algebraMap (𝓞 E) (Ô E)) = span {⟨t, ht_mem⟩}) (y : 𝔸f E) :
    (∀ c ∈ I, c • y ∈ Ô E) ↔ t * y ∈ Ô E := by sorry

lemma exists_reduction_and_idele_generator {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ ρ : Ô E →+* 𝓞 E ⧸ I,
      (∀ a : 𝓞 E, ρ (algebraMap (𝓞 E) (Ô E) a) = a) ∧
      (∀ {x : Ô E}, ρ x = 0 ↔ x ∈ I.map (algebraMap (𝓞 E) (Ô E))) ∧
      ∃ t : (𝔸f E)ˣ,
        (t.val ∈ Ô E ∧
         (∀ w : HeightOneSpectrum (𝓞 E), ¬I ≤ w.asIdeal → t.val w = 1) ∧
         ∀ x : Ô E, ρ x = 0 ↔ t⁻¹.val * x ∈ Ô E) ∧
        (∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) ∧
        ∀ y : 𝔸f E, (∀ c ∈ I, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E := by sorry

end

variable {E : Type*} [Field E] [CMType E] [SplittingChar E]

lemma upsilon_toAdele (x : Eˣ) : υ.val (x.map (toAdele (E := E)) : (𝔸 E)ˣ) = 1 := by sorry

lemma upsilon_eq_prod_mul_of_v_eq {x : (𝔸 E)ˣ} (y : (𝔸f E)ˣ)
    (h_val : ∀ w : HeightOneSpectrum (𝓞 E), v (x.val.2 w) = v (y.val w)) :
    υ.val x = (∏ τ : InfinitePlace E, x.val.1 τ / ‖x.val.1 τ‖) * υ.val (finIdeleIncl y) := by sorry

lemma upsilon_eq_atUniformizer_zpow (w : FinPlace E) {x : (𝔸 E)ˣ}
    (h_unit : ∀ u : FinPlace E, u ≠ w → v (x.val.2 u) = 1) :
    υ.val x = (∏ τ : InfinitePlace E, x.val.1 τ / ‖x.val.1 τ‖) *
      υ.atUniformizer w ^ (-log (v (x.val.2 w))) := by sorry

lemma upsilon_atUniformizer_mul_star (w : FinPlace E) :
    υ.atUniformizer w * υ.atUniformizer (star w) = 1 := by sorry

end New

lemma Nat.Coprime.valuation_eq_one {Ω : Type*} [Field Ω] {B : ValuationSubring Ω} {p q : ℕ}
    (hpq : p.Coprime q) (hp_lt : B.valuation p < 1) : B.valuation q = 1 := by sorry

instance New.isAdelic_Ô {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
    [HasPrimitiveRoot5040 E] : IsAdelic (Ô E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.LocalFactors.1683721562._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.LocalFactors.1683721562._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.LocalFactors.1683721562._hygCtx._hyg.9", "inst._@.Lib.Adelic.Adeles.LocalFactors.1683721562._hygCtx._hyg.12"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section LocalDefs

open MeasureTheory

namespace New

variable {X : Type*} [TopologicalSpace X] {s : Set X} {φ : X → ℂ} {Γ Y Z : Type*}
  [TopologicalSpace Γ] [TopologicalSpace Y]

def schwartzBruhat (s : Set X) : Submodule ℂ (X → ℂ) :=
  Submodule.ofLinearComb {f : X → ℂ | IsLocallyConstant f ∧ HasCompactSupport f ∧ f.support ⊆ s}
      ⟨0, IsLocallyConstant.zero, HasCompactSupport.zero, nofun⟩ <| by
    intro f ⟨f_const, f_compact, f_supp⟩ g ⟨g_const, g_compact, g_supp⟩ a b
    rw [Function.support_subset_iff'] at f_supp g_supp
    exact ⟨f_const.comp₂ g_const fun x y ↦ a * x + b * y, f_compact.mul_left.add g_compact.mul_left,
      Function.support_subset_iff'.2 fun x hx ↦ by simp [f_supp x hx, g_supp x hx]⟩

lemma schwartzBruhat.comp [T2Space X] {t : Set Y} (hφ : φ ∈ schwartzBruhat s) {f : Y → X}
    (g : X → Y) (hgf : g.LeftInverse f) (hs : s.MapsTo g t)
    (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    φ ∘ f ∈ schwartzBruhat t := by sorry

lemma eventually_eqOn_of_isLocallyConstant_uncurry {ψ : Γ → X → Z}
    (hψ : IsLocallyConstant ψ.uncurry) {K : Set X} (hK : IsCompact K) (k : Γ) :
    ∀ᶠ γ : Γ in nhds k, ∀ x ∈ K, ψ γ x = ψ k x := by sorry

lemma schwartzBruhat.isLocallyConstant_curry (hφ : φ ∈ schwartzBruhat s) (f : Γ → Y → X)
    (g : Γ → X → Y) (hgf : ∀ (γ : Γ) (y : Y), g γ (f γ y) = y)
    (hf : Continuous ↿f := by fun_prop) (hg : Continuous ↿g := by fun_prop) :
    IsLocallyConstant fun (γ : Γ) (y : Y) ↦ φ (f γ y) := by sorry

lemma integral_mem_of_isLocallyConstant [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → Z → ℂ} (hf : IsLocallyConstant f)
    {P : Submodule ℂ (Z → ℂ)} (h_mem : ∀ g : Y, f g ∈ P) :
    (fun z : Z ↦ ∫ g : Y, f g z ∂μ) ∈ P := by sorry

class SemilocalField (F : Type*) extends CommRing F, TopologicalSpace F, MeasureSpace F,
  IsTopologicalRing F, PolishSpace F, LocallyCompactSpace F, BorelSpace F,
  volume.IsAddHaarMeasure where

  O : Subring F

  ϖ : Fˣ

  ϖ_mem : ↑ϖ ∈ O

  isCompact_O : IsCompact (O : Set F)

  volume_O : volume O = 1

  isOpen_O : _root_.IsOpen O.carrier

  isTopologicallyNilpotent_ϖ : IsTopologicallyNilpotent ϖ.1

  isValuationPair : IsValuationPair O

variable {F : Type} [V : SemilocalField F] (χ : MulChar F ℂ)

open SemilocalField

@[simp]
abbrev IsIntegralUnit (x : F) : Prop := x ∈ O ∧ ∃ s ∈ O, s * x = 1

open scoped Classical in

def invOnUnits (x : F) : ℂ := if IsIntegralUnit x then (χ x)⁻¹ else 0

class TameLocalChar where

  ResidueRing : Type

  [commRing : CommRing ResidueRing]

  [finite : Finite ResidueRing]

  reduction : V.O →+* ResidueRing

  resChar : MulChar ResidueRing ℂ

  reduction_surjective_and_eq_zero_iff : Function.Surjective reduction ∧ ∀ x : O,
    reduction x = 0 ↔ ϖ⁻¹.1 * x.1 ∈ O

  isPrimitive_resChar_and_invOnUnits_eq :
      Exchange.IsPrimitiveMulChar resChar ∧ ∀ x : O, invOnUnits χ x.1 = resChar (reduction x)

attribute [instance_reducible, instance] TameLocalChar.commRing
attribute [instance] TameLocalChar.finite

lemma isIntegralUnit_iff_isUnit {u : V.O} : IsIntegralUnit u.val ↔ IsUnit u := by sorry

def HasIntegralConductor (ψ : AddChar F ℂ) : Prop :=
  Continuous ψ ∧ ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O

end New

end LocalDefs

namespace New

open Valued Subring

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))

abbrev LocProd : Type := ∀ w : P, LocField w.val

variable {P}

noncomputable instance : SemilocalField (LocProd P) where
  O := .copy (⨅ i : P, v.integer.comap (Pi.evalRingHom (fun w : P ↦ LocField w.val) i))
    (Set.univ.pi fun i : P ↦ (LocInt i.val : Set (LocField i.val))) <| by
      ext x
      simp [v.mem_integer_iff, mem_LocInt]
  ϖ := MulEquiv.piUnits.symm fun i : P ↦ uniformizer i.val
  ϖ_mem i _ := by simp +decide [mem_LocInt]
  isCompact_O := isCompact_univ_pi fun i : P ↦ isCompact_LocInt i.val
  volume_O := (MeasureTheory.volume_pi_pi _).trans (by simp)
  isOpen_O := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_integer (LocField i.val)
  isTopologicallyNilpotent_ϖ :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_zero_pow_of_v_lt_one (by simp +decide)
  isValuationPair a b := by

    have h_local (i : P) : ∃ e ∈ LocInt i.val, ∃ y ∈ LocInt i.val, ∃ z ∈ LocInt i.val,
        e * e = e ∧ y * (a i - e * (a i - b i)) = a i ∧ z * (a i - e * (a i - b i)) = b i := by
      obtain ⟨e, he_idem, he_le⟩ := isValuationPair_valuationSubring (LocInt i.val) (a i) (b i)
      simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        at he_le
      obtain ⟨⟨y, hy⟩, z, hz⟩ := he_le
      exact ⟨e, e.prop, y, y.prop, z, z.prop, he_idem, hy, hz⟩
    choose e he_mem y hy_mem z hz_mem he_idem hy hz using h_local
    refine ⟨⟨e, fun i _ ↦ he_mem i⟩, funext he_idem, ?_⟩
    simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨⟨⟨y, fun i _ ↦ hy_mem i⟩, funext hy⟩, ⟨z, fun i _ ↦ hz_mem i⟩, funext hz⟩

lemma mem_O_locProd {x : LocProd P} : x ∈ SemilocalField.O ↔ ∀ i : P, v (x i) ≤ 1 := by sorry

end New

end
