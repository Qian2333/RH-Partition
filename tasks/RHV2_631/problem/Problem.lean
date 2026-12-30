import Lib.ClassField.Avatar.HeckeBaseChange
import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.SiegelWeil.Tower.RealConeIntegral

noncomputable section

namespace New.Exchange

open MeasureTheory Measure WeilData SemilocalField Space Fintype Real Complex Set
open NumberField (InfinitePlace)

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)

def lValueProd (S : Set (FinPlace E)) (ν : AutChar E) (e : ℕ) : ℝ :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ Finset.Icc 1 e, ‖ν.L S z‖ ^ 2

def lValueProdInt (e : ℤ) : ℝ := lValueProd 𝔠.ramifiedPlaces 𝔠.character e.toNat / lValueProd
  𝔠.ramifiedPlaces 𝔠.character (-e).toNat

def lSharp (z : ℝ) : ℝ := ‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * ∏ w : 𝔠.ramifiedPlaces,
  (w.val.q : ℝ) ^ (z - 1 / 2)

theorem SplitTameChar.weight_ne_zero (𝔠 : SplitTameChar E μ) : μ ≠ 0 := by sorry

theorem SplitTameChar.L_ne_zero {z : ℝ} (hz : 1 ≤ z) : 𝔠.character.L 𝔠.ramifiedPlaces z ≠ 0 := by sorry

theorem lSharp_pos {z : ℝ} (hz : 1 ≤ z) : 0 < lSharp 𝔠 z := by sorry

theorem lValueProd_succ (z : ℕ) :
    lValueProd 𝔠.ramifiedPlaces 𝔠.character (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProd
      𝔠.ramifiedPlaces 𝔠.character z := by sorry

theorem lValueProd_pos (e : ℕ) : 0 < lValueProd 𝔠.ramifiedPlaces 𝔠.character e := by sorry

theorem lValueProdInt_pos (e : ℤ) : 0 < lValueProdInt 𝔠 e := by sorry

theorem lValueProdInt_natCast (z : ℕ) : lValueProdInt 𝔠 z = lValueProd 𝔠.ramifiedPlaces 𝔠.character
  z := by sorry

theorem lValueProdInt_neg_natCast (z : ℕ) :
    lValueProdInt 𝔠 (-z) = (lValueProd 𝔠.ramifiedPlaces 𝔠.character z)⁻¹ := by sorry

theorem lValueProdInt_succ (z : ℕ) :
    lValueProdInt 𝔠 (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 z := by sorry

theorem lValueProdInt_neg (z : ℕ) :
    lValueProdInt 𝔠 (-z) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 (-(z + 1)) := by sorry

open scoped Classical in

def lineFinFactor (p : LocProd 𝔠.ramifiedPlaces) (a : 𝔸f E) : ℂ :=
  if idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * a ∈ Ô E then
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces a) / invOnUnits 𝔠.semilocalChar
      (evalPlaces 𝔠.ramifiedPlaces (star a) * p)
  else 0

lemma lineFinFactor_zero (p : LocProd 𝔠.ramifiedPlaces) : lineFinFactor 𝔠 p 0 = 0 := by sorry

lemma exists_lineFinFactor_uniformizer_eq : ∃ c : (𝔸f E)ˣ,
    finIdeleAbs c⁻¹ = ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ∧
    ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c) := by sorry

lemma valuation_of_lineFinFactor_ne_zero {a : 𝔸f E} (ha : lineFinFactor 𝔠 1 a ≠ 0) :
    (∀ w ∉ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) ≤ 1) ∧
      ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) = 1 := by sorry

lemma lineFinFactor_mul_finPart {u : (𝔸f E)ˣ} (hu : u ∈ idelesUnitOff ∅) :
    lineFinFactor 𝔠 1 u * 𝔠.character.baseChange.finPart u = 1 := by sorry

lemma lineFinFactor_congr {a a' : 𝔸f E} (ha : a ∈ Ô E) (ha' : a' ∈ Ô E)
    (h_eq : ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), a' w = a w) :
    lineFinFactor 𝔠 1 a' = lineFinFactor 𝔠 1 a := by sorry

def finTateIntegrand (x : ℝ) (a : (𝔸f E)ˣ) : ℂ :=
  lineFinFactor 𝔠 1 a * 𝔠.character.baseChange.finPart a * (finIdeleAbs a ^ x : ℝ)

lemma measureReal_idelesUnitOff_empty_pos (ρ : Measure (𝔸f E)ˣ) [IsHaarMeasure ρ] :
    0 < ρ.real (idelesUnitOff (K := E) ∅) := by sorry

lemma integral_finTateIntegrand (ρ : Measure (𝔸f E)ˣ) [IsHaarMeasure ρ] {x : ℝ} (hx : 1 < x) :
    Integrable (finTateIntegrand 𝔠 x) ρ ∧
      ∫ a : (𝔸f E)ˣ, finTateIntegrand 𝔠 x a ∂ρ = 𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real
        (idelesUnitOff (K := E) ∅) := by sorry

lemma continuousOn_L : ContinuousOn (𝔠.character.L 𝔠.ramifiedPlaces) (Ici 1) := by sorry

variable (E) in

def poissonVariable (β : Bool) : (𝔸 E)ˣ ≃ₜ* (𝔸 E)ˣ :=
  cond β (.refl (𝔸 E)ˣ) ⟨.inv (𝔸 E)ˣ * starMulAut, continuous_star.inv, continuous_inv.star⟩

lemma poissonVariable_true (a : (𝔸 E)ˣ) : poissonVariable E true a = a := by sorry

lemma poissonVariable_false (a : (𝔸 E)ˣ) : poissonVariable E false a = (star a)⁻¹ := by sorry

lemma baseChange_poissonVariable (ν : AutChar E) (β : Bool) (a : (𝔸 E)ˣ) :
    ν.baseChange.val (poissonVariable E β a) = ν.baseChange.val a := by sorry

lemma ideleAbs_poissonVariable_false (a : (𝔸 E)ˣ) :
    ideleAbs (poissonVariable E false a) = (ideleAbs a)⁻¹ := by sorry

variable (E) in

def ideleParts : (𝔸 E)ˣ ≃ₜ* (InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ :=
  { MulEquiv.prodUnits, Homeomorph.prodUnits with }

lemma realIdele_mul_finIdeleIncl_ideleParts (a : (𝔸 E)ˣ) :
    realIdele (ideleParts E a).1 * finIdeleIncl (ideleParts E a).2 = a := by sorry

variable (E) in

lemma exists_haar_ideleParts (β : Bool) : ∃ ρ : Measure (𝔸f E)ˣ, IsHaarMeasure ρ ∧
    MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ) := by sorry

abbrev principalAdeleUnit (ξ : Eˣ) : (𝔸 E)ˣ := ξ.map (toAdele (E := E)).toMonoidHom

variable (E) in

lemma exists_equiv_principalAdeleUnits (β : Bool) : ∃ J : Eˣ ≃ principalAdeleUnits E,
    ∀ ξ : Eˣ, poissonVariable E β (J ξ) = principalAdeleUnit ξ := by sorry

lemma measurePreserving_prod_parameters {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Z₁]
    [MeasurableSpace Z₂] {ξ₁ : Measure X₁} {ξ₂ : Measure X₂} {ζ₁ : Measure Z₁} {ζ₂ : Measure Z₂}
    [SFinite ξ₁] [SFinite ξ₂] [SFinite ζ₁] [SFinite ζ₂] {φ : X₁ × X₂ → Z₁ × Z₂}
    (hφ : MeasurePreserving φ (ξ₁.prod ξ₂) (ζ₁.prod ζ₂)) (m₁ : Measure Y₁) (m₂ : Measure Y₂)
    [SFinite m₁] [SFinite m₂] :
    MeasurePreserving
      (fun ((((x₁, y₁), y₂), x₂) : ((X₁ × Y₁) × Y₂) × X₂) ↦
        ((y₁, y₂, (φ (x₁, x₂)).1), (φ (x₁, x₂)).2))
      (((ξ₁.prod m₁).prod m₂).prod ξ₂) ((m₁.prod (m₂.prod ζ₁)).prod ζ₂) := by sorry

lemma integral_ideleClass_tsum {β : Bool} {ρ : Measure (𝔸f E)ˣ} [SFinite ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁} {m₂ : Measure Y₂}
    [SFinite m₁] [SFinite m₂] {Z : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ → ℂ} {ζ : (𝔸f E)ˣ → ℂ}
    (hZ : Integrable Z (m₁.prod (m₂.prod haar))) (hζ : Integrable ζ ρ) (c : (𝔸 E)ˣ)
    {Θ : ((𝔸 E)ˣ × Y₁) × Y₂ → ℂ}
    (hΘ : ∀ (a : (𝔸 E)ˣ) (y₁ : Y₁) (y₂ : Y₂), Θ ((a, y₁), y₂) = ∑' ξ : Eˣ,
      Z (y₁, y₂, (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).1) *
        ζ (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).2) :
    Integrable Θ ((((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂) ∧
      ∫ p : ((𝔸 E)ˣ × Y₁) × Y₂, Θ p ∂(((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂ =
        (∫ p : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ, Z p ∂m₁.prod (m₂.prod haar)) *
          ∫ a : (𝔸f E)ˣ, ζ a ∂ρ := by sorry

end

end New.Exchange

end
