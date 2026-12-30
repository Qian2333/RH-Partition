import Lib.GaloisRep.Main.AttachedRepresentations
import Lib.General.NumberTheory.GaussValuation
import New.Congruences.Selmer.AuxiliaryPrimes

noncomputable section

namespace New

open Finset

open scoped ENNReal

section Characters

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C C' : Type*}
  [CommMonoid C] [CommMonoid C'] {S I I' : Set (FinPlace E)} {χ χ' : Gal(Ω/E) →* C}

lemma IsFromU1.mono (hχ : IsFromU1 S I χ) (h_subset : I ⊆ I') : IsFromU1 S I' χ := by sorry

lemma IsFromU1.map (hχ : IsFromU1 S I χ) (f : C →* C') : IsFromU1 S I (f.comp χ) := by sorry

lemma IsFromU1.one : IsFromU1 S I (1 : Gal(Ω/E) →* C) := by sorry

lemma IsFromU1.mul (hχ : IsFromU1 S I χ) (hχ' : IsFromU1 S I χ') : IsFromU1 S I (χ * χ') := by sorry

end Characters

lemma IsAuxiliary.mono {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {S I I' : Finset (FinPlace E)} (h_aux : IsAuxiliary S I') (h_subset : I ⊆ I') :
    IsAuxiliary S I := by sorry

namespace Selmer

section ClassGroup

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  (Q : Finset (FinPlace E))

abbrev U1ClassGroup : Type :=
  unitary (𝔸f E) ⧸ Subgroup.closure {u : unitary (𝔸f E) |
    Unitary.toUnits u ∈ principalIdele.range ∨ Unitary.toUnits u ∈ idelesUnitOff ∅ ∧
      ∀ w ∈ Q, Valued.v ((ideleAt w (Unitary.toUnits u)).1 - 1) < 1}

def divStarClass : (𝔸f E)ˣ →* U1ClassGroup Q := (QuotientGroup.mk' _).comp divStar.toMonoidHom

lemma divStarClass_surjective (Q : Finset (FinPlace E)) :
    Function.Surjective (divStarClass Q : (𝔸f E)ˣ → U1ClassGroup Q) := by sorry

variable {Q}

def galoisLift (c : U1ClassGroup Q) : Gal(Ω/E) :=
  (artinMap Gal(Ω/E) (Function.surjInv (divStarClass_surjective Q) c)).out

lemma _root_.New.IsFromU1.apply_galoisLift {C : Type*} [CommMonoid C] {S : Set (FinPlace E)}
    {χ : Gal(Ω/E) →* C} (hχ : IsFromU1 S Q χ) {y : (𝔸f E)ˣ} {g : Gal(Ω/E)}
    (hy : artinMap Gal(Ω/E) y = g) : χ (galoisLift (divStarClass Q y)) = χ g := by sorry

variable {O R R' : Type*} [CommSemiring O] [AddCommMonoid R] [Module O R] [AddCommMonoid R']
  [Module O R']

def groupRingEval (f : Gal(Ω/E) → R) (a : MonoidAlgebra O (U1ClassGroup Q)) : R :=
  Finsupp.linearCombination O (fun c ↦ f (galoisLift c)) a.coeff

lemma map_groupRingEval (L : R →ₗ[O] R') (f : Gal(Ω/E) → R)
    (a : MonoidAlgebra O (U1ClassGroup Q)) :
    L (groupRingEval f a) = groupRingEval (fun g : Gal(Ω/E) ↦ L (f g)) a := by sorry

lemma groupRingEval_sum_single {α : Type*} (s : Finset α) (f : Gal(Ω/E) → R)
    (u : α → U1ClassGroup Q) (c : α → O) :
    groupRingEval f (∑ i ∈ s, MonoidAlgebra.single (u i) (c i)) =
      ∑ i ∈ s, c i • f (galoisLift (u i)) := by sorry

end ClassGroup

section EulerFactor

variable {K : Type*} [Field K] (exps : List ℤ) (a : K) (q : ℕ)

def eulerFactor : K :=
  (exps.map fun e ↦ ∏ ε : ℤˣ, (1 - a ^ (ε : ℤ) * (q : K) ^ (-e))).prod

lemma eulerFactor_nil : eulerFactor [] a q = 1 := by sorry

lemma eulerFactor_cons (e : ℤ) : eulerFactor (e :: exps) a q =
    (1 - a * (q : K) ^ (-e)) * (1 - a⁻¹ * (q : K) ^ (-e)) * eulerFactor exps a q := by sorry

lemma eulerFactor_zpow_units (δ : ℤˣ) :
    eulerFactor exps (a ^ (δ : ℤ)) q = eulerFactor exps a q := by sorry

end EulerFactor

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

open scoped Classical in

structure StickelbergerSystem (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) where

  twistChar : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ

  continuous_twistChar : Continuous twistChar

  unramified : ∀ g ∈ inertiaAbove (S₀ : Set (FinPlace E))ᶜ, twistChar g = 1

  twistChar_apply_ne_one : twistChar g₀ ≠ 1

  exponents : List ℤ

  element (Q : Finset (FinPlace E)) : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)

  one_element_empty_ne_zero : groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (element ∅) ≠ 0

  element_insert (Q : Finset (FinPlace E)) (P : FinPlace E) (hP : P ∉ Q)
    (hQ : IsAuxiliary S₀ (insert P Q)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (hψ : IsFromU1 (placesDividing E ℓ) Q ψ) (A : ClosurePlace) (hA : IsPlaceOver A P)
    (φ : Gal(Ω/E)) (hφ : IsFrob A P.q φ) :
    groupRingEval ψ (element (insert P Q)) =
      groupRingEval ψ (element Q) * eulerFactor exponents ((twistChar φ : PadicAlgCl ℓ) * ψ φ) P.q

namespace StickelbergerSystem

variable {ℓ} {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (Y : StickelbergerSystem ℓ S₀ g₀)

def β : ℝ≥0∞ :=
  ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element ∅)) +
    Y.exponents.length * (2 * ellVal (Y.twistChar g₀ - 1 : PadicAlgCl ℓ))

lemma norm_twistChar (g : Gal(Ω/E)) : ‖(Y.twistChar g : PadicAlgCl ℓ)‖ = 1 := by sorry

lemma norm_groupRingEval_one_element_le_one (Q : Finset (FinPlace E)) :
    ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element Q)‖ ≤ 1 := by sorry

lemma β_ne_top : Y.β ≠ ⊤ := by sorry

open scoped Classical in

lemma groupRingEval_element_union (Y : StickelbergerSystem ℓ S₀ g₀)
    {Q I : Finset (FinPlace E)} (h_disj : Disjoint Q I) (h_aux : IsAuxiliary S₀ (Q ∪ I))
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing E ℓ) Q ψ)
    {A : FinPlace E → ClosurePlace} (hA : ∀ v ∈ I, IsPlaceOver (A v) v)
    {φ : FinPlace E → Gal(Ω/E)} (hφ : ∀ v ∈ I, IsFrob (A v) v.q (φ v)) :
    groupRingEval ψ (Y.element (Q ∪ I)) = groupRingEval ψ (Y.element Q) *
      ∏ v ∈ I, eulerFactor Y.exponents ((Y.twistChar (φ v) : PadicAlgCl ℓ) * ψ (φ v)) v.q := by sorry

end StickelbergerSystem

end Selmer

end New

end
