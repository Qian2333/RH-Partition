import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
import Lib.General.NumberTheory.PadicLimitsValuation
import New.Congruences.Selmer.AuxiliaryPrimes

namespace New.Selmer

open PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

def evenClasses (O : CoeffRing ℓ) (S : Set (FinPlace E)) (ν : ℕ) (e : ℕ) :
    Set (Gal(Ω/E) → Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)) :=
  {c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ Set.conjClosure S) ∅
    (QuotSpan (ℓ ^ ν : ↑O)) |
    (∀ g : Gal(Ω/E), c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet ℓ E 1, c g = 0}

def IsTameGeneratorFamily (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) : Prop :=
  ∀ j : J,
    w j ∉ placesDividing E ℓ ∧
    cyclotomicCharMod Ω (ℓ ^ ν) (φ j) = 1 ∧
    ∃ A : ValuationSubring Ω, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

noncomputable abbrev withConjInv (τ : J → Gal(Ω/E)) (k : J × Bool) : Gal(Ω/E) :=
  idOrConjInv k.2 (τ k.1)

lemma withConjInv_true (τ : J → Gal(Ω/E)) (j : J) : withConjInv τ (j, true) = τ j := by sorry

lemma withConjInv_false (τ : J → Gal(Ω/E)) (j : J) :
    withConjInv τ (j, false) = (conjGal (τ j))⁻¹ := by sorry

structure IsPrimeTriangle (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E))
    [LinearOrder J] [Fintype J] (t : ℕ) (ty : J →o {e : Fin t // 0 < (e : ℕ)}) (h c : ℕ) :
    Prop where

  isTameGeneratorFamily : IsTameGeneratorFamily ν w τ φ

  exists_test_points : ∃ s : Finset Gal(Ω/E),
    (∀ g ∈ s, cyclotomicChar Ω ℓ g = 1) ∧
    (Fintype.card J + (s.card + 1)) * h ≤ c ∧
    (∀ (O : CoeffRing ℓ) (e : ℕ),
      ∀ z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)),
      z a = 0 → (∀ g ∈ s, z g = 0) → z = 0) ∧
    ∀ e : {e : Fin t // 0 < (e : ℕ)}, ∀ g ∈ s, ∃ j : J, ty j = e ∧
      ∀ O : CoeffRing ℓ, ∀ z ∈ evenClasses O ∅ ν e, z (φ j) = 2 • z g

  prod_dvd (e : Fin t) :
    ∏ k ∈ ({e}ᶜ : Finset (Fin t)),
      ((cyclotomicChar Ω ℓ a⁻¹ ^ (e : ℕ)).val - (cyclotomicChar Ω ℓ a⁻¹ ^ (k : ℕ)).val) ∣ ℓ ^ h

  pow_smul_eq_zero (O : CoeffRing ℓ) (j : J) : ∀ z ∈ evenClasses O (Set.range w) ν (ty j),
    (∀ i < j, z (τ i) = 0 ∧ (ty i = ty j → z (φ i) = 0)) → ℓ ^ h • z (τ j) = 0

  four_mul_sq_dvd (O : CoeffRing ℓ) (e : {e : Fin t // 0 < (e : ℕ)}) :
    4 * (cyclotomicInv ℓ E O a ^ (e : ℕ) - 1) ^ 2 ∣ (ℓ ^ h : ↑O)

def IsAuxTwist (S : Finset (FinPlace E)) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (c : ENNReal) :
    Prop :=
  IsAuxiliary S Q ∧
  IsFromU1 (placesDividing E ℓ) Q ψ ∧
  ∃ σ : Q → Gal(Ω/E), IsTameGeneratorFamily 0 ((↑) : Q → _) σ 1 ∧ ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ c

lemma four_dvd_cyclotomicChar_sub_one {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
    [CMFieldWithRoot5040 E] (a : Gal(Ω/E)) :
    (2 ^ 2 : ℤ_[ℓ]) ∣ (cyclotomicChar Ω ℓ a).val - 1 := by sorry

lemma tateTwist_eq_one_of_cyclotomicChar_eq_one {ℓ : ℕ} [ThePrime ℓ] {E Λ : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing Λ] {e : ℕ} [Algebra ℤ_[ℓ] Λ] {g : Gal(Ω/E)}
    (hg : cyclotomicChar Ω ℓ g = 1) : tateTwist ℓ E Λ e g = 1 := by sorry

lemma IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd {ℓ : ℕ} [ThePrime ℓ]
    {E J : Type} [Field E] [CMFieldWithRoot5040 E] {ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) (O : CoeffRing ℓ) (k : J × Bool) :
    cyclotomicInv ℓ E O (withConjInv τ k) = 1 ∧
    ∀ e : ℕ, (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ E O (withConjInv φ k) ^ e - 1 := by sorry

lemma IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero {ℓ : ℕ} [ThePrime ℓ] {E Λ J : Type}
    [Field E] [CMFieldWithRoot5040 E] [CommRing Λ] {e ν : ℕ} {w : J → FinPlace E}
    {τ φ : J → Gal(Ω/E)} (hw : IsTameGeneratorFamily ν w τ φ) {n : Type} [Fintype n]
    [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n Λ}
    {c : Gal(Ω/E) → n → QuotSpan ((ℓ : Λ) ^ e)} {S T : Set (FinPlace E)}
    {L : Set (Gal(Ω/E) →₀ Matrix n n Λ)} (hc : c ∈ selmerModule ρ T L (QuotSpan (ℓ ^ e : Λ)))
    (hτ_zero : ∀ i : J × Bool, c (withConjInv τ i) = 0)
    (hT : T ⊆ S ∪ Set.conjClosure (Set.range w))
    (hρ_inertia_cyc_ker : ∀ g ∈ inertiaAbove Sᶜ, cyclotomicChar Ω ℓ g = 1 → ρ g = 1) :
    c ∈ selmerModule ρ S L (QuotSpan (ℓ ^ e : Λ)) := by sorry

end New.Selmer

lemma New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses {ℓ : ℕ} [ThePrime ℓ] {E : Type}
    [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing ℓ} {S : Set (FinPlace E)} {ν e : ℕ}
    {b : Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)}
    {c : Gal(Ω/E) → Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)}
    (hc : c ∈ evenClasses (E := E) O S ν e)
    (h_hom_zero : ∀ u : (Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)) →+
        ZMod (ℓ ^ ν),
      (fun g : Gal(Ω/E) ↦ u (c g)) ∈
          Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹) →
        u b = 0) :
    b = 0 := by sorry

