import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Limit.CrystallineLimit

noncomputable section

namespace New

section AutCharLFunction

open WeilData Finset Complex Real Variety

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} (ν : AutChar E)

lemma WeilData.charUnramifiedAt_upsilon [SplittingChar E] (v : FinPlace E) :
    CharUnramifiedAt υ.finPart v := by sorry

def AutChar.L (S : Set (FinPlace E)) : ℝ → ℂ :=
  eulerProd (heckeCoeff ν.baseChange.finPart (Set.conjClosure S))

namespace AutChar.HasWeight

variable {ν} {S : Set (FinPlace E)}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

lemma baseChange_mul_upsilon_zpow_inv_apply [WeilData E] (k : ℤ) (y : (𝔸 E)ˣ)
    (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - k) := by sorry

theorem spaceChar_apply_of_snd_eq_one [WeilData E] (r : ℕ) (y : (𝔸 E)ˣ) (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.spaceChar r).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - r) := by sorry

lemma L_ne_zero (hS : S.Finite) (he : e ≠ 0) {s : ℝ} (hs : 1 ≤ s) : ν.L S s ≠ 0 := by sorry

lemma charUnramifiedAt (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    CharUnramifiedAt ν.baseChange.finPart w := by sorry

lemma atUniformizer_star (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    ν.baseChange.atUniformizer (star w) = (ν.baseChange.atUniformizer w)⁻¹ := by sorry

theorem L_inv (hS : ∀ v : FinPlace E, v ∉ S → ψ v = 1) : ν⁻¹.L S = ν.L S := by sorry

include hψ_w hψ_star

variable [WeilData E] (k j : ℤ)

open scoped Classical in

def toAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 2 * j - k)
    (m :=
      fun σ ↦
        j +
          if σ = Φ (NumberField.InfinitePlace.mk σ) then
            e (NumberField.InfinitePlace.mk σ) - k
          else
            -e (NumberField.InfinitePlace.mk σ))
    (by simp +arith)
    ((ν.baseChange * (υ ^ k)⁻¹).isHeckeOfType_finPart fun z ↦ by

      rw [h.baseChange_mul_upsilon_zpow_inv_apply k _ rfl]
      refine prod_congr rfl fun w _ ↦ ?_
      congr 1
      simp +arith)

lemma charUnramifiedAt_toAlgebraic : CharUnramifiedAt (h.toAlgebraic k j).val.fst w := by sorry

end AutChar.HasWeight

end AutCharLFunction

section HeckeTwist

variable {E K₀ : Type _}
  {ℓ : ℕ} [Field E] [EmbeddedNumberField E] [Field K₀] [NumberField K₀] [ThePrime ℓ]

open Polynomial GaloisRep Units Fintype Period

lemma prod_norm_zpow [Algebra K₀ E] (x : E) (n : (K₀ →+* ℂ) → ℤ) :
    ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x) ^ n s =
      ∏ σ : E →+* ℂ, σ x ^ n (σ.comp (algebraMap K₀ E)) := by sorry

noncomputable def AlgHeckeChar.baseChange [Algebra K₀ E] (ω : AlgHeckeChar K₀) :
    AlgHeckeChar E where
  val :=
    (ω.1.1.comp (Units.map (adeleNorm K₀ E)),
      Multiplicative.ofAdd fun σ ↦ ω.1.2.toAdd (σ.comp (algebraMap K₀ E)))
  property := by
    refine ⟨ω.2.1.preimage (by fun_prop), fun x ↦ ?_⟩

    calc
      (ω.1.1 (map (adeleNorm K₀ E) (principalIdele x)) : ℂ)
      _ = ω.1.1 (principalIdele (x.map (Algebra.norm K₀))) :=
        congrArg (fun y ↦ (ω.1.1 y : ℂ)) (map_adeleNorm_principalIdele x)
      _ = ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x.1) ^ (-ω.1.2.toAdd s) := ω.2.2 _
      _ = _ := prod_norm_zpow x.1 _

@[fun_prop]
lemma Selmer.continuous_cyclotomicCharIn :
  Continuous (cyclotomicCharIn (Γ := Gal(Ω/E)) (PadicAlgCl ℓ) Ω ℓ) := by sorry

def scalarRep (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) : Gal(Ω/E) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp μ

private lemma decompRep_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ] (g : decompGroup Gal(Ω/E) A)
    (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x =
      (cyclotomicGp (L.toGp g) ^ (d : ℤ)).val • decompRep (scalarRep μ) A g x := by sorry

private lemma decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ]
    (g : decompGroup Gal(Ω/E) A) (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep μ) A g x =
      (cyclotomicGp (L.toGp g) ^ (-d : ℤ)).val •
        decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x := by sorry

lemma isGoodAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (h : IsGoodAt (scalarRep μ) A) :
    IsGoodAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A := by sorry

lemma hasJumpsAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (n : (E →+* ℂ) → ℤ)
    (h : HasJumpsAt (scalarRep μ) A fun τ : E →+* ℂ ↦ {n τ + d}) :
    HasJumpsAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A fun τ : E →+* ℂ ↦
      {n τ} := by sorry

lemma polyKillsAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (A : ClosurePlace) (d : ℕ) (s : Gal(Ω/E)) (q : ℕ)
    (c : PadicAlgCl ℓ) (hq : q ≠ 0) (hs : IsFrob A q s⁻¹)
    (h : PolyKillsAt (scalarRep μ) A s (X - C (q ^ d * c))) :
    PolyKillsAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A s (X - C c) := by sorry

lemma map_heckePoly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q N : ℕ) (t : ℕ → R) :
    (heckePoly q N t).map f = heckePoly q N (f ∘ t) := by sorry

lemma Variety.exists_twist_algHeckeChar [PadicIso ℓ] [CMType E] (ω : AlgHeckeChar E) (d : ℕ)
    {ρ : PadicRep Gal(Ω/E) ℓ} (hρ : Continuous ρ.rep) :
    ∃ ρ' : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ'.rep ∧

      ∀ w : FinPlace E,
        (∀ σ : E →+* ℂ, inducedPrime σ = w → ω.val.2.toAdd σ = d) →
        CharUnramifiedAt ω.val.1 w →
        ∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {q a : ℕ} {t : ℕ → ℂ},
          IsSphericalAbove ρ.rep R J w
            (heckePoly q a
              (ιℓ ∘ fun j : ℕ ↦ t j * (ω.val.1 (locIdele w (uniformizer w)) : ℂ)⁻¹ ^ j)) →
          IsSphericalAbove ρ'.rep R (fun τ : E →+* ℂ ↦ (J τ).map fun u : ℤ ↦ u - ω.val.2.toAdd τ) w
            (heckePoly q a (ιℓ ∘ t)) := by sorry

end HeckeTwist

end New

end
