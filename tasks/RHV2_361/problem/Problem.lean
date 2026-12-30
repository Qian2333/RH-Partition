import Lib.ClassField.Global.CMSplittingCharacters

namespace New.Selmer

section SelmerMembership

open Matrix.Module

variable {E : Type}
  {Λ n B : Type*} [Field E] [EmbeddedNumberField E] [CommRing Λ] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module Λ B]
  {ρ : Gal(Ω/E) → Matrix n n Λ} {S T : Set (FinPlace E)} {L K : Set (Gal(Ω/E) →₀ Matrix n n Λ)}
  {c : Gal(Ω/E) → n → B}

lemma mem_selmerModule_iff :
    c ∈ selmerModule ρ S L B ↔
      (∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) ∧
      (∀ g ∈ inertiaAbove Sᶜ, c g = 0) ∧
      c ∈ obeying L B ∧
      IsLocallyConstant c := by sorry

lemma mem_selmerModule_of_eq_zero_on_inertiaAbove (hc : c ∈ selmerModule ρ S L B) (hKL : K ⊆ L)
    (h_unr : ∀ v : FinPlace E, v ∈ S \ T → ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → c g = 0) :
    c ∈ selmerModule ρ T K B := by sorry

lemma mem_selmerModule_of_subset (hc : c ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hST : S ⊆ T) :
    c ∈ selmerModule ρ T K B := by sorry

end SelmerMembership

section TameCocycles

open Equiv.Perm Matrix Module MulAction LinearMap

variable {ℓ : ℕ} {E : Type} {O n : Type*} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n O} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
  {A : ClosurePlace} {B : Type*} [AddCommGroup B] [Module O B] {M : ℕ} {P : FinPlace E}
  {c : Gal(Ω/E) → n → B} {m : ℕ}

variable (ρ L A B) in

noncomputable def localCocycles : Submodule O (decompGroup Gal(Ω/E) A → n → B) :=
  (selmerModule ρ .univ L B).map (funLeft O (n → B) (decompGroup Gal(Ω/E) A).subtype)

noncomputable def affineAction (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) :
    Gal(Ω/E) →* Equiv.Perm (n → B) :=
  MonoidHom.mk' (fun g ↦ Equiv.addLeft (c g) * toPerm (ρ.toHomUnits g))
    (by simp [Equiv.ext_iff, Units.smul_def, hc, mul_smul, add_assoc])

private lemma affineAction_apply_eq (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (g : Gal(Ω/E)) (u : n → B) : affineAction hc g u = c g + ρ g • u := by sorry

lemma cocycle_apply_inv (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (g : Gal(Ω/E)) :
    c g⁻¹ = -(ρ g⁻¹ • c g) := by sorry

lemma cocycle_eq_zero_on_inertia_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_exp : ∀ i ∈ inertiaGroup Gal(Ω/E) A, ρ (i ^ m) = 1)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1)
    (γ : inertiaGroup Gal(Ω/E) A) (h_prime : A.valuation (m * ℓ ^ M : ℕ) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) : c γ = 0 := by sorry

lemma eq_zero_on_decompGroup {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (hc_lc : IsLocallyConstant c)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) {φ : Gal(Ω/E)} (hφ : IsFrob A' v.q φ)
    (hφ_zero : c φ = 0) (g : decompGroup Gal(Ω/E) A') : c g = 0 := by sorry

lemma length_localCocycles_le (hB : ∀ b : B, ℓ ^ M • b = 0) (hA : IsPlaceOver A P)
    (h_exp : ∀ i ∈ inertiaGroup Gal(Ω/E) A, ρ (i ^ m) = 1)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1)
    (γ : inertiaGroup Gal(Ω/E) A) (h_prime : A.valuation (m * ℓ ^ M : ℕ) = 1) :
    length O (localCocycles ρ L A B) ≤
      length O (n → B) + length O (ker ((ρ γ - 1) • 1 : End O (n → B))) := by sorry

lemma eq_zero_on_inertiaAbove {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) :
    ∀ g ∈ inertiaAbove {v}, c g = 0 := by sorry

lemma eq_zero_on_inertiaGroup_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0) (hA : IsPlaceOver A P)
    (hP : P ∉ placesDividing E ℓ) (θ : Gal(Ω/E) →* Gal(Ω/E))
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ (θ g) • c h)
    (hθ : ∀ g ∈ inertiaGroup Gal(Ω/E) A, ρ (θ g) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) :
    ∀ g ∈ inertiaGroup Gal(Ω/E) A, c g = 0 := by sorry

lemma exists_conj_side_detects [NumberField.IsCMField E] (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hP : P ∉ placesDividing E ℓ) {v : FinPlace E}
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1) (hv : v = P ∨ v = star P) :
    ∃ (b : Bool) (A' : ClosurePlace), IsPlaceOver A' v ∧
      ∀ {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)},
      ∀ c : Gal(Ω/E) → n → B, c ∈ selmerModule ρ S L B →
        c (idOrConjInv b hA.tameGenerator) = 0 →
        (∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → c g = 0) ∧
        ∀ φ : Gal(Ω/E), IsFrob A P.q φ → c (idOrConjInv b φ) = 0 →
          ∀ g : decompGroup Gal(Ω/E) A', c g = 0 := by sorry

end TameCocycles

end New.Selmer
