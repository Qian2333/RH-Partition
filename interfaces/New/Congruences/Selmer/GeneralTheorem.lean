import New.Congruences.Selmer.Line
import New.Congruences.Selmer.RootsOfUnity

noncomputable section

namespace New.Selmer

open Finset Filter Module MvPolynomial IsDiscreteValuationRing IsLocalRing

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)}
  {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ} (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.1 (n i))
  (Y : κ → StickelbergerSystem ℓ S₀ g₀)

open scoped Classical in

structure IsSmallTwist (ε : ℝ≥0) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ) :
    Prop where

  isFromU1 : IsFromU1 (placesDividing E ℓ) Q ψ

  exists_pow_eq_one : ∃ h : ℕ, ψ ^ ℓ ^ h = 1

  ramified : ∀ v ∈ Q, ∃ g ∈ inertiaAbove {v}, ψ g ≠ 1

  length_le (i : ι) : (T i).TwistedLengthLe Q ψ (O.normLength (T i).β + ε)

  ellVal_value_le (k : κ) : ellVal (groupRingEval ψ ((Y k).element Q)) ≤ (Y k).β + ε

  sum_le_of_isTameGenerator (A : FinPlace E → ClosurePlace)
    (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    (γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w))
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) ≤ ε

lemma IsSmallTwist.mono {ε ε' : ℝ≥0} {Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl ℓ}
    (hψ : IsSmallTwist T Y ε Q ψ) (hε : ε ≤ ε') : IsSmallTwist T Y ε' Q ψ := by sorry

variable {T Y} in
open scoped Classical in

lemma IsSmallTwist.sum_ellVal_tameGenerator_sub_one_le {ε : ℝ≥0} {Q : Finset (FinPlace E)}
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsSmallTwist T Y ε Q ψ) (A : FinPlace E → ClosurePlace)
    (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w) :
    ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (hA w).tameGenerator - 1) ≤ ε := by sorry

open Pointwise in
omit [NumberField.IsCMField E] in

lemma exists_map_eq_map_pow_of_isTameGenerator {C : Type} [CommMonoid C] {ψ : Gal(Ω/E) →* C}
    (hψ : IsLocallyConstant ψ) {q : ℕ} (hq : ψ ^ q = 1) {w : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A w) (hqA : A.valuation q = 1) {γ : inertiaGroup Gal(Ω/E) A}
    (hγ : IsTameGenerator γ) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove {w}) :
    ∃ a : ℕ, ψ g = ψ γ ^ a := by sorry

lemma eval_aeval {σ R : Type*} [CommSemiring R] (x : σ → R) (f : σ → MvPolynomial σ R)
    (P : MvPolynomial σ R) :
    eval x (aeval f P) = eval (fun j : σ ↦ eval x (f j)) P := by sorry

lemma normLength_ne_top {b : ℕ∞} (hb : b ≠ ⊤) : O.normLength b ≠ ⊤ := by sorry

lemma exists_nnrat_mul_le (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r : ℚ≥0, 0 < r ∧ s * (r : ℝ≥0) ≤ ε := by sorry

namespace TwistPolynomials

variable {T Y} {s₀ N : ℕ} {r : ℚ≥0} (X : TwistPolynomials T Y s₀ r N) {ζ : X.auxPrimes → intQpBar ℓ}

abbrev twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    Gal(Ω/E) →* PadicAlgCl ℓ :=
  pointChar X.primeChar (fun v ↦ (ζ v : PadicAlgCl ℓ)) hζ

lemma twist_apply (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (g : Gal(Ω/E)) :
    X.twist hζ g = ∏ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ (X.primeChar v g).toAdd.val := by sorry

lemma coe_pow_apply_pow_eq_one (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (j : ℕ)
    (v : X.auxPrimes) : ((ζ ^ j) v : PadicAlgCl ℓ) ^ ℓ ^ N = 1 := by sorry

lemma twist_pow (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (j : ℕ) :
    X.twist hζ ^ j = X.twist (ζ := ζ ^ j) (X.coe_pow_apply_pow_eq_one hζ j) := by sorry

lemma twist_pow_eq_one (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    X.twist hζ ^ ℓ ^ N = 1 := by sorry

lemma isFromU1_twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    IsFromU1 (placesDividing E ℓ) X.auxPrimes (X.twist hζ) := by sorry

lemma exists_mem_inertiaAbove_twist_eq (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (v : X.auxPrimes) {w : FinPlace E} (hw : w = v ∨ w = star (v : FinPlace E)) :
    ∃ g ∈ inertiaAbove {w}, X.twist hζ g = ζ v := by sorry

lemma ellVal_twist_tameGenerator_sub_one_le
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (v : X.auxPrimes) {w : FinPlace E}
    (hw : w = v ∨ w = star (v : FinPlace E)) {A : ClosurePlace} (hA : IsPlaceOver A w)
    {γ : inertiaGroup Gal(Ω/E) A} (hγ : IsTameGenerator γ) :
    ellVal (X.twist hζ γ - 1) ≤ ellVal (ζ v - 1).val := by sorry

open scoped Classical in

lemma sum_ellVal_twist_tameGenerator_sub_one_le
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (h_far : ∀ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ (r : ℝ≥0))
    {A : FinPlace E → ClosurePlace} (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)}
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, ellVal (X.twist hζ (γ w) - 1) ≤ s₀ * (r : ℝ≥0) := by sorry

open scoped Classical in

lemma isSmallTwist_twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) {ε : ℝ≥0} (hε : ε < 1) (hr : s₀ * (r : ℝ≥0) ≤ ε)
    (h_far : ∀ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ (r : ℝ≥0))
    (h_datum : ∀ i : ι,
      ellVal (eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.datumPoly i)).val ≤ O.normLength (T i).β + ε)
    (h_system : ∀ k : κ,
      ellVal (eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.systemPoly k)).val ≤ (Y k).β + ε) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist hζ) := by sorry

end TwistPolynomials

lemma exists_rootsOfUnity_ellVal_eval_le (s₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) {r : ℚ≥0} (hr : 0 < r)
    [Finite ι] {β : ι → ℝ≥0∞} (hβ : ∀ i : ι, β i ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ (σ : Type) [Fintype σ] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ), Fintype.card σ ≤ s₀ →
      (∀ (i : ι) (u : σ), (r : ℝ≥0) ≤ ellVal (x i u).val) →
      (∀ i : ι, ellVal (eval (x i) (P i)).val ≤ β i) →
      ∃ ζ : σ → intQpBar ℓ,
        (∀ u : σ, ζ u ^ ℓ ^ h₀ = 1) ∧
        (∀ u : σ, ellVal (ζ u - 1).val ≤ (↑(r / m) : ℝ≥0)) ∧
        ∀ i : ι, ∀ j ∈ Set.Icc 1 m,
          ellVal (eval (fun u : σ ↦ ζ u ^ j - 1) (P i)).val ≤
            ellVal (eval (x i) (P i)).val + ε := by sorry

theorem exists_anticyclotomic_twist [Finite ι] [Finite κ] (hS₀ : placesDividing E ℓ ⊆ S₀)
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) {M : ℕ} (hM : IsTorsionLevel T M)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ),
      IsAuxiliary S₀ Q ∧ ∀ j ∈ Set.Icc 1 m, IsSmallTwist T Y ε Q (ψ ^ j) := by sorry

end New.Selmer

end
