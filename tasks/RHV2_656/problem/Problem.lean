import Lib.SiegelWeil.Tower.LargeSideConstantTerm
import Lib.SiegelWeil.Tower.TestVector

noncomputable section

namespace New.Exchange

open MeasureTheory Measure Real Finset Fintype Fock Space Set

open NumberField (InfinitePlace)

lemma exists_exp_neg_sq_mul_rpow_mul_one_add_log_sq_le {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ y > (0 : ℝ), rexp (-y ^ 2) * (y ^ 2) ^ c * (1 + log y ^ 2) ≤ B := by sorry

lemma integrable_prod_exp_neg_sq_mul_rpow {ι : Type} [Fintype ι] {c : ι → ℝ}
    (hc : ∀ x : ι, 0 < c x) :
    Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x : ι, rexp (-‖a.val x‖ ^ 2) * (‖a.val x‖ ^ 2) ^ c x)
      haar := by sorry

section Archimedean

variable {E : Type} [Field E] [CMType E]

variable (E) in

def gammaWeight (m : InfinitePlace E → ℕ) (a : (InfinitePlace E → ℂ)ˣ) : ℝ :=
  rexp (-∑ w : InfinitePlace E, ‖a.val w‖ ^ 2) *
    ∏ w : InfinitePlace E, Complex.normSq (a.val w) ^ m w

variable (E) in

def gammaIntegral (m : InfinitePlace E → ℕ) (x : ℝ) : ℝ :=
  ∫ a : (InfinitePlace E → ℂ)ˣ, gammaWeight E m a * ideleAbs (realIdele a) ^ x ∂haar

variable {m : InfinitePlace E → ℕ} {k : ℕ}

lemma integrable_gammaWeight_mul_rpow (hk : ∀ w : InfinitePlace E, k ≤ m w) {x : ℝ}
    (hx : -(k : ℝ) < x) :
    Integrable (fun a : (InfinitePlace E → ℂ)ˣ ↦ gammaWeight E m a * ideleAbs (realIdele a) ^ x)
      haar := by sorry

lemma gammaWeight_pos (a : (InfinitePlace E → ℂ)ˣ) : 0 < gammaWeight E m a := by sorry

lemma gammaIntegral_pos (hk : ∀ w : InfinitePlace E, k ≤ m w) {x : ℝ} (hx : -(k : ℝ) < x) :
    0 < gammaIntegral E m x := by sorry

lemma analyticOnNhd_gammaIntegral (hk : ∀ w : InfinitePlace E, k ≤ m w) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (gammaIntegral E m x : ℂ)) (Ioi (-(k : ℝ))) := by sorry

end Archimedean

variable {E : Type} [Field E] [CMType E]

lemma stdColDatum_one_one {n : Type} [Fintype n] [DecidableEq n] {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) :
    stdColDatum 𝔠.semilocalChar 1 (1 : Matrix n n (LocProd 𝔠.ramifiedPlaces)) = 1 := by sorry

variable [WeilData E]

lemma schrodingerOp_vacElem_of_isEmpty {n : Type} [Fintype n] [DecidableEq n] [IsEmpty n]
    {s : n → ℤˣ} (W : Space E n s) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (Φ : (n → 𝔸f E) → ℂ) :
    W.schrodingerOp 𝔠.ramifiedPlaces Φ W.vacElem = Φ 0 • W.vacElem := by sorry

lemma thetaLarge_smul {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {s : n → ℤˣ} {t : r → ℤˣ} (W : Space E n s) (V : Space E r t) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (c : ℂ) (v : PairFock E s t)
    (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) :
    thetaLarge W V 𝔠 (c • v) Φ g = c * thetaLarge W V 𝔠 v Φ g := by sorry

lemma integral_coneIntegrand_tateVector {n n' : Type} [Fintype n] [DecidableEq n] [IsEmpty n]
    [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {W : Space E n s}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (hs : Function.Bijective s')
    (m : InfinitePlace E → ℕ) (β : Bool) (x : ℝ) :
    ∫ p : maxCompact E s' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A A (fun w : InfinitePlace E ↦ m w) β x (tateVector s' m) p ∂haar.prod haar =
      ((gammaIntegral E m x * (haar : Measure (maxCompact E s')).real univ : ℝ) : ℂ) •
        vacVector := by sorry

section RankZero

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

lemma theta_vacElem_of_isEmpty (W : Space E n s) [IsEmpty n] : W.θ W.vacElem = 1 := by sorry

lemma pairTheta_target_zero (W : Space E n s) (α β : AutChar E) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (x : PairFock E s (1 : Empty → ℤˣ))
    (Φ : Matrix Empty n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) (h : G E (1 : Empty → ℤˣ)) :
    pairTheta W (stdSpace E Empty) α β (localDatum W (stdSpace E Empty) x Φ 𝔠.readsAt) (g, h) =
      (β.val g.det : ℂ)⁻¹ * Φ 0 * (W.hom (stdSpace E Empty)).θ
        ((W.hom (stdSpace E Empty)).integrated x (W.hom (stdSpace E Empty)).vacElem) := by sorry

lemma pairTheta_source_zero (W : Space E n s) (α β : AutChar E) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (Ψ : Matrix n Empty (LocProd 𝔠.ramifiedPlaces) → ℂ)
    (h : G E (1 : Empty → ℤˣ)) (g : G E s) :
    pairTheta (stdSpace E Empty) W α β
        (localDatum (stdSpace E Empty) W vacVector Ψ 𝔠.readsAt) (h, g) =
      α.val g.det * Ψ 0 := by sorry

lemma thetaLarge_stdSpace_empty_vacVector_one (W : Space E n s) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (Φ : Matrix Empty n (LocProd 𝔠.ramifiedPlaces) → ℂ) :
    thetaLarge W (stdSpace E Empty) 𝔠 vacVector Φ 1 =
      (stdSpace E Empty).quotMeasure.real univ * Φ 0 := by sorry

end RankZero

lemma exists_analyticOnNhd_eq_L_mul_gammaIntegral (m : InfinitePlace E → ℕ) :
    ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧
      ∀ 𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ m w,
      ∃ (κ ε ε' : ℂ) (𝒵 : ℝ → ℂ), κ ≠ 0 ∧ ‖ε‖ = a ∧ ‖ε'‖ = a' ∧
        AnalyticOnNhd ℝ 𝒵 univ ∧
        ∀ x ≥ (1 : ℝ),
          𝒵 x = ε *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) ∧
          𝒵 (1 - x) = ε' *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) := by sorry

lemma analyticAt_ideleAbs_rpow_mul_prod_rpow {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ ((ideleAbs (WeilData.scaleIdele E) ^ y *
      ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (y - 1 / 2) : ℝ) : ℂ)) x := by sorry

theorem exists_analytic_extension_functional_equation {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ C : ℝ → ℝ, (∀ z ∈ Ico (1 : ℝ) (k + 1), 0 < C z) ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ Λ : ℝ → ℂ,
        AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
        (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
        ∀ z ∈ Ico (1 : ℝ) (k + 1),
          ‖Λ (1 - z)‖ * ∏ w : 𝔠.ramifiedPlaces,
            (w.val.q : ℝ) ^ (1 - z - 1 / 2) = C z * lSharp 𝔠 z := by sorry

theorem exists_analytic_extension_ne_zero {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ Λ : ℝ → ℂ, AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
      (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
      ∀ j : ℤ, -(k : ℤ) < j → Λ j ≠ 0 := by sorry

end New.Exchange

end
