import New.OneLift.HeckeValues.AlgebraicPartIntegrality
import New.OneLift.HeckeValues.TwistedRatio

noncomputable section

section AlgebraicPartSize

open New Fintype Real LValueData Ideal LevelPlaces «GL» DescentPair

lemma New.Data.CriticalPair.sqrt_weylNormSq_pointKernel_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) (u : Gf D.E Unit)
    (g : Gf D.E n) :
    √(weylNormSq (σ ∘ pointKernel hp.2 TameChar.one u g)) ≤
      (D.M ^ D.f : ℝ) ^ card n *
        exp (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4) := by sorry

lemma New.Data.CriticalPair.normSqAt_trivialLift_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (h_rank : p.HasLiftRank n) (σ : ℂ ≃+* ℂ) {C : ℝ}
    (h_ker : ∀ (u : Gf D.E Unit) (g : Gf D.E n),
      √(weylNormSq (σ ∘ pointKernel h_rank TameChar.one u g)) ≤ C) :
    (trivialLift h_rank TameChar.one).normSqAt σ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 := by sorry

lemma New.Data.CriticalPair.chosenGroupOrder_mul_denomBound_sq_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type} [Fintype n] (hp : p.HasEmptyRow n) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℝ) ≤ exp (D.x ^ 33) := by sorry

lemma New.Data.CriticalPair.norm_map_integralAlgebraicPart_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) :
    ‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34) := by sorry

end AlgebraicPartSize

section AlgebraicPartConjugates

open Real Fintype New Parameters LValueData

lemma New.Parameters.exists_eq_star_map_star_and_placePerm_eq {P : Parameters} (s : ℕ)
    (σ : Gal(ℂ/K P)) :
    ∃ σ' : Gal(ℂ/K P), (∀ x : ℂ, σ' x = star (σ (star x))) ∧ placePerm s σ' = placePerm s σ := by sorry

lemma New.Data.CriticalPair.norm_trivialLift_sq_eq_mul_inner {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    let A : (lValueData H ϑ).descentPair.FormV :=
      P.jetScale D.towerExp ^ p.rowLengthSum • (lValueData H ϑ).trivialLift
    (‖trivialLift H ϑ‖ ^ 2 : ℂ) =
      (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) * D.M ^ p.rowLengthSum * inner ℂ A A := by sorry

lemma New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul {P : Parameters} (D : Data P)
    (n : Type) [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (p : D.CriticalPair) (H : p.HasLiftRank n),
      let A : (lValueData H TameChar.one).descentPair.FormV :=
        P.jetScale D.towerExp ^ p.rowLengthSum • (lValueData H TameChar.one).trivialLift
      ∃ Y : LValueData D.E n,
        Y.toLevelPlaces = D.levelPlaces TameChar.one ∧
        (∀ τ : D.Φ, Y.rowLength (placePerm D.towerExp σ τ) = p.negWeight τ - p.z) ∧
        ‖σ (inner ℂ A A)‖ = (√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a *
          ‖inner ℂ Y.trivialLift Y.trivialLift‖ := by sorry

lemma New.Data.exists_log_norm_inner_trivialLift_eq {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (S : LevelPlaces D.E) (hS : IsEmpty S.TwistIndex) :
    ∃ c : ℝ, ∀ (Y : LValueData D.E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      inner ℂ Y.trivialLift Y.trivialLift ≠ 0 ∧
      ∃ r : ℝ,
        -(4 * D.f) ≤ r ∧
        ((∀ τ : D.Φ, Y.rowLength τ = 0) → r ≤ 4 * D.f) ∧
        log ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
          c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial := by sorry

lemma New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize
    {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ c : ℝ, ∀ (p : D.CriticalPair) (H : p.HasLiftRank n), ∃ r : ℝ,
      -(4 * D.f) ≤ r ∧
      (p.HasEmptyRow n → r ≤ 4 * D.f) ∧
      log ‖σ (‖trivialLift H TameChar.one‖ ^ 2)‖ = c + r + ∑ τ : D.Φ,
        D.jetSize (p.negWeight τ - p.z) := by sorry

end AlgebraicPartConjugates

namespace New.Data

variable {P : Parameters} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

lemma exists_hasEmptyRow (n : Type) [Fintype n] (h_four_le : 4 ≤ card n) (h_le_t : card n ≤ D.t)
    (h_even : 2 ∣ card n) (χ : tameChars D.finite_isChosen.toFinset) :
    ∃ p : D.CriticalPair, (rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow
      n := by sorry

lemma CriticalPair.HasEmptyRow.hasLiftRank {p : D.CriticalPair} {n : Type} [Fintype n]
    (h_flat : p.HasEmptyRow n) :
    p.HasLiftRank n := by sorry

lemma CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) (τ : D.Φ) :
    ((p.negWeight τ - p.z : ℕ) : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by sorry

lemma heightLe_norm_trivialLift_sq {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (D.denominatorBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) fun _ : PrimePadicIso ↦
      ‖trivialLift hp.hasLiftRank TameChar.one‖ ^ 2 := by sorry

end New.Data

end
