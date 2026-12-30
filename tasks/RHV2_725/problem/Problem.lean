import New.Derivatives.Divisibility.Count
import New.Derivatives.Sharpness.NearPairs

noncomputable section

namespace New.Data

section DivisibilityBound

open Finset Real Nat

variable {P : Parameters} {D : Data P}

def lowColumns (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  if h = 1 then 0 else D.columnCount τ h

def lowBoxes (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  h * if h = 1 then 0 else D.columnCount τ h

noncomputable def divisibilityBound (p j : ℕ) (ev : Finset D.Φ) : ℝ :=
  predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount ev)
    (D.n (j + 1)) +
    gammaPrime P.d p * (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount ev)
      (D.n (j + 1))) -
    D.f * D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ))

noncomputable def longRow (ev : Finset D.Φ) (τ : D.Φ) : ℝ := if τ ∈ D.aPlaces \ ev then D.a else 0

noncomputable def partnerTerm (p j : ℕ) (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    (longRow ev τ / p ^ e - longRow ev (P.partner D.towerExp p e τ) -
        D.lowColumns j (P.partner D.towerExp p e τ))⁺ +
      (D.lowBoxes j τ / p ^ e - D.lowBoxes j (P.partner D.towerExp p e τ) : ℝ)⁺ - D.lowColumns j τ /
        p ^ e
  else 0

variable {p : ℕ} [q : Fact p.Prime]

lemma summable_partnerTerm (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    Summable (partnerTerm p j S τ) := by sorry

lemma heightOneColumns_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ) = longRow S τ := by sorry

lemma lowColumnCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowColumnCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowColumns j τ := by sorry

lemma lowBoxCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowBoxCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowBoxes j τ := by sorry

variable (D) in

lemma le_loss (p : ℕ) : D.f * D.logB ^ 2 * (D.a / p) ≤ D.loss p := by sorry

variable (D) in

lemma placeOfInt_mul_mem_aPlaces_iff {p e : ℕ} (he : Odd e) (τ : D.Φ) (hτ : τ ∈ D.aPlaces) :
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces ↔ D.o₀ p ∣ e := by sorry

lemma IsCollision.ne_and_odd_and_dvd {p : ℕ} {S : Finset D.Φ} {τ : D.Φ} {e : ℕ}
    (h : D.IsCollision p S τ e) : p ≠ P.d ∧ Odd e ∧ D.o₀ p ∣ e := by sorry

lemma collisionSum_le {S : Finset D.Φ} {o : ℕ}
    (h_le : ∀ {τ : D.Φ} {e : ℕ}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by sorry

lemma mul_collisionSum_le_loss (hp : D.IsSmallNonsplit p)
    (h_not_exceptional : ¬D.IsExceptional p) :
    D.m * D.collisionSum p ∅ ≤ D.loss p := by sorry

lemma k_mem_range_n_succ (j : ℕ) : D.k ∈ range (D.n (j + 1)) := by sorry

variable {j : ℕ}

lemma mul_weight_le_lowBoxes (j : ℕ) (σ : D.Φ) : D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ := by sorry

lemma lowColumns_le (hj : j < D.m) (σ : D.Φ) :
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 := by sorry

lemma lowBoxes_le (hj : j < D.m) (σ : D.Φ) :
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := by sorry

lemma lowColumns_lowBoxes_bounds (hj : j < D.m) (σ : D.Φ) :
    D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ ∧
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 ∧
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := by sorry

lemma boxes_eq_aPlaces_add_low (_hj : j < D.m) :
    (boxes D.columnCount (D.n (j + 1)) : ℝ) = #D.aPlaces * D.a + ∑ σ : D.Φ,
      (D.lowBoxes j σ : ℝ) := by sorry

lemma boxes_sub_boxes_eraseHeightOne (hj : j < D.m) (S : Finset D.Φ) :
    (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount S) (D.n (j + 1)) : ℝ)
      =
      #(D.aPlaces ∩ S) * D.a := by sorry

lemma one_add_logb_boxes_le (hj : j < D.m) :
    1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) ≤ D.logB ^ 2 := by sorry

lemma posPart_sub_weight_le_posPart_longRow (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) {e : ℕ} (he : e ∈ positivePartnerExponents P.d p)
    [Decidable (D.IsCollision p S τ e)] :
    (if τ ∈ D.aPlaces then (D.a / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ) : ℝ)⁺ else 0) +
        (if e = 1 ∧ τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      (longRow S τ / p ^ e - longRow S (D.placeOfInt (-p ^ e) * τ) -
          D.lowColumns j (D.placeOfInt (-p ^ e) * τ))⁺ +
        (if τ ∈ D.aPlaces ∩ S then (D.a / p ^ e : ℝ) else 0) +
        (if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + D.x ^ 60 := by sorry

lemma mul_posPart_weight_le (hj : j < D.m) (τ τ' : D.Φ) {z : ℝ} (hz : 0 < z) :
    D.k * (D.weight τ / z - D.weight τ')⁺ ≤ (D.lowBoxes j τ / z - D.lowBoxes j τ')⁺ + D.x ^ 60 := by sorry

lemma min_longRow_add_lowColumns_add_min_lowBoxes_le (hj : j < D.m) (S : Finset D.Φ) (τ : D.Φ) :
    min (longRow S τ) (longRow S (P.partner D.towerExp P.d 0 τ) +
          D.lowColumns j (P.partner D.towerExp P.d 0 τ)) + D.lowColumns j τ +
        min (D.lowBoxes j τ : ℝ) (D.lowBoxes j (P.partner D.towerExp P.d 0 τ)) ≤
      3 * (D.a / P.d / D.m) := by sorry

lemma sub_le_predictedDivisibility (hj : j < D.m) (S : Finset D.Φ) :
    piPrimeValuation P.d p * ∑ τ : D.Φ, ∑' e : ℕ, partnerTerm p j S τ e -
        D.f * (2 * (D.a / p / D.m)) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) := by sorry

lemma gammaPrime_mul_lowColumns_le (hj : j < D.m) (τ : D.Φ) :
    gammaPrime P.d p * D.lowColumns j τ ≤ D.a / p / D.m := by sorry

open scoped Classical in

lemma localPrimeSum_add_le_mul_tsum_partnerTerm_add (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) :
    (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
        D.k * D.localPrimeSum p (D.weight τ) τ +
        piPrimeValuation P.d p * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      piPrimeValuation P.d p * ((∑' e : ℕ, partnerTerm p j S τ e) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) +
          clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) +
        gammaPrime P.d p * (D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) := by sorry

lemma le_divisibilityBound (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
      D.divisibilityBound p j S := by sorry

end DivisibilityBound

end New.Data

end
