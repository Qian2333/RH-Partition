import New.Derivatives.FormalGroup.ThetaProducts
import New.UpperBound.Size.ShortColumns

open Finset Real Nat New.Parameters

namespace New.Data

variable {P : Parameters}

lemma ne_d_of_placeClass_eq (D : Data P) {p e : ℕ} {σ : D.Φ}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (D.placeOfInt (-p ^ e) * σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ) :
    p ≠ P.d := by sorry

lemma summable_posPart_sub_weight (D : Data P) (p : ℕ) [Fact p.Prime] (y : ℝ) (σ : D.Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
      (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0 := by sorry

lemma notMem_bPlaces_of_two_partners (D : Data P) {p : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1)
    (hk : p ≤ D.k) (σ : D.Φ) (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j < l₀ D.towerExp)
    (hσ : σ ∈ D.bPlaces) (hσi : D.placeOfInt (-p) ^ i * σ ∈ D.bPlaces)
    (hσj : D.placeOfInt (-p) ^ j * σ ∈ D.bPlaces) : False := by sorry

structure IsNearPair (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) : Prop where

  exponent_mem : e ∈ positivePartnerExponents P.d p

  two_mul_lt : 2 * e < l₀ D.towerExp

  start_mem : τ ∈ D.bPlaces

  end_mem : P.partner D.towerExp p e τ ∈ D.bPlaces

lemma IsNearPair.ne_d {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : p ≠ P.d := by sorry

lemma IsNearPair.inert_and_odd {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    chiK P.d p = -1 ∧ Odd e := by sorry

lemma IsNearPair.inert {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    chiK P.d p = -1 := by sorry

lemma IsNearPair.odd {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : Odd e := by sorry

lemma IsNearPair.pos {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : 0 < e := by sorry

lemma IsNearPair.partner_eq {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    P.partner D.towerExp p e τ = D.placeOfInt (-p) ^ e * τ := by sorry

lemma IsNearPair.pow_mul_mem {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    D.placeOfInt (-p) ^ e * τ ∈ D.bPlaces := by sorry

lemma IsNearPair.exponent_unique {D : Data P} {p : ℕ} {τ : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ e') : e = e' := by sorry

lemma IsNearPair.eq_and_eq_of_partner_eq {D : Data P} {p : ℕ} {τ τ' : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ' e')
    (h_end : P.partner D.towerExp p e τ = P.partner D.towerExp p e' τ') : τ = τ' ∧ e = e' := by sorry

lemma IsNearPair.end_ne_start {D : Data P} {p : ℕ} {τ τ' : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ' e') : P.partner D.towerExp p e τ ≠ τ' := by sorry

end New.Data

namespace New

lemma padicValNat_mono_of_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by sorry

lemma padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n ! = n / p + padicValNat p (n / p)! := by sorry

lemma div_sub_one_le_padicValNat_factorial {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n / p - 1 : ℝ) ≤ padicValNat p n ! := by sorry

namespace Data

variable {P : Parameters}

noncomputable def lossFactorCount (D : Data P) : ℕ := ⌈6 * D.b / D.k⌉₊

noncomputable def lossProduct (D : Data P) (l : ℕ) : ℕ :=
  (l - D.lossFactorCount + 1).ascFactorial D.lossFactorCount

lemma lossProduct_ne_zero (D : Data P) (l : ℕ) : D.lossProduct l ≠ 0 := by sorry

lemma padicValNat_factorial_lossFactorCount_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p D.lossFactorCount ! ≤ padicValNat p (D.lossProduct l) := by sorry

lemma padicValNat_factorial_le_add_lossProduct (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p l ! ≤
      padicValNat p (l - D.lossFactorCount)! + padicValNat p (D.lossProduct l) := by sorry

lemma x_pow_le_lossFactorCount (D : Data P) : D.x ^ 42 ≤ D.lossFactorCount := by sorry

lemma padicValNat_factorial_mem_Icc_of_le (D : Data P) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {n : ℕ}
    (hn : n ≤ 2 * D.b) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc (n / (p - 1) - (D.logB + 2)) (n / (p - 1) : ℝ) := by sorry

lemma padicValNat_factorial_add_add_le (D : Data P) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {n₁ n₂ n₃ : ℕ} (hn : (n₁ + n₂ + n₃ : ℕ) ≤ 2 * D.b) :
    (padicValNat p (n₁ + n₂ + n₃)! : ℝ) ≤
      padicValNat p n₁ ! + padicValNat p n₂ ! + padicValNat p n₃ ! + 3 * (D.logB + 2) := by sorry

lemma lossFactorCount_div_sub_one_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    (D.lossFactorCount / p - 1 : ℝ) ≤ padicValNat p (D.lossProduct l) := by sorry

noncomputable def partnerMinTerm (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    min (D.weight τ / p ^ e : ℝ) (D.weight (P.partner D.towerExp p e τ)) else 0

noncomputable def partnerMinSum (D : Data P) (p : ℕ) (τ : D.Φ) : ℝ :=
  ∑' e : ℕ, D.partnerMinTerm p τ e

lemma partnerMinTerm_nonneg (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) :
    0 ≤ D.partnerMinTerm p τ e := by sorry

lemma partnerMinTerm_le_div (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) :
    D.partnerMinTerm p τ e ≤ D.weight τ / p ^ e := by sorry

lemma partnerMinSum_nonneg (D : Data P) {p : ℕ} (τ : D.Φ) : 0 ≤ D.partnerMinSum p τ := by sorry

lemma mul_sum_weight_sub_localPrimeSumTotal (D : Data P) (p : ℕ) [Fact p.Prime] :
    gammaPrime P.d p * ∑ τ : D.Φ, (D.weight τ : ℝ) - D.localPrimeSumTotal p =
      piPrimeValuation P.d p * ∑ τ : D.Φ, D.partnerMinSum p τ := by sorry

lemma weight_of_notMem (D : Data P) {τ : D.Φ} (hτ : τ ∉ D.bPlaces) :
    (D.weight τ : ℝ) = D.a / D.x₁ := by sorry

lemma weight_of_mem (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : (D.weight τ : ℝ) = D.b := by sorry

lemma b_le_weight (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : D.b ≤ D.weight τ := by sorry

lemma partnerMinTerm_add_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] (τ : D.Φ) (n e : ℕ) :
    D.partnerMinTerm p τ (e + n) ≤ 2 * D.b / p ^ n / 2 / 2 ^ e := by sorry

lemma summable_partnerMinTerm (D : Data P) {p : ℕ} [Fact p.Prime] (τ : D.Φ) :
    Summable (D.partnerMinTerm p τ) := by sorry

lemma tsum_partnerMinTerm_add_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] (τ : D.Φ) {n : ℕ}
    (hn : l₀ D.towerExp ≤ 2 * n) :
    ∑' e : ℕ, D.partnerMinTerm p τ (e + n) ≤ 2 * D.b / (D.k * p) := by sorry

lemma partnerMinTerm_le_of_not_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime] {τ : D.Φ} {e : ℕ}
    (he : 2 * e < l₀ D.towerExp) (h_not_near : ¬D.IsNearPair p τ e) :
    D.partnerMinTerm p τ e ≤ D.a / D.x₁ := by sorry

lemma partnerMinSum_le (D : Data P) {p : ℕ} [Fact p.Prime] {τ : D.Φ} {e₀ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h_near : ∀ e : ℕ, D.IsNearPair p τ e → e = e₀ ∧ (D.weight τ : ℝ) / p ^ e ≤ c + 1) :
    D.partnerMinSum p τ ≤ c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) := by sorry

lemma error_le_padicValNat_lossProduct (D : Data P) {p : ℕ} [hp : Fact p.Prime] (hk : p ≤ D.k)
    (l : ℕ) :
    3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) ≤
      padicValNat p (D.lossProduct l) := by sorry

end Data

end New
