import Lib.SiegelWeil.OneVector.SiegelClassSum
import New.Spanning.Bessel.FillingData

noncomputable section

namespace New.Data

open Finset Real Filling Shape NumberField

variable {P : Parameters} (D : Data P)

lemma log_pow_div_pow_sub_one_le : log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ (2 / D.N : ℝ) := by sorry

lemma sum_two_div_two_pow_le_log_sub :
    ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by sorry

lemma abs_sum_log_mass_ratio_sub_le :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by sorry

lemma apply_deltaE_mem_Icc (v : D.Φ) : v (P.deltaE D.towerExp).val ∈ Set.Icc 2 D.b := by sorry

theorem two_div_and_inv_sqrt_deltaE_mem_Icc (v : D.Φ) :
    2 / v (P.deltaE D.towerExp).val ∈ Set.Icc D.b⁻¹ 1 ∧
      (√(v (P.deltaE D.towerExp).val))⁻¹ ∈ Set.Icc D.b⁻¹ 1 := by sorry

def unitSphereMass (l : ℕ) (v : D.Φ) : ℝ :=
  (2 * π) ^ l / (v (P.deltaE D.towerExp).val ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

def frameMass (v : D.Φ) : ℝ :=
  D.N ^ D.k * ∏ i ∈ Ico D.k D.r, D.unitSphereMass (i + 1) v

lemma unitSphereMass_pos (l : ℕ) (v : D.Φ) : 0 < D.unitSphereMass l v := by sorry

lemma frameMass_pos (v : D.Φ) : 0 < D.frameMass v := by sorry

lemma one_le_inv_unitSphereMass {l : ℕ} (hl_pos : 1 ≤ l) (v : D.Φ) :
    1 ≤ (D.unitSphereMass l v)⁻¹ := by sorry

lemma inv_unitSphereMass_le_pow {l : ℕ} (hl_le : l ≤ D.r) (v : D.Φ) :
    (D.unitSphereMass l v)⁻¹ ≤ D.x ^ (18 * l) := by sorry

lemma r_eq_k_add_two_mul_varrho_add_one : D.r = D.k + (2 * D.ϱ + 1) := by sorry

lemma cast_card_Ico_k_r : ((Ico D.k D.r).card : ℝ) = 2 * D.ϱ + 1 := by sorry

lemma inv_pow_le_frameMass (v : D.Φ) : (D.b ^ ((D.ϱ + 1) * D.r))⁻¹ ≤ D.frameMass v := by sorry

lemma log_prod_unitSphereMass (i : ℕ) :
    log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) =
      -(D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))) := by sorry

lemma abs_log_prod_unitSphereMass_sub_le {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| ≤
      2 / 2 ^ D.ϱ := by sorry

lemma prod_unitSphereMass_pos (l : ℕ) : 0 < ∏ v : D.Φ, D.unitSphereMass l v := by sorry

lemma prod_prod_unitSphereMass_pos :
    0 < ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v := by sorry

lemma prod_frameMass_eq_mul_prod :
    ∏ v : D.Φ, D.frameMass v =
      (D.N ^ D.k) ^ D.f * ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v := by sorry

lemma prod_frameMass_mul_le :
    (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
      (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) := by sorry

lemma sum_Ico_k_r_cast : ∑ i ∈ Ico D.k D.r, (i : ℝ) = (2 * D.ϱ + 1) * (D.k + D.ϱ) := by sorry

lemma log_prod_frameMass :
    log (∏ v : D.Φ, D.frameMass v) =
      D.f * (D.k * log D.N - ∑ i ∈ Ico D.k D.r, log i.factorial + (2 * D.ϱ + 1) *
        ((D.k + D.ϱ + 1) * (log 2 + log π) - (D.k + D.ϱ + 1 / 2) * log D.rootDisc)) := by sorry

lemma log_openCellConst :
    log D.shape.openCellConst =
      log 2 + D.k * log π - log (D.k - 1).factorial + ∑ i ∈ Ico D.k D.r, log i.factorial -
        (2 * D.ϱ + 1) * (log 2 + (D.k + D.ϱ + 1) * log π) := by sorry

lemma prod_frameMass_mul_openCellConst_eq :
    (∏ v : D.Φ, D.frameMass v) *
        (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) =
      D.filling.siegelConst * ((D.N ^ D.k) ^ D.f) ^ 2 *
        volÔ D.E ^ (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k))) := by sorry

end New.Data

end
