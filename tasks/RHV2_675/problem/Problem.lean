import New.Reduction.Data.LevelAndTwists

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

lemma x_pow_le_x₁ : D.x ^ 1000000 ≤ D.x₁ := by sorry

lemma x₁_pow_le_b : D.x₁ ^ 1000000 ≤ D.b := by sorry

lemma logX₁_pow_le_logB : D.logX₁ ^ 6 ≤ D.logB := by sorry

lemma logB_pow_le_x : D.logB ^ 100 ≤ D.x := by sorry

lemma m_sq_mem_Icc : (D.m : ℝ) ^ 2 ∈ Icc D.x (4 * D.x) := by sorry

lemma towerExp_ne_zero : D.towerExp ≠ 0 := by sorry

lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by sorry

lemma r_le_two_mul_k : D.r ≤ 2 * D.k := by sorry

lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by sorry

lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ l₀ D.towerExp := by sorry

lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) D.q₁ := by sorry

lemma f_even : Even D.f := by sorry

lemma q₁_le : (D.q₁ : ℝ) ≤ D.x ^ 12 := by sorry

lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by sorry

lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by sorry

lemma a_div_x₁_mem_Icc : (D.a : ℝ) / D.x₁ ∈ Icc (D.x ^ 999) (D.b / D.x ^ 999) := by sorry

lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N := by sorry

lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by sorry

lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by sorry

lemma abs_log_M_mul_rootDisc_le : |log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by sorry

end New.Data
