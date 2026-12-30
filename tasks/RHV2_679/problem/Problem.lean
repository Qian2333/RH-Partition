import New.Reduction.Data.LevelAndTwists

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

def columnCount (τ : D.Φ) (h : ℕ) : ℕ :=
  if h = 1 then
    (if τ ∈ D.aPlaces then D.a else 0)
  else if h = D.k then
    D.liftWeight 1 τ - (D.k + D.t + 1) / 2
  else if D.k < h ∧ D.t + 1 ∣ h - D.k then D.gap - (D.t + 1) else 0

lemma columnCount_le (τ : D.Φ) (h a : ℕ) :
    (if h = 1 then a else D.columnCount τ h) ≤
      (if h = 1 then a else 0) + (if h = D.k then D.liftWeight 1 τ else 0) + D.gap := by sorry

def lastEntry (j : ℕ) (τ : D.Φ) : ℤ := if j = 0 then 0 else (D.n (j - 1) / 2 - D.liftWeight j τ : ℤ)

def keptColumns (h : ℕ) : ℕ := if D.k ≤ h ∧ D.t + 1 ∣ h - D.k then D.reducedHalfGap else 0

def columnsY (τ : D.Φ) (h : ℕ) : ℕ :=
  D.keptColumns h + (D.columnCount τ (h + 1) - D.keptColumns (h + 1))

end New.Data

section Diagrams

open Finset

namespace New

def twiceBlockEntry (n p : ℕ) : ℤ := n - 1 - 2 * p

lemma sum_twiceBlockEntry (n : ℕ) : ∑ p ∈ range n, twiceBlockEntry n p = 0 := by sorry

namespace Data

variable {P : Parameters} (D : Data P)

lemma n_zero : D.n 0 = D.k := by sorry

lemma n_succ (j : ℕ) : D.n (j + 1) = D.n j + (D.t + 1) := by sorry

lemma k_le_n (j : ℕ) : D.k ≤ D.n j := by sorry

lemma n_pos (j : ℕ) : 0 < D.n j := by sorry

lemma n_even (j : ℕ) : Even (D.n j) := by sorry

lemma liftWeight_add (j : ℕ) (τ : D.Φ) (i : ℕ) :
    D.liftWeight (j + i) τ = D.liftWeight j τ + i * D.gap := by sorry

lemma liftWeight_succ (j : ℕ) (τ : D.Φ) : D.liftWeight (j + 1) τ = D.liftWeight j τ + D.gap := by sorry

lemma halfGap_le_liftWeight (j : ℕ) (τ : D.Φ) :
    D.halfGap ≤ D.liftWeight j τ := by sorry

def firstRowExcess (τ : D.Φ) : ℕ := if τ ∈ D.aPlaces then D.a else 0

def paramX (τ : D.Φ) (p : ℕ) : ℤ :=
  if p < D.k then
    twiceBlockEntry D.k p + if p = 0 then 2 * (D.firstRowExcess τ : ℤ) else 0
  else
    twiceBlockEntry (D.t + 1) ((p - D.k) % (D.t + 1)) -
      2 * D.liftWeight ((p - D.k) / (D.t + 1) + 1) τ

lemma paramX_block (j : ℕ) (τ : D.Φ) {b : ℕ} (hb : b < D.t + 1) :
    D.paramX τ (D.n j + b) = twiceBlockEntry (D.t + 1) b - 2 * D.liftWeight (j + 1) τ := by sorry

def weightX (j : ℕ) (τ : D.Φ) (p : ℕ) : ℤ := (D.paramX τ p - twiceBlockEntry (D.n j) p) / 2

lemma two_mul_weightX (j : ℕ) (τ : D.Φ) {p : ℕ} :
    2 * D.weightX j τ p = D.paramX τ p - twiceBlockEntry (D.n j) p := by sorry

def liftDiagram (j : ℕ) (τ : D.Φ) (p : ℕ) : ℤ :=
  if p < D.n j then D.weightX j τ p + D.liftWeight (j + 1) τ - D.n (j + 1) / 2 else 0

lemma weightX_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n (j + 1)) :
    D.weightX (j + 1) τ p = D.liftDiagram j τ p + (D.n j / 2 - D.liftWeight (j + 1) τ) := by sorry

lemma liftDiagram_zero (τ : D.Φ) {p : ℕ} (hp : p < D.k) :
    D.liftDiagram 0 τ p =
      (if p = 0 then (D.firstRowExcess τ : ℤ) else 0) + (D.liftWeight 1 τ - D.n 1 / 2) := by sorry

lemma liftDiagram_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n (j + 1)) :
    D.liftDiagram (j + 1) τ p = D.liftDiagram j τ p + (D.gap - (D.t + 1)) := by sorry

lemma columnCount_one (τ : D.Φ) : D.columnCount τ 1 = D.firstRowExcess τ := by sorry

lemma one_lt_k : 1 < D.k := by sorry

lemma cast_columnCount_k (τ : D.Φ) : (D.columnCount τ D.k : ℤ) = D.liftWeight 1 τ - D.n 1 / 2 := by sorry

lemma cast_columnCount_n_succ (j : ℕ) (τ : D.Φ) :
    (D.columnCount τ (D.n (j + 1)) : ℤ) = D.gap - (D.t + 1) := by sorry

lemma columnCount_eq_zero_of_lt_k (τ : D.Φ) {u : ℕ} (h_one : u ≠ 1) (hu : u < D.k) :
    D.columnCount τ u = 0 := by sorry

lemma not_dvd_sub_k (j : ℕ) {u : ℕ} (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) : ¬D.t + 1 ∣ u - D.k := by sorry

lemma columnCount_eq_zero_of_mem_Ioo (j : ℕ) (τ : D.Φ) {u : ℕ}
    (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) :
    D.columnCount τ u = 0 := by sorry

lemma cast_sum_columnCount_Ioo_k (τ : D.Φ) {p : ℕ} :
    ((∑ u ∈ Ioo p D.k, D.columnCount τ u : ℕ) : ℤ) =
      if p = 0 then (D.firstRowExcess τ : ℤ) else 0 := by sorry

lemma sum_columnCount_Ioo_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n j) :
    ∑ u ∈ Ioo p (D.n (j + 1)), D.columnCount τ u =
      ∑ u ∈ Ioo p (D.n j), D.columnCount τ u + D.columnCount τ (D.n j) := by sorry

lemma liftDiagram_eq_sum_columnCount (j : ℕ) (τ : D.Φ) (p : ℕ) :
    D.liftDiagram j τ p = (∑ u ∈ Ioo p (D.n (j + 1)), D.columnCount τ u : ℕ) := by sorry

lemma liftDiagram_le {j : ℕ} (τ : D.Φ) (hj : j < D.m) (p : ℕ) :
    D.liftDiagram j τ p ≤
      if p = 0 then (D.firstRowExcess τ + D.liftWeight (j + 1) τ : ℤ)
      else if p < D.k then (D.liftWeight (j + 1) τ : ℤ) else D.m * D.gap := by sorry

lemma weightX_eq (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n j) :
    D.weightX j τ p = D.lastEntry j τ + (∑ u ∈ Ioo p (D.n j), D.columnCount τ u : ℕ) := by sorry

lemma lastEntry_eq (j : ℕ) (τ : D.Φ) :
    D.lastEntry j τ = D.n (j + 1) / 2 - D.liftWeight (j + 1) τ + D.columnCount τ (D.n j) := by sorry

lemma two_mul_targetParameter_of_lt (τ : D.Φ) {p : ℕ} (hp : p + 1 < D.k) :
    2 * D.targetParameter τ p = twiceBlockEntry (D.k - 1) p := by sorry

lemma targetParameter_k_sub_one_add (τ : D.Φ) (i : ℕ) :
    D.targetParameter τ (D.k - 1 + i) = D.halfGap - D.liftWeight (i + 1) τ := by sorry

def sortedParamY (τ : D.Φ) (p : ℕ) : ℤ :=
  if p + 1 < D.k then
    2 * D.targetParameter τ p
  else if D.t + 1 ∣ p + 1 - D.k then
    2 * D.targetParameter τ (D.k - 1 + (p + 1 - D.k) / (D.t + 1))
  else
    twiceBlockEntry D.t ((p + 1 - D.k) % (D.t + 1) - 1) -
      2 * D.liftWeight ((p + 1 - D.k) / (D.t + 1) + 1) τ

lemma sortedParamY_n_sub_one (j : ℕ) (τ : D.Φ) :
    D.sortedParamY τ (D.n j - 1) = 2 * D.targetParameter τ (D.k - 1 + j) := by sorry

lemma sortedParamY_block (j : ℕ) (τ : D.Φ) {b : ℕ} (hb : b < D.t) :
    D.sortedParamY τ (D.n j + b) = twiceBlockEntry D.t b - 2 * D.liftWeight (j + 1) τ := by sorry

def weightY (τ : D.Φ) (p : ℕ) : ℤ := (D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p) / 2

lemma sortedParamY_sub_paramX (τ : D.Φ) (p : ℕ) :
    D.sortedParamY τ p - D.paramX τ (p + 1) - 1 = 2 * D.keptColumns (p + 1) := by sorry

lemma twiceBlockEntry_n_sub_one (p : ℕ) :
    twiceBlockEntry (D.n D.m - 1) p = twiceBlockEntry (D.n D.m) (p + 1) + 1 := by sorry

lemma weightY_eq_weightX_add (τ : D.Φ) (p : ℕ) :
    D.weightY τ p = D.weightX D.m τ (p + 1) + D.keptColumns (p + 1) := by sorry

lemma two_mul_weightY (τ : D.Φ) {p : ℕ} :
    2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p := by sorry

lemma keptColumns_le_columnCount (τ : D.Φ) (u : ℕ) : D.keptColumns u ≤ D.columnCount τ u := by sorry

lemma keptColumns_eq_zero_of_lt_k {u : ℕ} (hu : u < D.k) : D.keptColumns u = 0 := by sorry

lemma keptColumns_n_sub_one : D.keptColumns (D.n D.m - 1) = 0 := by sorry

lemma sum_columnsY_add_keptColumns (τ : D.Φ) {u N : ℕ} (hN : u ≤ N) :
    ∑ v ∈ Ico u N, D.columnsY τ v + D.keptColumns N =
      ∑ v ∈ Ico (u + 1) (N + 1), D.columnCount τ v + D.keptColumns u := by sorry

lemma weightY_eq (τ : D.Φ) {p : ℕ} (hp : p < D.n D.m - 1) :
    D.weightY τ p = D.lastEntry D.m τ + (∑ u ∈ Ioo p (D.n D.m - 1), D.columnsY τ u : ℕ) := by sorry

lemma keptColumns_le_halfGap (u : ℕ) : D.keptColumns u ≤ D.halfGap := by sorry

lemma columnCount_sub_keptColumns_le_halfGap (τ : D.Φ) {u : ℕ} (hu : D.k < u) :
    D.columnCount τ u - D.keptColumns u ≤ D.halfGap := by sorry

lemma columnsY_le (τ : D.Φ) {u : ℕ} (hu : D.k ≤ u) : D.columnsY τ u ≤ D.gap := by sorry

def branchExponent (τ : D.Φ) : ℤ :=
  ∑ p ∈ range (D.n D.m), D.weightX D.m τ p - ∑ p ∈ range (D.n D.m - 1), D.weightY τ p

lemma sum_paramX (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j), D.paramX τ p =
      2 * D.firstRowExcess τ - 2 * (D.t + 1) * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by sorry

lemma sum_sortedParamY (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j - 1), D.sortedParamY τ p =
      -2 * ∑ i ∈ range j, (D.liftWeight (i + 1) τ - D.halfGap : ℤ) -
        2 * D.t * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by sorry

lemma branchExponent_eq (τ : D.Φ) : D.branchExponent τ = D.firstRowExcess τ - D.m * D.halfGap := by sorry

lemma branchExponent_eq_sum_columns (τ : D.Φ) :
    D.branchExponent τ =
      (∑ u ∈ Ioo 0 (D.n D.m), (D.columnCount τ u - D.keptColumns u) : ℕ) + D.lastEntry D.m τ := by sorry

lemma sum_branchExponent :
    (∑ τ : D.Φ, D.branchExponent τ : ℝ) = #D.aPlaces * D.a - D.f * (D.m * D.halfGap) := by sorry

end Data

end New

end Diagrams

end
