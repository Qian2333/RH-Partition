import Lib.Weil.Periods.LatticeBounds
import New.UpperBound.Seesaw.IntegralAsCosetSum
import New.UpperBound.Seesaw.UnfoldingStages

open Function Finset MulAction
noncomputable section
namespace New.Data
open Gf Seesaw IsTopologicalGroup
variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

lemma lt_m_of_le {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) : j < D.m := by sorry

lemma exists_conj_pow_mem_stdLevel {j : ℕ} {x : Gf D.E (D.Y j)}
    (hx : ∀ w : FinPlace D.E, ¬(w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → x.atPlace w ∈ localIntGL (D.Y j) w) :
    ∃ n : ℕ, ∀ u ∈ levelY ϑ j, (x * u * x⁻¹) ^ ϑ.normQ ^ n ∈ stdLevel D.E (D.Y j) := by sorry

structure IsStageCut (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) (T : Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j)) :
    Prop where

  mem_iff_smul_mem : ∀ p : (D.gradingY j hj).besselFin,
    ↑p ∈ stdLevel D.E (D.Y j) → ∀ c : Gf D.E (D.Y j) ⧸ levelY ϑ j, c ∈ T ↔ p • c ∈ T

  integral : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}

  multiplicity_dvd_pow : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    ∃ n : ℕ,
      coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ∣ ϑ.normQ ^ n

  ne_zero_of_hasBoundedOrbit : ∀ x : Gf D.E (D.Y j),
    (D.gradingY j hj).HasBoundedOrbit (twistIdele ϑ).val j x →
    coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ≠ 0

open scoped Pointwise in

lemma exists_isStageCut (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) :
    ∃ T : Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j), IsStageCut ϑ j hj T := by sorry

def cutPoints : ∀ j : ℕ, j ≤ 2 * D.ϱ + 1 → Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j)
  | 0, _ => (finite_quotient_image_of_isCompact (IsLevel.isOpen (K := levelY ϑ 0))
      (IsLevel.isCompact (K := D.chosenLevel))).toFinset
  | k + 1, hk => (exists_isStageCut ϑ (k + 1) hk).choose

lemma isStageCut_cutPoints (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1) :
    IsStageCut ϑ (k + 1) hk (cutPoints ϑ (k + 1) hk) := by sorry

def cutMultiplicity : ∀ j : ℕ, j ≤ 2 * D.ϱ + 1 → Gf D.E (D.Y j) ⧸ levelY ϑ j → ℕ
  | 0, _ => fun _ ↦ 1
  | k + 1, hk => coverMultiplicity (D.gradingY (k + 1) hk).besselFin (stdLevel D.E (D.Y (k + 1)))
      (cutPoints ϑ (k + 1) hk)

lemma mk_mem_cutPoints_zero {hj : 0 ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y 0)} :
    ↑x ∈ cutPoints ϑ 0 hj ↔ x ∈ D.chosenLevel := by sorry

lemma mem_localLevel_of_mem_cutPoints {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y j)}
    (hx : ↑x ∈ cutPoints ϑ j hj) :
    x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} := by sorry

lemma exists_cutMultiplicity_dvd {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y j)}
    (hx : ↑x ∈ cutPoints ϑ j hj) : ∃ n : ℕ, cutMultiplicity ϑ j hj x ∣ ϑ.normQ ^ n := by sorry

lemma inclXFin_gradingY_mem_besselFin {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) (b : Gf D.E (D.X j)) :
    (D.gradingY j hj).inclXFin b ∈ (D.gradingY j hj).besselFin := by sorry

lemma smul_mem_cutPoints_iff {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {b : Gf D.E (D.X j)}
    (hb : b ∈ D.levelX j) (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    c ∈ cutPoints ϑ j hj ↔ (D.gradingY j hj).inclXFin b • c ∈ cutPoints ϑ j hj := by sorry

lemma cutMultiplicity_smul {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} (b : Gf D.E (D.X j))
    (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    cutMultiplicity ϑ j hj ((D.gradingY j hj).inclXFin b • c) = cutMultiplicity ϑ j hj c := by sorry

variable {ϑ} in

lemma card_le_residueMatrixCount (hQ : ϑ.Q = ∅) {k : ℕ} (hk : k < D.m)
    {T : Finset (Gf D.E (D.Y k) ⧸ levelY ϑ k)}
    (hT : ∀ x : Gf D.E (D.Y k),
      ↑x ∈ T → x ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
    T.card ≤ D.residueMatrixCount := by sorry

section CutSum
variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

def cutSumAt (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M)
    (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) : M :=
  ∑ x ∈ cutPoints ϑ j hj, (cutMultiplicity ϑ j hj x : ℂ)⁻¹ • S (update c j x)

def cutSum : ∀ k : ℕ, k ≤ 2 * D.ϱ + 2 → ((∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) → M
  | 0, _, S => S fun i ↦ (1 : Gf D.E (D.Y i))
  | k + 1, hk, S => cutSum k (by omega) (cutSumAt ϑ k (by omega) S)

lemma map_cutSum (L : M →ₗ[ℂ] M') (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) :
    L (cutSum ϑ k hk S) =
      cutSum ϑ k hk fun c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ L (S c) := by sorry

lemma cutSumAt_smul {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    {b : Gf D.E (D.X k)} (hb : b ∈ D.levelX k) (h_eq : h k = (D.gradingY k hk).inclXFin b)
    (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    cutSumAt ϑ k hk (fun c' : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c' i) c =
      cutSumAt ϑ k hk S fun i : ℕ ↦ update h k 1 i • c i := by sorry

lemma cutSum_comp_smul (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    (h_low : ∀ (i : ℕ) (hi : i < k),
      ∃ b ∈ D.levelX i, h i = (D.gradingY i (by omega)).inclXFin b)
    (h_high : ∀ i : ℕ, k ≤ i → h i = 1) :
    (cutSum ϑ k hk fun c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c i) =
      cutSum ϑ k hk S := by sorry

lemma isAdmissibleCombination_cutSumAt {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M)
    (y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
    IsAdmissibleCombination
      (fun y' : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} ↦
        S fun i : ℕ ↦ ⟦(y' i).val⟧)
      Set.univ ϑ.normQ 1 (ϑ.Q = ∅) D.residueMatrixCount
      (cutSumAt ϑ k hk S fun i : ℕ ↦ ⟦(y i).val⟧) := by sorry

lemma isAdmissibleCombination_cutSum (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) :
    IsAdmissibleCombination
      (fun y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} ↦
        S fun i : ℕ ↦ ⟦(y i).val⟧)
      Set.univ ϑ.normQ 1 (ϑ.Q = ∅) (D.residueMatrixCount ^ k) (cutSum ϑ k hk S) := by sorry

end CutSum

end New.Data

end
