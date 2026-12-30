import New.Spanning.Frames.BesselVector
import New.Spanning.Frames.OneFrame

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

theorem inv_two_pow_le_groupMeasure {B : ℝ≥0∞}
    (hB : 2 ≤ B ∧ volume ((P.integers : Set A) \ P.intUnits) ≤ B⁻¹) :
    2⁻¹ ^ 𝔰.n ≤ F.groupMeasure (unitaryLevel integers 1 T.splitGram) := by sorry

theorem exists_stableProducts_eq_unit_mul_integers (a : Fin 𝔰.ϱ) (x y : T.G) :
    ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by sorry

theorem stableProducts_subset {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) :
    F.stableProducts a x y ⊆ P.integers := by sorry

theorem exists_ideal_depth_eq {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) (y : T.G) :
    ∃ I : Ideal P.integers,
      (∀ t : P.integers, t ∈ I ↔ ↑t ∈ F.stableProducts a x y) ∧ F.depth a x y = I.cardQuot := by sorry

theorem exists_unit_mem_stableProducts (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0) :
    ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by sorry

theorem exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero {Γ : Gauge F}
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ besselU, ∃ v ∈ besselU,

      u * x ∈ F.boxSet ∧ v * y ∈ F.boxSet ∧

      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by sorry

theorem prod_mem_of_formMajorant_ne_zero (Z : F.IntermediateGroup) {j : ℕ}
    (hj : j ≤ 𝔰.ϱ) {p q : ℕ → Aˣ} {x : T.G}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) {l : ℕ} (hl : l ≤ j) :
    (∏ a ∈ Finset.range l, p a).val ∈ integers ∧ (∏ a ∈ Finset.range l, q a).val ∈ integers := by sorry

theorem exists_unit_multiple_of_prod_mem (j K : ℕ) (r : ℕ → Aˣ)
    (h_minor : ∀ l ≤ j, (∏ a ∈ Finset.range l, r a).val ∈ integers) :
    ∃ β : Aˣ, β.val ∈ integers ∧
      (∀ l ≤ j, (β / ∏ a ∈ Finset.range l, r a).val ∈ integers) ∧
      (∀ i < j, (β / r i).val ∈ integers) ∧
      finHeadWeight K j r = √(genIndex β.val) ^ K := by sorry

theorem two_div_modulus_pow_le_mul_sqrt_genIndex_pow {α g β γ : Aˣ} (hg : g.val ∈ P.integers)
    (hβ : β.val ∈ P.integers) (hγ : γ.val ∈ P.integers)
    (h_modulus : P.modulus α = P.modulus g * (P.modulus β * P.modulus γ) ^ 2) {E K : ℕ}
    (hE : 4 * E ≤ K) :
    (2 / P.modulus α) ^ E ≤
      (2 / P.modulus g) ^ K * ENNReal.ofReal (√(genIndex β.val) ^ K * √(genIndex γ.val) ^ K) := by sorry

theorem exists_gauge_of_formMajorant_ne_zero {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    (Z : F.IntermediateGroup) {j : ℕ} (hj : j ≤ 𝔰.ϱ) (K : ℕ) (p q : ℕ → Aˣ)
    (h_ne : ∃ x : T.G, F.formMajorant j p q Z.besselVector x ≠ 0) :
    ∃ (α : Aˣ) (hα_mem : α.val ∈ integers) (hα_star : star α.val = α.val),
      let Γ : Gauge F := h.gauge α hα_mem hα_star
      Γ.IsHead j p ∧
      Γ.IsHead j q ∧
      (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) ∧
      (∀ i : ℕ, i < j → (p i)⁻¹.val - (q i)⁻¹.val ∈ Γ.ofSize 1) ∧
      ∀ E : ℕ, 4 * E ≤ K →
        Γ.loss ^ E ≤
          (2 / P.modulus F.levelUnit) ^ K * ENNReal.ofReal
            (finHeadWeight K j p * finHeadWeight K j q) := by sorry

theorem mem_positions_of_formMajorant_ne_zero {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) :
    x ∈ F.positions := by sorry

theorem exists_star_eq_common_multiple {j : ℕ} {d : Fin 𝔰.ϱ → Aˣ}
    (hd_int : ∀ i : Fin 𝔰.ϱ, (d i).val ∈ P.integers) {σ : ℝ≥0∞} (hσ_le : σ ≤ 1)
    (hd_modulus : ∀ i : Fin 𝔰.ϱ, j ≤ i → σ ^ 2 ≤ P.modulus (d i)) :
    ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C := by sorry

theorem exists_volume_stableProducts_le {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    {x y : T.G} (Z : F.IntermediateGroup) {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα_mem : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα_mem hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, j ≤ i ∧ volume (F.stableProducts i y x) ≤ σ ^ 2 := by sorry

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
