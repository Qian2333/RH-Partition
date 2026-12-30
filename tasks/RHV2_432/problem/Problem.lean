import New.Spanning.Frames.Gains

noncomputable section

namespace New.Floors

open MeasureTheory ENNReal Fintype PlaceData Finset Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

def PlaceData.shellNormalization (F : PlaceData ι T m) (W : T.G → EuclideanSpace ℂ I) : ℝ≥0∞ :=
  (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) * F.pairingNormSq W

structure Gauge.IsShell (Γ : Gauge F) (j : ℕ) (p q : ℕ → Aˣ) (W : T.G → EuclideanSpace ℂ I)
    (S : Set T.G) (height : ℝ≥0∞) : Prop where

  one_le_height : 1 ≤ height

  height_ne_top : height ≠ ∞

  exists_cover : ∃ 𝒢 : Finset (Gauge F), (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧
    S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧ ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2

  hasDeepVector : ∀ x ∈ S, ∀ σ : ℝ≥0∞, σ < 1 → Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ σ ^ (400 * 𝔰.n ^ 2) *
    height →
    F.HasDeepVector j p q W x (σ ^ 2)⁻¹

lemma Gauge.IsShell.subset_positions {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : S ⊆ F.positions := by sorry

lemma Gauge.IsShell.inv_height_mul_height {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : height⁻¹ * height = 1 := by sorry

variable [F.groupMeasure.IsHaarMeasure] {Γ : Gauge F} {j r : ℕ} {p q : ℕ → Aˣ}
  {W : T.G → EuclideanSpace ℂ I} {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

theorem Gauge.IsShell.setLIntegral_le {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hq : Γ.IsHead j q)
    (h_gain : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
        W := by sorry

theorem Gauge.IsShell.setLIntegral_formMajorant_le {S : Set T.G} {height τ : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_remote : Γ.loss ^ (2400 * 𝔰.n ^ 2) < height) (hτ : τ ^ (800 * 𝔰.n ^ 2) = height⁻¹) :
    F.headDensity j p q * ∫⁻ x in S, F.formMajorant j p q W x ∂F.groupMeasure ≤
      V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
        F.shellNormalization W := by sorry

theorem Gauge.IsShell.setLIntegral_le_inv_height {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V) (he : e ≤ 1)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : ∀ x ∈ S,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W) := by sorry

theorem Gauge.lintegral_le_of_shells {S : ℕ → Set T.G}
    (hS : ∀ i : ℕ, Γ.IsShell j p q W (S i) (2 ^ i)) (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by sorry

end New.Floors

end
