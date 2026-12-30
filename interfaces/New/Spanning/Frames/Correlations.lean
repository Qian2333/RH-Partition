import New.Spanning.Frames.Levels
import New.Spanning.Frames.TwoGauges

noncomputable section

namespace New.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

namespace PlaceData

variable (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

def FloorMassLe (c : T.G → ℝ≥0∞) : Prop :=
  ∀ g : T.G,
    ∫⁻ σ : T.G in {σ : T.G | F.IsNear (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ K

def partialCorrelation : ℂ := ∫ x : T.G, k (x * g) (x * y) ∂F.quotientMeasureFrom j

structure IsPairingKernel : Prop where

  measurable : Measurable ↿k

  equivariance : ∀ {l : ℕ} {n n' : T.G}, n ∈ unipotentBelow l → n' ∈ unipotentBelow l → ∀ g y : T.G,
    F.partialCorrelation (l + 1) k (n * g) (n' * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (w * n' * w⁻¹) - simpleRootSum n)) *
        F.partialCorrelation (l + 1) k g y

  conj_eq_self : ∀ s ∈ floorGroup j, w * s * w⁻¹ = s

  exists_lintegral_le (l : ℕ) :
    ∃ c < ∞, ∀ g y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c

  isNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : T.G},
    F.partialCorrelation l k g y ≠ 0 → F.IsNear l g

def invDepthWeight : T.G → ℝ≥0∞ :=
  {z : T.G | F.IsNear j z}.indicator fun z : T.G ↦ (F.depthWeight j z x)⁻¹

def pivotL1Norm : ℝ≥0∞ :=
  ∫⁻ σ : T.G, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

abbrev weightedSquare : ℝ≥0∞ := F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^
  2

def weightedSquareSum (x : T.G) (j : ℕ) (g : T.G) : ℝ≥0∞ :=
  if j < 𝔰.n then
    ∫⁻ σ : T.G,
      F.weightedSquare j k x (σ * g) + weightedSquareSum x (j + 1) (σ * g) ∂F.floorMeasure j
  else
    0

def weightedSquareIntegral : ℝ≥0∞ := ∫⁻ g : T.G,
  F.weightedSquareSum k x j g ∂descConv F.floorMeasure 0 j

end PlaceData

structure Gauge extends Size T where

  loss : ℝ≥0∞

  isCompact_ofSize (j : ℕ) : IsCompact (ofSize j)

  two_le_loss : 2 ≤ loss

  loss_ne_top : loss ≠ ∞

  pairs_le : m ≤ 9 * 𝔰.n

  one_le_kernelBound : 1 ≤ P.kernelBound

  levelUnit_mem_ofSize : (F.levelUnit : A) ∈ ofSize 1

  hasMatrixSize_basisMatrix : toSize.HasMatrixSize 1 F.basisMatrix

  traceOne_div_mem_ofSize : element * skewUnit⁻¹.val ∈ ofSize 1

  hasMatrixSize_boxSet ⦃x : T.G⦄ : x ∈ F.boxSet → toSize.HasMatrixSize 1 x.val.val

  mem_vecsOfSize_of_mem_closePairs ⦃ω₁ ω₂ : 𝔰.BesselIndex → A⦄ : (ω₁, ω₂) ∈ F.closePairs →
    ω₁ ∈ toSize.vecsOfSize 1 ∧ F.levelUnit⁻¹.val • (ω₁ - ω₂) ∈ toSize.vecsOfSize 1

  exists_unit_smul_mem_closePairs (i : ℕ) : F.levelUnit⁻¹.val ∈ ofSize 1 →
    ∃ c : Aˣ, c⁻¹.val ∈ ofSize (i + 2) ∧
      ∀ ω₁ ∈ toSize.vecsOfSize i, ∀ ω₂ ∈ toSize.vecsOfSize i,
        (c.val • ω₁, c.val • ω₂) ∈ F.closePairs

  modulus_le (j : ℕ) (u : Aˣ) : (u : A) ∈ ofSize j → P.modulus u ≤ loss ^ j

  volume_ofSize_le (j : ℕ) : volume (ofSize j) ≤ loss ^ (j + 1)

  two_mul_blockRank_le : 2 * F.blockRank ≤ card ι

  exists_blockKernel : ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
      ∀ (β : skewAdjoint A) (j : ℕ), l β (toSize.vecsOfSize j) ≤ loss ^ (F.blockRank * (j + 1))

  exists_commonBound : ∀ g ∈ F.boxSet, ∀ z ∈ F.positions, ∀ v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A,
      ∃ φ : (F.FreeIndex → A) → ℝ≥0∞, F.IsCommonBound toSize loss (F.commonVectors g z v) φ

@[simp]
lemma Gauge.one_le_loss (Γ : Gauge F) : 1 ≤ Γ.loss := by sorry

theorem Gauge.leadingMinor_mem_ofSize_of_isNear {F : PlaceData ι T m} (Γ : Gauge F) {l : ℕ}
    {γ y : T.G} (hy : F.IsNear l y) (hγy : F.IsNear l (γ⁻¹ * y))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram γ.val.val) j ∈ Γ.ofSize (9 * 𝔰.n) := by sorry

def Gauge.positionsOfSize (Γ : Gauge F) : Set T.G :=
  {z ∈ F.positions | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))}

end LevelGauge

end New.Floors

end

section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

namespace PlaceData

@[simp]
lemma isNear_mul_iff (hξ : ξ ∈ partialUnitriangularGroup j) :
    F.IsNear j (ξ * g) ↔ F.IsNear j g := by sorry

lemma IsNear.anti (h_near : F.IsNear i g) (hji : j ≤ i) : F.IsNear j g := by sorry

lemma IsNear.of_floorGroup_mul (h_near : F.IsNear i (x * g)) (hx : x ∈ floorGroup j)
    (hji : j ≤ i := by first | rfl | lia) :
    F.IsNear j g := by sorry

open Pointwise in

lemma measurableSet_isNear : MeasurableSet {g : T.G | F.IsNear j g} := by sorry

lemma quotientMeasureFrom_isNear_le {V : ℝ≥0∞} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) (l : ℕ)
    (c : T.G) :
    F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by sorry

end PlaceData

lemma Size.mem_vecsOfSize_of_congrBelow_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A} {v : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a
      (((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1) v)
    (h_short : u⁻¹.val • v ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by sorry

omit [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A] in

lemma isOrthogonalBelow_single_eStar (a : Fin 𝔰.ϱ) :
    IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

lemma congrBelow_sub_one_mulVec {n ν : T.G} (hn : n ∈ floorGroup a) (hν : ν ∈ unipotentBelow a) :
    CongrBelow a ((n.val.val - 1) *ᵥ Pi.single (eStar a) 1)
      (((ν * n).val.val - 1) *ᵥ Pi.single (eStar a) 1) := by sorry

lemma Size.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A}
    (h_column : ∃ ν ∈ T.unipotentBelow a, u⁻¹.val • (fun k : 𝔰.BesselIndex ↦
      ((ν * heisenbergElem a t).val.val - 1) k (eStar a)) ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by sorry

namespace Gauge

lemma measurableSet_vecsOfSize {n : Type} [Fintype n] : MeasurableSet (Γ.vecsOfSize (n := n) j) := by sorry

lemma isBalanced_of_isNear (h_near : F.IsNear j g) (ha : a < j) : Γ.IsBalanced g a 5 := by sorry

lemma orbitPoint_mem_vecsOfSize (hσ : σ ∈ floorGroup b) (hg : Γ.HasMatrixSize i g.val.val)
    (h_near : F.IsNear (b + 1) (σ * g)) : orbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by sorry

lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize := by sorry

end Gauge

end New.Floors

namespace New.Floors.PlaceData

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

@[fun_prop]
lemma stronglyMeasurable_partialCorrelation (hk : F.IsPairingKernel j k d) :
    StronglyMeasurable ↿(F.partialCorrelation l k) := by sorry

lemma mono (hk : F.IsPairingKernel j k d) (h : j ≤ l) : F.IsPairingKernel l k d := by sorry

lemma integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k d) (l : ℕ) (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by sorry

lemma integrable_quotientMeasureFrom_mconv_floorMeasure (hk : F.IsPairingKernel j k d) (l : ℕ)
    (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by sorry

lemma integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y))
      (F.floorMeasure l) := by sorry

lemma partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k d) :
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by sorry

lemma partialCorrelation_eq_integral_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) ∧
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by sorry

lemma enorm_partialCorrelation_le (hk : F.IsPairingKernel j k d) :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.pivotL1Norm l k g y := by sorry

lemma partialCorrelation_mul_left (hk : F.IsPairingKernel j k d) (hl : j ≤ l)
    (hs : s ∈ partialUnitriangularGroup l ⊓ floorGroup j) :
    F.partialCorrelation l k (s * g) (s * y) = F.partialCorrelation l k g y := by sorry

end IsPairingKernel

end New.Floors.PlaceData

end
