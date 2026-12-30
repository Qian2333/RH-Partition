import New.Spanning.Frames.Densities

namespace New.Floors.PlaceData

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {K : ENNReal}
  {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {x g y : T.G} {k : T.G → T.G → ℂ} {d : T.G}

lemma exists_ne_zero_of_pivotL1Norm_ne_zero (h : F.pivotL1Norm l k g y ≠ 0) :
    ∃ x ∈ floorGroup l, k (x * g) (x * y) ≠ 0 := by sorry

lemma lintegral_partialCorrelation_sq_le (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤
      F.weightedSquareSum k x l g / F.depthWeight l g x := by sorry

namespace IsPairingKernel

@[fun_prop]
lemma measurable_weightedSquareSum (hk : F.IsPairingKernel j k d) :
    Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x l g) := by sorry

lemma fixesLeft_weightedSquare_and_eq_zero (hk : F.IsPairingKernel j k d) :
    (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
    ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 := by sorry

lemma fixesLeft_weightedSquareSum_and_eq_zero (hk : F.IsPairingKernel j k d) (x : T.G) :
    (partialUnitriangularGroup j).FixesLeft (F.weightedSquareSum k x j) ∧
    ∀ g : T.G, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by sorry

lemma pivotL1Norm_sq_le (hk : F.IsPairingKernel j k d) {u v : T.G → ENNReal}
    (h_mass : F.FloorMassLe l K u)
    (h_bound : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ * g) * v σ)
    (hu : Measurable u := by fun_prop) (hv : Measurable v := by fun_prop) :
    F.pivotL1Norm l k g y ^ 2 ≤ K * ∫⁻ σ : T.G, v σ ∂F.floorMeasure l := by sorry

lemma pivotL1Norm_sq_le_of_floorMassLe_one (hk : F.IsPairingKernel j k d)
    (h_mass : F.FloorMassLe l K 1) :
    F.pivotL1Norm l k g y ^ 2 ≤
      K * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure l := by sorry

lemma weightedSquareIntegral_eq_add_succ (hk : F.IsPairingKernel j k d) (hl : l ≤ 𝔰.ϱ) :
    F.weightedSquareIntegral l k x =
      ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) +
        F.weightedSquareIntegral (l + 1) k x := by sorry

lemma weightedSquareIntegral_le_weightedSquareIntegral_zero (hk : F.IsPairingKernel j k d)
    (hl : l ≤ 𝔰.n) :
    F.weightedSquareIntegral l k x ≤ F.weightedSquareIntegral 0 k x := by sorry

end IsPairingKernel

end New.Floors.PlaceData

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)

lemma Gauge.lintegral_invDepthWeight_floorMeasure_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    (a : Fin 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (a + 1) x (σ * g) ∂F.floorMeasure a ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) * F.invDepthWeight a x g := by sorry

lemma Gauge.lintegral_invDepthWeight_descConv_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (l + i) x (σ * g) ∂descConv F.floorMeasure l i ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ i * F.invDepthWeight l x g := by sorry

lemma PlaceData.IsPairingKernel.lintegral_weightedSquare_le_weightedSquareSum {x : T.G}
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ)
    (g : T.G) :
    ∫⁻ σ : T.G, F.weightedSquare (l + i) k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by sorry

theorem lintegral_weightedSquareIntegral_le_of_lintegral_le {k : T.G → T.G → ℂ} {d : T.G} {c : ℝ≥0∞}
    {μ : Measure T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ)
    (h_term : ∀ {l : ℕ}, j ≤ l → l ≤ 𝔰.ϱ →
      ∫⁻ x : T.G, ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) ∂μ ≤ c) :
    ∫⁻ x : T.G, F.weightedSquareIntegral j k x ∂μ ≤ 𝔰.n * c := by sorry

lemma PlaceData.IsPairingKernel.enorm_partialCorrelation_mul_of_mem_unipotentBelow
    {k : T.G → T.G → ℂ} {d n : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hn : n ∈ unipotentBelow l) (g y : T.G) :
    ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ = ‖F.partialCorrelation (l + 1) k g y‖ₑ := by sorry

def Gauge.closeMass (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure l

def Gauge.cutSquare (k : T.G → T.G → ℂ) (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  (∞ * Γ.closeMass l g y) ⊓ ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2

def Gauge.climbConst (l : ℕ) : ℝ≥0∞ := if l < 𝔰.ϱ then Γ.floorConst l else 1

lemma Gauge.closeMass_mul_mul {l : ℕ} {g y σ t : T.G}
    (h : dirac σ ∗ₘ ascConv heisenbergMeasure l = ascConv heisenbergMeasure l ∗ₘ dirac t) :
    Γ.closeMass l (σ * g) (t * y) = Γ.closeMass l g y := by sorry

@[fun_prop]
lemma Gauge.measurable_cutSquare {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d)
    (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := by sorry

lemma Gauge.exists_centre_of_isNear (Γ : Gauge F) (a : Fin 𝔰.ϱ) {g y n₀ ν₀ : T.G}
    (h_near : F.IsNear (a + 1) g) (hn₀ : n₀ ∈ floorUnipotent a) (hν₀ : ν₀ ∈ unipotentBelow a)
    (hy₀ : g⁻¹ * (ν₀ * (n₀ * y)) ∈ Γ.positionsOfSize) :
    ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a, ∃ ν ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
      ∀ n ∈ floorUnipotent a, n * y ∈ Γ.closeBelow a g → ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by sorry

seal Finset.sum in

lemma Gauge.lintegral_cutSquare_le (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ) (g y : T.G) :
    ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ≤
      Γ.climbConst l *
        ∫⁻ σ : T.G, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) := by sorry

lemma Gauge.exists_factor_cutSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ + 1) :
    ∃ ρ : Measure T.G, SFinite ρ ∧
      F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ ρ ∧
      (∏ a ∈ range l, Γ.climbConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, Γ.cutSquare k l g y ∂ρ ∂descConv F.floorMeasure 0 (l + 1) ≤
        (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom
            0 := by sorry

theorem Gauge.lintegral_weightedSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, ∫⁻ g : T.G, F.weightedSquare l k x g
        ∂descConv F.floorMeasure 0 (l + 1) ∂F.groupMeasure ≤
      (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0 := by sorry

theorem Gauge.lintegral_weightedSquareIntegral_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, F.weightedSquareIntegral j k x ∂F.groupMeasure ≤
      𝔰.n * ((∏ l ∈ range 𝔰.ϱ, Γ.floorConst l) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0) := by sorry

lemma PlaceData.headDensity_sq_mul_eq_modulus (F : PlaceData ι T m) (p q : ℕ → Aˣ) (hj : j ≤ 𝔰.ϱ) :
    F.headDensity j p q ^ 2 * (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2 *
        ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a)) =
      P.modulus (∏ a ∈ range j, q a)⁻¹.val := by sorry

theorem Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq {p q : ℕ → Aˣ} {I : Type} [Fintype I]
    {W : T.G → EuclideanSpace ℂ I} (Γ Γ' : Gauge F) (hW_cut : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    [F.groupMeasure.IsHaarMeasure] (hq : Γ.IsHead j q) {S : Set T.G} {e : ℝ≥0∞} {f : T.G → ℝ≥0∞}
    (hS : S ⊆ Γ'.positionsOfSize)
    (h_point : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x : T.G in S, f x ∂F.groupMeasure ≤
      e * (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) *
        Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ'.loss ^ (25000 * 𝔰.n ^ 2) * F.pairingNormSq W *
          Γ.loss := by sorry

end New.Floors

end
