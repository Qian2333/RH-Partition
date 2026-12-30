import New.Spanning.Bessel.Basic
import New.Spanning.Frames.Depth

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

def PlaceData.headDensity (_ : PlaceData ι T m) : ℝ≥0∞ :=
  ∏ a ∈ .range j, (P.modulus (p a * q a) ^ (2⁻¹ : ℝ)) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))

@[simp] abbrev frameCorrelation (d x y : T.G) : ℂ := ⟪W x, W (d * y)⟫_ℂ

structure Place.IsBessel (η : Aˣ) : Prop extends IsBoundedMeasurable W where

  map_unipotent_mul : ∀ u ∈ T.besselU, ∀ x : T.G, W (u * x) = ψ (η * simpleRootSum u) • W x

structure PlaceData.IsCut : Prop extends P.IsBessel W F.levelUnit⁻¹ where

  exists_mul_mem_box : ∀ {x : T.G}, W x ≠ 0 → ∃ u ∈ T.besselU, u * x ∈ F.boxSet

def PlaceData.pairingNormSq : ℝ≥0∞ :=
  ∫⁻ x : T.G, ∫⁻ y : T.G, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0

def PlaceData.partialCorrelationProduct (d w g : T.G) : ℂ :=
  F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
    conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x))

def PlaceData.formIntegrand (ω : T.G → ℂ) (g : T.G) : ℂ :=
  ∫ σ : T.G, ∫ τ : T.G, ω (σ * τ⁻¹) *
    F.partialCorrelationProduct (j + 1) W x (weylRatio j p q) (σ * weylElem j p * τ⁻¹)
      (σ * g) ∂F.floorMeasure j ∂F.floorMeasure j

def PlaceData.floorForm (ω : T.G → ℂ) : ℂ :=
  (F.headDensity j p q).toReal *
    ∫ z : T.G × T.G, F.formIntegrand j p q W z.1 ω z.2 ∂F.groupMeasure.prod
      (F.partialGroupMeasure 0 j)

def PlaceData.formIntegrandL1Norm (ω : T.G → ℂ) : ℝ≥0∞ :=
  ∫⁻ g : T.G, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j

def PlaceData.formMajorant : ℝ≥0∞ :=
  ∫⁻ g : T.G, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
      ((weylElem j p)⁻¹ * g * x) ∂F.partialGroupMeasure 0 j

def Gauge.weightedSquareProduct : ℝ≥0∞ :=
  (∏ a ∈ .range j, F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
    F.weightedSquareIntegral 0 (frameCorrelation W 1) x * F.weightedSquareIntegral j
      (frameCorrelation W (weylRatio j p q)) x

structure PlaceData.IsActive (y : T.G) : Prop where

  inner_ne_zero : ⟪W y, W (y * x)⟫_ℂ ≠ 0

  isNear_left : F.IsNear j ((weylElem j p)⁻¹ * y)

  isNear_right : F.IsNear j ((weylElem j q)⁻¹ * (y * x))

def PlaceData.HasDeepVector (D : ℝ≥0∞) : Prop :=
  ∀ y : T.G, F.IsActive j p q W x y → ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ D ≤ F.depth a y x

variable {j p q W x}

lemma PlaceData.hasDeepVector_inv_iff {σ : ℝ≥0∞} : F.HasDeepVector j p q W x σ⁻¹ ↔
    ∀ y : T.G, F.IsActive j p q W x y →
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ volume (F.stableProducts a y x) ≤ σ := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

theorem frameGram_diag_mul {x : T.G} {b : Fin 𝔰.n}
    (h : x ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
    T.frameGram (x * y : T.G) b b = T.frameGram y b b ∧
      T.frameGram (y * x : T.G) b b = T.frameGram y b b := by sorry

end

variable {j p q W x}

theorem PlaceData.enorm_floorForm_le (ω : T.G → ℂ) :
    ‖F.floorForm j p q W ω‖ₑ ≤
      F.headDensity j p q * ∫⁻ x : T.G, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure := by sorry

theorem PlaceData.partialGroupMeasure_top :
    F.partialGroupMeasure 𝔰.ϱ 2 = F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ := by sorry

lemma Gauge.isCompact_hasMatrixSize {j : ℕ} (Γ : Gauge F) :
    IsCompact {y : T.G | Γ.HasMatrixSize j (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)} := by sorry

omit [IsHermitianUnit T.splitGram] in

theorem Place.IsBessel.besselOrbitalIntegral_besselU_mul {W : T.G → EuclideanSpace ℂ I} {η : Aˣ}
    (hW : P.IsBessel W η) (μ : Measure T.G) [μ.IsMulLeftInvariant] {u u' : T.G}
    (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU) (γ : T.G) :
    besselOrbitalIntegral μ W (u⁻¹ * γ * u') =
      (conj (P.ψ (η * simpleRootSum u)) * P.ψ (η * simpleRootSum u')) •
        besselOrbitalIntegral μ W γ := by sorry

theorem PlaceData.IsCut.isNear_of_ne_zero (hk : F.IsCut W) (h : W x ≠ 0) : F.IsNear j x := by sorry

theorem Gauge.leadingMinor_mem_ofSize_of_besselOrbitalIntegral_ne_zero (Γ : Gauge F)
    {W : T.G → EuclideanSpace ℂ I} (hW : F.IsCut W) {μ : Measure T.G} {γ : T.G}
    (hγ : besselOrbitalIntegral μ W γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) j ∈
      Γ.ofSize (9 * 𝔰.n) := by sorry

theorem PlaceData.IsCut.formIntegrandL1Norm_le_formMajorant {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (hW : F.IsCut W) {ω : T.G → ℂ} (hω_le : ∀ y : T.G, ‖ω y‖ ≤ 1) :
    F.formIntegrandL1Norm j p q W x ω ≤ F.formMajorant j p q W x := by sorry

theorem Gauge.hasMatrixSize_of_ne_zero {p : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hW : F.IsCut W) {y : T.G} (hp : Γ.IsHead 𝔰.ϱ p) (hx_top : x ∈ floorGroup 𝔰.ϱ)
    (hy : W y ≠ 0) (hy' : W ((weylElem 𝔰.ϱ p * x)⁻¹ * y) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by sorry

theorem Gauge.inner_besselOrbitalIntegral {p q : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hk : F.IsCut W) {μ : Measure T.G} [IsHaarMeasure μ] (hW : Continuous W)
    (hp : Γ.IsHead 𝔰.ϱ p) (hq : Γ.IsHead 𝔰.ϱ q) (hx_top : x ∈ floorGroup 𝔰.ϱ) :
    ⟪besselOrbitalIntegral μ W (weylElem 𝔰.ϱ p * x),
      besselOrbitalIntegral μ W (weylElem 𝔰.ϱ q * x)⟫_ℂ =
      ∫ z : T.G × T.G, ⟪W z.1, W z.2⟫_ℂ *
        conj ⟪W ((weylElem 𝔰.ϱ p * x)⁻¹ * z.1), W ((weylElem 𝔰.ϱ q * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by sorry

lemma Gauge.isPairingKernel_frameCorrelation (Γ : Gauge F) (hW : F.IsCut W) (j : ℕ) (p q : ℕ → Aˣ) :
    F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) := by sorry

theorem Gauge.isPairingKernel_frameCorrelation_one {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (j : ℕ) : F.IsPairingKernel j (frameCorrelation W 1) 1 := by sorry

lemma PlaceData.partialCorrelationProduct_eq {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ : Gauge F)
    (hW : F.IsCut W) :
    F.partialCorrelationProduct j W x (weylRatio j p q) (weylElem j p) = F.formIntegrand j p q W x
      1 := by sorry

theorem PlaceData.floorForm_zero_eq_integral (Γ : Gauge F) (hW : F.IsCut W) (p q : ℕ → Aˣ) :
    F.floorForm 0 p q W 1 =
      (∫ z : T.G, ‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 ∂F.groupMeasure : ℝ) := by sorry

lemma PlaceData.integrable_and_integral_succ_eq_mul_floorForm {W : T.G → EuclideanSpace ℂ I}
    (Γ : Gauge F) (hW : F.IsCut W) (b : Fin 𝔰.n) {ζ : Measure T.G} [SFinite ζ] {v : A → T.G}
    {ρ : A → ℝ≥0∞} {Ψ φ : A → ℂ} {t : ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure ≠ ∞)
    (hζ : ∀ᵐ n : T.G ∂ζ, n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b)
    (hρ : ∀ᵐ c : A, ρ c < ∞)
    (h_conv : F.floorMeasure b = (volume.withDensity ρ).map (fun c : A ↦ (v c)⁻¹) ∗ₘ ζ)
    (hΨ : ∀ᵐ c : A,
      Ψ c = t *
          (F.headDensity b p q * ρ c).toReal •
            (φ (T.frameGram (v c) b b) *
              ∫ z : T.G × T.G, F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q)
                (weylElem b p * v c)
                z.2 ∂F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)))
    (hv : Measurable v := by fun_prop) (hρm : Measurable ρ := by fun_prop) :
    Integrable Ψ ∧ ∫ c : A, Ψ c =
      t * F.floorForm b p q W fun x : T.G ↦ φ (T.frameGram x b b) := by sorry

theorem Gauge.integral_weight_mul_floorForm_succ {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ) {φ : A → ℂ} (hφ : Measurable φ)
    (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      φ c * (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ φ (T.frameGram x a.castSucc a.castSucc) := by sorry

theorem Gauge.integral_psi_mul_floorForm_succ (Γ : Gauge F) (hW : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ)
    (η : A) (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      ψ (η * c) *
        (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ ψ (η * T.frameGram x a.castSucc a.castSucc) := by sorry

end New.Floors

end
