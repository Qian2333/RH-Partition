import Lib.DiscreteSeries.Bruhat.FloorMeasures
import Lib.SiegelWeil.Mass

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Ring Fintype FloorGroups Place Set Function
  SemilocalField

section Local

variable (A : Type) [SemilocalField A] [StarRing A]

class IntegralPlace extends Place A, isAdelic : IsAdelic (A := A) O where

  element_mem : element ∈ O

  skewUnit_mem : skewUnit.val ∈ O

  skewUnit_inv_mem : skewUnit⁻¹.val ∈ O

  kernelBound_eq_one : kernelBound = 1

  skewMeasure_setOf_mem : skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1

  self_dual (a : A) : (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O

  modulus_eq_inv_genIndex (x : A) : modulus x = (ENNReal.ofReal (genIndex x))⁻¹

variable {A}

namespace IntegralPlace

abbrev integers [IntegralPlace A] : Subring A := O

variable [P : IntegralPlace A]

theorem data_normalised :
    P.element ∈ O ∧
    P.skewUnit.val ∈ O ∧
    P.skewUnit⁻¹.val ∈ O ∧
    P.kernelBound = 1 ∧
    P.skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1 := by sorry

@[simp]
theorem volume_setOf_mul_mem (u : Aˣ) : volume {x : A | u.val * x ∈ integers} =
  (P.modulus u)⁻¹ := by sorry

theorem exists_ideal_cardQuot_eq (c : Aˣ) (hc_mem : ↑c ∈ P.integers) :
    ∃ I : Ideal P.integers,
      I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧
      I.cardQuot = (P.modulus c)⁻¹ := by sorry

lemma skewMeasure_setOf_mul_mem (u : Aˣ) (h : star u.val = u) :
    P.skewMeasure {b : skewAdjoint A | u * b.val ∈ integers} = (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ := by sorry

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in

theorem isOpen_isCompact_volume_intVectors :
    let L : Set (ι → A) := intVectors P.integers ι
    IsOpen L ∧ IsCompact L ∧ volume L = 1 := by sorry

theorem modulus_le_volume {u : Aˣ} {S : Set A} (h_mul_mem : ∀ r ∈ P.integers, u * r ∈ S) :
    P.modulus u ≤ volume S := by sorry

theorem modulus_le_one (u : Aˣ) (hu_mem : u.val ∈ integers) : P.modulus u ≤ 1 := by sorry

theorem unitaryLevel_open_compact {J : Matrix ι ι A} :
    (∀ {g : Aˣ}, (unitaryLevel integers g J).IsOpen) ∧ IsCompact
      (unitaryLevel integers 1 J : Set (U J)) := by sorry

theorem modulus_det_eq_one {V : GL ι A} (hV : V ∈ intGL ι P.integers) : modulus V.val.det = 1 := by sorry

theorem exists_content {p : ι → A} {i : ι} (h_unit : IsUnit (p i)) :
    ∃ t : Aˣ, ∃ r ∈ intVectors integers ι,
      r ⬝ᵥ p = t ∧
      ∀ c : A, (∀ j : ι, c * p j ∈ integers) ↔ t * c ∈ integers := by sorry

noncomputable def contentIndex (i : ι) (p : ι → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (p i), volume {c : A | ∀ j : ι, c * p j ∈ integers}

omit [DecidableEq ι] in

@[fun_prop]
theorem measurable_contentIndex {i : ι} : Measurable (P.contentIndex i) := by sorry

theorem lintegral_contentIndex_pow_le {s μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2) {n : Type*}
    {k d : ℕ} [Fintype n] (σ : n ⊕ κ ≃ ι) (i : κ) {V : GL ι A} (β : Aˣ) (hV : V ∈ intGL ι integers)
    (hd : card n + k = d ∧ card κ = s + k ∧ μ ≤ k) :
    ∫⁻ w : ι → A in {w : ι → A | ∀ j : ι, β.val * w j ∈ integers},
        contentIndex i (fun j : κ ↦ (V.valᴴ *ᵥ w) (σ (inr j))) ^ s ≤
      idealZeta P.integers μ * (P.modulus β)⁻¹ ^ d := by sorry

end IntegralPlace

end Local

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

noncomputable def topEichlerMatrix (T : 𝔰.Form A) (u e : 𝔰.BesselIndex → A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  let l : 𝔰.BesselIndex := 𝔰.besselFrame 𝔰.top
  let z : 𝔰.BesselIndex → A := Pi.single l 1
  let h (x y : 𝔰.BesselIndex → A) : A := star x ⬝ᵥ T.splitGram *ᵥ y
  1 + inverse (e l) • (vecMulVec (e l • u) (star (e - z) ᵥ* T.splitGram) -
    vecMulVec (e - z + (h (e - z) e - P.element * (h e e - h z z)) • u) (star u ᵥ* T.splitGram))

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

lemma gram_topEichlerMatrix {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) (e : 𝔰.BesselIndex → A) :
    (topEichlerMatrix T u e)ᴴ * T.splitGram * topEichlerMatrix T u e = T.splitGram := by sorry

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

noncomputable def topEichler (e : 𝔰.BesselIndex → A) : T.G :=
  U.of IsHermitianUnit.isUnit (topEichlerMatrix T u e) (gram_topEichlerMatrix hu_dual hu_last e)

lemma coe_topEichler : (topEichler hu_dual hu_last e).val.val = topEichlerMatrix T u e := by sorry

lemma topEichler_mem_floorGroup (he : ∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) :
    topEichler hu_dual hu_last e ∈ T.floorGroup 𝔰.ϱ := by sorry

lemma orbitPoint_topEichler (h_norm : star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z)
    (h_unit : IsUnit (e (𝔰.besselFrame 𝔰.top))) :
    orbitPoint 𝔰.top (topEichler hu_dual hu_last e) = e := by sorry

lemma topEichler_single : topEichler hu_dual hu_last (Pi.single (𝔰.besselFrame 𝔰.top) 1) = 1 := by sorry

lemma measurable_topEichler : Measurable (topEichler hu_dual hu_last) := by sorry

lemma continuousAt_topEichler (h_inv : ContinuousAt inverse (e (𝔰.besselFrame 𝔰.top))) :
    ContinuousAt (topEichler hu_dual hu_last) e := by sorry

end Eichler

def intUnits : Set A := {u ∈ P.integers | ∃ v : Aˣ, v⁻¹.val ∈ integers ∧ v = u}

omit [IsHermitianUnit T.splitGram] in
lemma measurableSet_unitaryLevel {g : Aˣ} :
    MeasurableSet (unitaryLevel integers g T.splitGram : Set T.G) := by sorry

omit [IsHermitianUnit T.splitGram] in

lemma measurableSet_exists_mul_mem_level {g : Aˣ} {c : T.G} {S : Subgroup T.G} :
    MeasurableSet {y : T.G | ∃ n ∈ S, n * (y * c) ∈ unitaryLevel integers g T.splitGram} := by sorry

theorem ascConv_mconv_unfolding {g : Aˣ} {c : T.G} {θ : Measure T.G} [SFinite θ] {j : ℕ} :
    (ascConv heisenbergMeasure j ∗ₘ θ) {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel integers g T.splitGram)) *
        θ {y : T.G | ∃ u ∈ unipotentBelow j, u * (y *
          c) ∈ unitaryLevel integers g T.splitGram} := by sorry

end IntegralPlace

section Inversion

open Filter Topology NNReal
variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]
  {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

lemma IntegralPlace.psi_skew_eq_one_iff {u : Aˣ} (hu : star u.1 = u) {y : A} (hy : star y = y)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) :
    (∀ b : skewAdjoint A, u * b.1 ∈ O → P.ψ (P.element * b * y) = 1) ↔
      u⁻¹.1 * (P.skewUnit * y) ∈ O := by sorry

lemma IntegralPlace.setIntegral_eq_slab (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (h_supp : HasCompactSupport f) {u : Aˣ}
    (hu : star u.1 = u) {α : A} (hα : star α = α) :
    ∫ b : skewAdjoint A in {b : skewAdjoint A | u * b.1 ∈ O},
        ∫ x : κ → A, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂volume ∂P.skewMeasure =
      (P.skewMeasure {b : skewAdjoint A | u * b.1 ∈ O} *
        ∫⁻ x : κ → A in {x : κ → A | u⁻¹.1 * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O},
          f x).toReal := by sorry

lemma Place.IsDisintegration.setLIntegral_slab (h : P.IsDisintegration volume J l)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (c : A) (t : skewAdjoint A) :
    ∫⁻ x : κ → A in {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t)) ∈ O},
      f x =
      ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | c * b.1 ∈ O},
        ∫⁻ x : κ → A, f x ∂l (b + t) ∂P.skewMeasure := by sorry

lemma IntegralPlace.tendsto_average_skew {g : skewAdjoint A → ℝ≥0∞} (hg : Continuous g)
    (t : skewAdjoint A) :
    Tendsto (fun y : Aˣ ↦ P.skewMeasure {b : skewAdjoint A | (y * star y).1 * b.1 ∈ O} *
        ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O},
          g (b + t) ∂P.skewMeasure)
      (comap Units.val (𝓝 0)) (𝓝 (g t)) := by sorry

theorem IntegralPlace.integral_skewMeasure_eq_toReal_lintegral (h : P.IsDisintegration volume J l)
    (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))) P.skewMeasure) :
    ∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
      ∂volume ∂P.skewMeasure = (∫⁻ x : κ → A, f x ∂l t).toReal := by sorry

lemma IntegralPlace.enorm_localDensity_le (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A) :
    ‖∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
      ∂volume ∂P.skewMeasure‖ₑ ≤ ∫⁻ x : κ → A, f x ∂l t := by sorry

end Inversion

lemma integral_eq_mul_of_section {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableAdd₂ X] [MeasurableNeg X]
    [MeasurableAdd₂ Y] [MeasurableNeg Y] {μ : Measure X} (ν : Measure Y) [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {ι : Y → X} {p : X → Y}
    (hι : Measurable ι) (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x)
    {K : Set Y} (hK : MeasurableSet K) (K_one : ν K = 1) {f c : X → ℂ} {a : Y → ℂ}
    (hf : ∀ (y : Y) (x : X), p x ∈ K → f (ι y + x) = c x * a (y + p x)) :
    ∫ x : X, f x ∂μ = (∫ x : X in p ⁻¹' K, c x ∂μ) * ∫ y : Y, a y ∂ν := by sorry

end New.Floors
