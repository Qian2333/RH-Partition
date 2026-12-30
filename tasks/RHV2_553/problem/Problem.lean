import New.Spanning.Frames.BesselVector

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Set ENNReal SemilocalField FloorGroups InnerProductSpace
  ComplexOrder Function PlaceData Filter Finset

lemma sum_sum_mul_integral {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    (R : Matrix j j ℂ) {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ) :
    ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ =
      ∫ x : X, ∑ a : j, ∑ b : j, R a b * f a b x ∂μ := by sorry

lemma sum_sum_mul_integral_nonneg {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    {R : Matrix j j ℂ} {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
    (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ := by sorry

lemma lintegral_ofReal_re_sum_sum_mul {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    {R : Matrix j j ℂ} {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
    (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x) :
    ∫⁻ x : X, ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * f a b x).re ∂μ =
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ).re := by sorry

lemma eventually_forall_apply_add_smul_eq {A n : Type} [SemilocalField A] [Fintype n]
    {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L) {φ : (n → A) → ℂ}
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∀ᶠ b : A in nhds 0, ∀ z ∈ C ×ˢ L,
      z.1 ∈ Q → z.1 + b • z.2 ∈ Q → φ (z.1 + b • z.2) = φ z.1 := by sorry

lemma exists_unit_forall_apply_eq_of_inv_smul_sub_mem {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L)
    {φ : (n → A) → ℂ} (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ u : Aˣ, ∀ x ∈ Q, ∀ y ∈ C ∩ Q, u⁻¹ • (x - y) ∈ L → φ x = φ y := by sorry

theorem exists_step_function_extension {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] [DecidableEq n] {G : Subgroup (GL n A)} {H : Subgroup G}
    (hH : H ≤ (intGL n P.integers).subgroupOf G) {Q C : Set (n → A)} (hC : IsCompact C)
    {φ : (n → A) → ℂ} (h_supp : ∀ x : n → A, φ x ≠ 0 → x ∈ C ∩ Q)
    (h_inv : ∀ k ∈ H, ∀ x : n → A, φ x ≠ 0 → φ ((k : GL n A).val *ᵥ x) = φ x)
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ Φ : (n → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : n → A in nhds 0, ∀ x : n → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ H, ∀ x : n → A, Φ ((k : GL n A).val *ᵥ x) = Φ x) ∧
      ∀ x ∈ Q, Φ x = φ x := by sorry

lemma besselOrbitalIntegral_apply {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) (i j : I) :
    besselOrbitalIntegral μ W γ (i, j) = ∫ y : G, W y i * starRingEnd ℂ (W (γ⁻¹ * y) j) ∂μ := by sorry

lemma besselOrbitalIntegral_congr {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    {W : G → EuclideanSpace ℂ I} {γ γ' : G}
    (h_eq : ∀ y : G, W y ≠ 0 → W (γ⁻¹ * y) = W (γ'⁻¹ * y)) :
    besselOrbitalIntegral μ W γ = besselOrbitalIntegral μ W γ' := by sorry

lemma exists_ne_zero_of_besselOrbitalIntegral_ne_zero {G I : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} {W : G → EuclideanSpace ℂ I} {γ : G} (h_ne : besselOrbitalIntegral μ W γ ≠ 0) :
    ∃ y : G, W y ≠ 0 ∧ W (γ⁻¹ * y) ≠ 0 := by sorry

lemma IntegralPlace.modulus_eq_of_inv_mul_mem_units {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] {a b : Aˣ} (hab : a⁻¹ * b ∈ (O : Subring A).units) :
    P.modulus b = P.modulus a := by sorry

section Correlation

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

def PlaceData.scaledOrbitalIntegral (l : T.G) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) :=
  (F.headDensity 𝔰.ϱ p 1).toReal •
    besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹)

lemma PlaceData.besselVector_apply (x : T.G) (c : Z.Cosets) :
    Z.besselVector x c = P.extendedBesselChar F.levelUnit (x * (c.out : T.G)⁻¹) := by sorry

lemma PlaceData.besselVector_mul_left {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) (x : T.G) :
    Z.besselVector (k * x) = Z.besselVector x := by sorry

lemma PlaceData.besselVector_mul_right (x : T.G) {k : T.G} (hk : k ∈ F.congruenceSubgroup) :
    Z.besselVector (x * k) = Z.besselVector x := by sorry

@[fun_prop] lemma PlaceData.continuous_besselVector : Continuous Z.besselVector := by sorry

def PlaceData.unfoldedPairing (l : T.G) (y : T.G × T.G) : ℂ :=
  ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ *
    ⟪Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y.2),
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y.1)⟫_ℂ

@[fun_prop] lemma PlaceData.continuous_unfoldedPairing :
    Continuous fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2 := by sorry

omit [IntegralPlace A] [IsHermitianUnit T.splitGram] in

lemma frameGram_top_eq_of_mem_besselH {g k : T.G} (hg : g ∈ T.besselH) (hk : k ∈ T.besselH)
    (x : T.G) :
    T.frameGram (g * x * k : T.G) 𝔰.top 𝔰.top = T.frameGram x 𝔰.top 𝔰.top := by sorry

lemma inv_weylElem_mul_inv_mul {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {s : T.G} (hs : s ∈ T.floorGroup 𝔰.ϱ) (a x : T.G)
    (r : ℕ → Aˣ) :
    (weylElem 𝔰.ϱ r * (a * s⁻¹)⁻¹)⁻¹ * (s * x) = a * (weylElem 𝔰.ϱ r)⁻¹ * x := by sorry

namespace IntegralPlace.IsLargeLatticeData

lemma exists_gauge_isHead {F : PlaceData ι T (m + 1)} (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ Γ : Gauge F,
      (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := by sorry

lemma eventually_scaledOrbitalIntegral_mul_eq_self {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), z.2 ∈ T.floorGroup 𝔰.ϱ →
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z z.1 (l * z.2) = scaledOrbitalIntegral Z p
        l := by sorry

lemma exists_isCompact_scaledOrbitalIntegral_support {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧ ∀ l ∈ T.floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C := by sorry

lemma inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ = (F.headDensity 𝔰.ϱ p q).toReal *
      ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by sorry

lemma hasMatrixSize_of_unfoldedPairing_ne_zero {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {p q : ℕ → Aˣ} [h : P.IsLargeLatticeData F] {Γ : Gauge F} (hp : Γ.IsHead 𝔰.ϱ p)
      (hq : Γ.IsHead 𝔰.ϱ q)
    {l y₁ y₂ : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) (h_ne : unfoldedPairing Z p q l (y₁, y₂) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₁ : GL 𝔰.BesselIndex A).val ∧
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₂ : GL 𝔰.BesselIndex A).val := by sorry

lemma exists_lintegral_enorm_unfoldedPairing_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] (i : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ l y₁ y₂ : T.G,
      ∫⁻ k : T.G, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i ≤
        ‖⟪Z.besselVector y₁, Z.besselVector y₂⟫_ℂ‖ₑ * C := by sorry

lemma integrable_unfoldedPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {i : ℕ} (hi : 𝔰.ϱ ≤ i) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q (z.1 * l) z.2)
      ((F.quotientMeasureFrom i).prod (F.groupMeasure.prod F.groupMeasure)) := by sorry

lemma integrable_inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun k : T.G ↦ ⟪scaledOrbitalIntegral Z p (k * l),
      scaledOrbitalIntegral Z q (k * l)⟫_ℂ) F.measureH := by sorry

lemma _root_.New.Floors.PlaceData.unfoldedPairing_mul_inv {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {a s : T.G} (ha : a ∈ T.floorGroup 𝔰.ϱ)
    (hs : s ∈ T.floorGroup 𝔰.ϱ) (x y : T.G) :
    unfoldedPairing Z p q (a * s⁻¹) (s * y, s * y * x) =
      ⟪Z.besselVector (s * y), Z.besselVector (s * y * x)⟫_ℂ *
        ⟪Z.besselVector (weylRatio 𝔰.ϱ p q * (a * (weylElem 𝔰.ϱ p)⁻¹ * y) * x),
          Z.besselVector (a * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by sorry

lemma identDistrib_unfoldedPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {φ : T.G → ℂ} (hφ : Measurable φ)
    (hφ_inv : ∀ g ∈ T.besselH, ∀ k ∈ T.besselH, ∀ x : T.G, φ (g * x * k) = φ x) :
    let W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
    let Φ : T.G × T.G × T.G → ℂ :=
      fun z : T.G × T.G × T.G ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
    let Ψ : T.G × T.G × T.G × T.G × T.G × T.G → ℂ := fun (k, τ, g, σ, x, y) ↦
      let z : T.G := k * τ * (weylElem 𝔰.ϱ p)⁻¹ * y
      φ (σ * τ⁻¹) * ⟪W (g * σ * y), W (g * σ * y * x)⟫_ℂ * ⟪W (weylRatio 𝔰.ϱ p q * z * x), W z⟫_ℂ
    ProbabilityTheory.IdentDistrib Φ Ψ
      ((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure))
      (F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod (F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod
        (F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)))))) := by sorry

lemma _root_.New.Floors.integral_prod_prod_prod_prod_symm {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ₁ μ₂ μ₃ μ₄ : Measure X} {ν : Measure Y} [SFinite μ₁] [SFinite μ₂]
    [SFinite μ₃] [SFinite μ₄] [SFinite ν] {f : X × X × X × X × Y → ℂ}
    (hf : Integrable f (μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod ν))))) :
    ∫ z : X × X × X × X × Y, f z ∂μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod ν))) =
      ∫ y : Y, ∫ x₄ : X, ∫ x₃ : X, ∫ x₂ : X, ∫ x₁ : X, f (x₁, x₂, x₃, x₄, y)
        ∂μ₁ ∂μ₂ ∂μ₃ ∂μ₄ ∂ν := by sorry

lemma floorForm_top_eq_integral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] (ξ : A) :
    let φ (x : T.G) : ℂ := P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)
    let f (l : T.G) : ℂ := φ l⁻¹ * ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ
    Integrable f (F.partialGroupMeasure 𝔰.ϱ 2) ∧
      F.floorForm 𝔰.ϱ p q Z.besselVector φ = ∫ l : T.G, f l ∂F.partialGroupMeasure 𝔰.ϱ 2 := by sorry

end IntegralPlace.IsLargeLatticeData

end Correlation

end New.Floors

end
