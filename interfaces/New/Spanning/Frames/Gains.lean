import New.Spanning.Frames.OneFrame

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

theorem Gauge.sq_lintegral_le_mul_lintegral (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {f B B' : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hB : (partialUnitriangularGroup j).FixesLeft B ∧ ∀ g : T.G, ¬F.IsNear j g → B g = 0)
    (hB' : (partialUnitriangularGroup j).FixesLeft B' ∧ ∀ g : T.G, ¬F.IsNear j g → B' g = 0)
    (hB_meas : Measurable B) (hB'_meas : Measurable B')
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * (B g / F.depthWeight j g x) *
      (B' ((weylElem j p)⁻¹ * g) / F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤
      K * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
        (∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 j) *
        ∫⁻ g : T.G, B' g ∂descConv F.floorMeasure 0 j := by sorry

theorem Gauge.sq_lintegral_le_weightedSquareProduct (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure]
    {f : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * Γ.floorsConst *
      (F.weightedSquareSum (frameCorrelation W 1) x j g / F.depthWeight j g x) *
      (F.weightedSquareSum (frameCorrelation W (weylRatio j p q)) x j ((weylElem j p)⁻¹ * g) /
        F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤ K * Γ.weightedSquareProduct j p q W x := by sorry

def PlaceData.deepModulus (F : PlaceData ι T m) (x : T.G) (D : ℝ≥0∞) (k : T.G → T.G → ℂ)
    (a : Fin 𝔰.ϱ) :
    T.G → ℝ≥0∞ :=
  {y : T.G | D ≤ F.depth a y x}.indicator fun y : T.G ↦ ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ

@[fun_prop]
lemma PlaceData.IsPairingKernel.measurable_deepModulus {k : T.G → T.G → ℂ} {d : T.G}
    (hK : F.IsPairingKernel j k d) (D : ℝ≥0∞) (a : Fin 𝔰.ϱ) :
    Measurable (F.deepModulus x D k a) := by sorry

theorem PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus {k : T.G → T.G → ℂ} {d g : T.G}
    {D : ℝ≥0∞} {l : ℕ} (hK : F.IsPairingKernel j k d)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
      ∫⁻ σ : T.G, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) := by sorry

lemma Gauge.lintegral_deepModulus_sq_le {x : T.G} (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G}
    {l : ℕ} {a : Fin 𝔰.ϱ} (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions) (hla : l ≤ a)
    (ε : ℝ≥0∞) (g : T.G) :
    (∫⁻ σ : T.G, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2 ≤
      ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
        (F.weightedSquareSum k x l g / F.depthWeight l g x) := by sorry

theorem Gauge.pivotL1Norm_sq_le_of_deep {k : T.G → T.G → ℂ} {d g : T.G} {ε : ℝ≥0∞} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ ε⁻¹ ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ^ 2 ≤ ε ^ F.volumeExponent * Γ.floorsConst *
      (F.weightedSquareSum k x l g / F.depthWeight l g x) := by sorry

theorem Gauge.formMajorant_sq_le_of_floorMassLe (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) :
    F.formMajorant j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x := by sorry

theorem Gauge.formMajorant_sq_le_of_hasDeepVector (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V) (h_deep : F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by sorry

theorem Gauge.formMajorant_sq_le (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_deep : σ < 1 → F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by sorry

lemma PlaceData.formMajorant_zero_eq :
    F.formMajorant 0 1 1 W x = F.pivotL1Norm 0 (frameCorrelation W 1) 1 x ^ 2 := by sorry

theorem Gauge.formMajorant_zero_sq_le_of_hasDeepVector (hk : F.IsCut W) (hx : x ∈ F.positions)
    {σ : ℝ≥0∞} (h_deep : F.HasDeepVector 0 1 1 W x σ⁻¹) :
    F.formMajorant 0 1 1 W x ^ 2 ≤ (σ ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 W
      x := by sorry

theorem Gauge.formIntegrandL1Norm_sq_le_of_char (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {η : A}
    (hφ : ∀ z ∈ Γ.ofSize (200 * 𝔰.n ^ 2), ψ (η * z) = ψ (ξ * z)) :
    F.formIntegrandL1Norm j p q W x
        (fun y : T.G ↦ ψ (η * (T.frameGram y).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by sorry

lemma Gauge.sub_one_mulVec_eStar_mem_vecsOfSize {a : Fin 𝔰.ϱ} {s : ℕ} {t₀ t n₀ n g : T.G}
    (ht₀ : t₀ ∈ floorGroup (a + 1)) (ht : t ∈ floorGroup (a + 1))
    (h_size₀ : Γ.HasMatrixSize s (t₀ * n₀ * g).val.val)
      (h_size : Γ.HasMatrixSize s (t * n * g).val.val) :
    ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1 ∈
      Γ.vecsOfSize (2 * s + 6) := by sorry

lemma Gauge.lintegral_heisenbergMeasure_le_of_heads (hk : F.IsCut W) {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ)
    (hp : Γ.IsHead (i + 1) p) (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val))
    (g y : T.G) {Φ : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hΦ : ∀ n ∈ floorUnipotent i, Φ n ≠ 0 → F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧
      Φ n ≤ C * ‖F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q))
        (n * g) (n * y)‖ₑ ^ 2) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure i ≤
      C * ((P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ *
        Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (i + 1)) := by sorry

lemma PlaceData.invDepthWeight_weylElem_of_isNear_succ {i : ℕ} {g : T.G}
    (h_near : F.IsNear (i + 1) g) :
    F.invDepthWeight i x (weylElem i p * ((weylElem (i + 1) p)⁻¹ * g)) =
      (F.depthWeight i g x)⁻¹ := by sorry

lemma Gauge.lintegral_indicator_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ B u : T.G → ℝ≥0∞} {C : ℝ≥0∞} (hφ_meas : Measurable φ) (hB_meas : Measurable B)
    (hφ : (floorGroup (i + 1)).FixesLeft φ)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        C * (B g / F.depthWeight (i + 1) g x))
    (hu : u = {g : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * g)}.indicator fun g : T.G ↦
      F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g) * φ g ^ 2) :
    ∫⁻ g : T.G, u ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) ≤
      C * ((∏ a ∈ range i, F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1)) := by sorry

theorem Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ₁ φ₂ B : T.G → ℝ≥0∞} {K : ℝ≥0∞} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hB_meas : Measurable B)
    (hφ₁ : ((partialUnitriangularGroup (i + 1)).FixesLeft
        fun g : T.G ↦ F.depthWeight i g x * φ₁ g ^ 2) ∧
      ∀ g : T.G, ¬F.IsNear (i + 1) g → F.depthWeight i g x * φ₁ g ^ 2 = 0)
    (hφ₂ : (floorGroup (i + 1)).FixesLeft φ₂ ∧ ∀ g : T.G, ¬F.IsNear (i + 1) g → φ₂ g = 0)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ₂ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        K * F.floorModulus i (p i)⁻¹ * Γ.floorsConst * (B g / F.depthWeight (i + 1) g x)) :
    (∫⁻ g : T.G, φ₁ g * φ₂ ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)) ^ 2 ≤
      K * (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
        (∫⁻ g : T.G, F.depthWeight i g x * φ₁ g ^ 2 ∂descConv F.floorMeasure 0 (i + 1)) *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1) := by sorry

lemma Gauge.partialCorrelation_mul_eq_integral_sectionPoint (Γ : Gauge F) (hk : F.IsCut W)
    {i : Fin 𝔰.ϱ} (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) {n : T.G}
    (hn : n ∈ floorUnipotent i) (g g' : T.G) :
    F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (n * g) (n * g') =
      ∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
          T.splitGram *ᵥ orbitPoint i.succ σ) *
        F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
          (σ * g')
          ∂F.floorMeasure (i + 1) := by sorry

lemma Gauge.lintegral_section_le (hk : F.IsCut W) {i : Fin 𝔰.ϱ} (hp : Γ.IsHead (i + 1) p)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) (g g' : T.G) :
    ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))},
        ‖∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
            T.splitGram *ᵥ orbitPoint i.succ σ) *
          F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
            (σ * g')
            ∂F.floorMeasure (i + 1)‖ₑ ^ 2 ∂heisenbergMeasure i ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ * Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * g')‖ₑ ^ 2 ∂F.floorMeasure (i + 1) := by sorry

theorem Gauge.formIntegrandL1Norm_sq_le_of_heads (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : j = i + 1)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    F.formIntegrandL1Norm j p q W x 1 ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by sorry

end New.Floors

end
