import New.Spanning.Frames.QuadricPlancherel

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

lemma IsShortFrom.isStable {l : ℕ} {g' : T.G} {ω : 𝔰.BesselIndex → A} (h : F.IsShortFrom g g' ω)
    (h_orth : IsOrthogonalBelow l ω) : F.IsStable l g g' ω := by sorry

lemma isOpen_setOf_mem_stableProducts : IsOpen
  {((x, y), c) : (T.G × T.G) × A | c ∈ F.stableProducts a x y} := by sorry

lemma stableProducts_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.stableProducts a (ξ * x) y = F.stableProducts a x y := by sorry

lemma stableProducts_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.stableProducts a x (x⁻¹ * (ν * y)) = F.stableProducts a x (x⁻¹ * y) := by sorry

@[simp]
lemma volume_stableProducts_ne_zero_ne_top :
    volume (F.stableProducts a x y) ≠ 0 ∧ volume (F.stableProducts a x y) ≠ ∞ := by sorry

lemma depth_ne_zero : F.depth a x y ≠ 0 := by sorry

lemma depth_ne_top : F.depth a x y ≠ ∞ := by sorry

lemma depth_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.depth a (ξ * x) y = F.depth a x y := by sorry

lemma depth_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.depth a x (x⁻¹ * (ν * y)) = F.depth a x (x⁻¹ * y) := by sorry

lemma le_depth_iff {D : ℝ≥0∞} : D ≤ F.depth a x y ↔ volume (F.stableProducts a x y) ≤ D⁻¹ := by sorry

@[fun_prop] lemma measurable_depth : Measurable ↿(F.depth a) := by sorry

open U in

lemma IsCommonBound.depth_le {v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A}
    {φ : (F.FreeIndex → A) → ℝ≥0∞} {Λ : ℝ≥0∞} {S : Size T}
    (hφ : F.IsCommonBound S Λ (F.commonVectors g x v) φ)
    (h_orth : ∀ w ∈ F.commonVectors g x v,
      IsOrthogonalBelow a (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A)) :
    F.depth a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) := by sorry

lemma depthWeight_succ :
    F.depthWeight (a + 1) x y = F.depthWeight a x y * (F.depth a x y)⁻¹ ^ F.volumeExponent := by sorry

@[simp] lemma depthWeight_ne_zero_and_ne_top :
    F.depthWeight j x y ≠ 0 ∧ F.depthWeight j x y ≠ ∞ := by sorry

lemma depthWeight_div_succ :
    F.depthWeight a x y / F.depthWeight (a + 1) x y = F.depth a x y ^ F.volumeExponent := by sorry

@[simp] lemma depthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by sorry

@[simp]
lemma invDepthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.invDepthWeight j x (ξ * g) = F.invDepthWeight j x g := by sorry

end PlaceData

@[fun_prop] lemma measurable_depthWeight : Measurable ↿(F.depthWeight j) := by sorry

@[fun_prop]
lemma PlaceData.measurable_invDepthWeight : Measurable (F.invDepthWeight j x) := by sorry

end New.Floors

namespace New.Floors.Gauge

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x : T.G} (a : Fin 𝔰.ϱ) {p : ℕ → Aˣ}

lemma isOrthogonalBelow_orthonormalPart_mulVec {l : ℕ} (w : F.FreeIndex → A) :
    IsOrthogonalBelow l (F.orthonormalPart *ᵥ w) := by sorry

lemma floorMassLe_depth_pow (hx : x ∈ F.positions) :
    F.FloorMassLe a (Γ.loss ^ (10 ^ 4 * 𝔰.n)) fun g : T.G ↦ F.depth a g x ^ F.volumeExponent := by sorry

noncomputable abbrev floorsConst : ℝ≥0∞ := Γ.loss ^ (10 ^ 6 * 𝔰.n ^ 3)

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

lemma mulVec_apply_inl_of_mem_floorGroup {l : ℕ} {g : T.G} {c : Fin 𝔰.ϱ} (hg : g ∈ floorGroup l)
    (hc : c < l) (v : 𝔰.BesselIndex → A) :
    (g *ᵥ v : 𝔰.BesselIndex → A) (Sum.inl c) = v (Sum.inl c) := by sorry

lemma lintegral_depth_pow_section_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, {z : T.G | F.IsNear (a + 1) z}.indicator
        (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by sorry

lemma lintegral_invDepthWeight_succ_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (n * ν * y)) ∂heisenbergMeasure a ≤
      F.invDepthWeight a x (weylElem a p * (ν * y)) *
        (F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n))) := by sorry

lemma lintegral_invDepthWeight_le {g : T.G} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, F.invDepthWeight j x (weylElem j p * (ν * g)) ∂ascConv heisenbergMeasure j ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst := by sorry

lemma lintegral_mul_invDepthWeight_le {b : ℕ} {Φ : T.G → ℝ≥0∞} {ρ : Measure T.G} [SFinite ρ]
    (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hx : x ∈ F.positions) (hjb : j ≤ b)
    (hΦ : (partialUnitriangularGroup b).FixesLeft Φ ∧ ∀ g : T.G, ¬F.IsNear b g → Φ g = 0)
    (hΦ_meas : Measurable Φ) :
    ∫⁻ g : T.G, Φ g * F.invDepthWeight j x (weylElem j p * g) ∂ascConv heisenbergMeasure j ∗ₘ ρ ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst * ∫⁻ g : T.G, Φ g ∂ρ := by sorry

noncomputable abbrev floorConst (l : ℕ) : ℝ≥0∞ :=
  F.floorModulus l * P.kernelBound ^ Fintype.card F.FreeIndex * Γ.loss ^ (4900 * 𝔰.n)

lemma form_sub_form_heisenbergElem_inv_mulVec {ζ ζ' o : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a ζ ζ') (ho : IsOrthogonalBelow (a + 1) o)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
    star ζ ⬝ᵥ T.splitGram *ᵥ o -
        star ((P.heisenbergElem (T := T) a t)⁻¹.val.val *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star (ζ (eStar a)) * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ o := by sorry

def closeBelow (l : ℕ) (g : T.G) : Set T.G :=
  {z : T.G | ∃ ν ∈ unipotentBelow l, g⁻¹ * (ν * z) ∈ Γ.positionsOfSize}

lemma hasMatrixSize_mul_inv_sub_one {g x y : T.G} (hg : g ∈ F.boxSet) (hx : x ∈ Γ.positionsOfSize)
    (hy : y ∈ Γ.positionsOfSize) :
    Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((g * x * (g * y)⁻¹).val.val - 1)) := by sorry

lemma exists_lift_of_mem_closeBelow {g y n : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) (hn : n ∈ floorUnipotent a)
    (h_close : n * y ∈ Γ.closeBelow a g) :
    ∃ v : 𝔰.BesselIndex → A, CongrBelow a ((n⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
      F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] P
  [IsHermitianUnit T.splitGram] in

lemma form_inv_mulVec_inv_mulVec_cancel (g n y : T.G) (ζ o : 𝔰.BesselIndex → A) :
    star ((g * (g⁻¹ * (n * y)))⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ (g * (g⁻¹ * y))⁻¹.val.val *ᵥ o =
      star (n⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ o := by sorry

lemma star_smul_orthonormalPart_dotProduct (c : A) (ω : 𝔰.BesselIndex → A) (u : F.FreeIndex → A) :
    star (c • F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • ω) ⬝ᵥ u =
      F.levelUnit⁻¹.val * (star c * star ω ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ u) := by sorry

lemma lintegral_heisenbergMeasure_inv_depth_le {g y : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) :
    ∫⁻ n : T.G, (Γ.closeBelow a g).indicator
        (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n) := by sorry

lemma lintegral_depthWeight_succ_le {g : T.G} {C : ℝ≥0∞} (hg : g ∈ F.boxSet) (hC_ne : C ≠ ∞)
    (hC : ∀ y : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight a g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure a ≤ C) (y : T.G) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure (a + 1) ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by sorry

lemma lintegral_depthWeight_le (hj : j ≤ 𝔰.ϱ) (g y : T.G) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure j ≤ ∏ l ∈ Finset.range j, Γ.floorConst l := by sorry

end New.Floors.Gauge

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

namespace Gauge

lemma exists_hasMatrixSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hg : F.IsNear j g)
    (h_near : F.IsNear j ((weylElem j p)⁻¹ * g)) :
    ∃ σ ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (σ * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).val.val := by sorry

lemma hasShortDual_of_mem_stableProducts {c : Aˣ} (hc : ↑c ∈ F.stableProducts a x y)
    (hc_size : ↑c⁻¹ ∈ Γ.ofSize 1) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by sorry

lemma gaugesDifferLe_last_quotient_of_close {u v : T.G} (hu : u ∈ T.besselU) (hv : v ∈ T.besselU)
    (_hx : u * x ∈ F.boxSet) (hy : v * y ∈ F.boxSet)
    (h_close : Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) :
    Γ.GaugesDifferLe F.levelUnit x y 𝔰.ϱ 9 := by sorry

lemma hasMatrixSize_sub_one_of_forall_stableProducts
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by sorry

seal Finset.sum in

lemma exists_unit_mem_stableProducts_of_isHead {q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (hM : ↑F.levelUnit⁻¹ ∈ Γ.ofSize 1) (hx : F.IsNear j x)
    (hy : F.IsNear j (x * y)) (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y))) (ha : a < j) :
    ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize (10 * 𝔰.n) := by sorry

lemma hasMatrixSize_sub_one_of_stableProducts {q : ℕ → Aˣ} (S : Gauge F) (hj : j ≤ 𝔰.ϱ)
    (hp : S.IsHead j p) (hq : S.IsHead j q) (hM : j ≠ 0 → ↑F.levelUnit⁻¹ ∈ S.ofSize 1)
    (hS : j ≠ 0 → S.ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1)
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, j ≤ a.val →
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by sorry

end Gauge

end New.Floors
