import Lib.DiscreteSeries.Bessel.FrameFibre
import Lib.DiscreteSeries.Bruhat.ComplexPlace
import New.Spanning.Bessel.GramSection

noncomputable section

namespace New.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Complex Fin Fintype Norms.L2Operator
  Floors.FloorGroups

variable {𝔰 : Shape}

theorem lintegral_fixerHaar {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ∫⁻ u : besselU0, φ (u.val * embedH h) ∂𝔰.besselHaar₀ := by sorry

theorem lintegral_fixerHaar_eq_unipotentOf {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ q : 𝔰.UnipotentParams, ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), φ (unipotentOf q * embedH h) := by sorry

theorem lintegral_fixerHaar_eq_inv {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ∫⁻ u : besselU0, φ (u.val * embedH h)⁻¹ ∂𝔰.besselHaar₀ := by sorry

theorem re_hermOfReal_apply_self {n : Type} [DecidableEq n] (t : Matrix n n ℝ) (a : n) :
    (hermOfReal t a a).re = t a a := by sorry

theorem submatrix_hermOfReal {m n : Type} [DecidableEq m] [DecidableEq n] (t : Matrix n n ℝ)
    {f : m → n} (hf : f.Injective) :
    (hermOfReal t).submatrix f f = hermOfReal (t.submatrix f f) := by sorry

def splitLast (j : ℕ) : Fin j ⊕ Unit ≃ Fin (j + 1) :=
  (Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm

@[simp]
theorem joinCol_castSucc {l : Type} [Fintype l] [DecidableEq l] {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) (b : Fin j) :
    joinCol (splitLast j) p i b.castSucc = p.1 i b := by sorry

@[simp]
theorem joinCol_last {l : Type} [Fintype l] [DecidableEq l] {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) : joinCol (splitLast j) p i (last j) = p.2 i := by sorry

def dualFrameOfGram (T : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  joinCol (splitLast 𝔰.ϱ)
    (𝔰.dualCols + 𝔰.isotropicCols * ((2⁻¹ : ℂ) • T.submatrix castSucc castSucc),
      -Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ (fun a : Fin 𝔰.ϱ ↦ T a.castSucc 𝔰.top) +
        𝔰.definiteCols *ᵥ √(1 + (T 𝔰.top 𝔰.top).re) • Pi.single 𝔰.k₀ 1)

@[fun_prop]
theorem continuous_dualFrameOfGram : Continuous (dualFrameOfGram (𝔰 := 𝔰)) := by sorry

theorem dualFrameOfGram_apply_inl (T : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T (.inl a) b = (if b = 𝔰.top then 1 else 2⁻¹) * T a.castSucc b := by sorry

theorem dualFrameOfGram_apply_eStar (T : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T (eStar a) b = if b = a.castSucc then 1 else 0 := by sorry

theorem dualFrameOfGram_apply_z (T : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T 𝔰.z b = if b = 𝔰.top then -1 else 0 := by sorry

theorem dualFrameOfGram_apply_indexX₀ (T : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) (i : 𝔰.κ) :
    dualFrameOfGram T (𝔰.indexX₀ i) b =
      if b = 𝔰.top ∧ i = 𝔰.k₀ then (√(1 + (T 𝔰.top 𝔰.top).re) : ℂ) else 0 := by sorry

theorem gram_dualFrameOfGram {T : 𝔰.FrameMatrix} (hT : Tᴴ = T)
    (h_top : 0 ≤ 1 + (T 𝔰.top 𝔰.top).re) : (dualFrameOfGram T)ᴴ * 𝔰.J₁ * dualFrameOfGram T = T := by sorry

def sphereMass (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity k r / 2)) r

theorem sphereMass_of_pos {k : ℕ} {r : ℝ} (hr : 0 < r) :
    sphereMass k r = ENNReal.ofReal (sphereDensity k r / 2) := by sorry

@[fun_prop]
theorem measurable_sphereMass (k : ℕ) : Measurable (sphereMass k) := by sorry

theorem continuousAt_sphereMass {k : ℕ} {r : ℝ} (hr : 0 < r) : ContinuousAt (sphereMass k) r := by sorry

theorem lintegral_neg_single_add_freeCols_mulVec_eq {K : (𝔰.BesselIndex → ℂ) → ℝ≥0∞}
    (hK : Measurable K) (q : 𝔰.UnipotentParams) :
    ∫⁻ v : Fin 𝔰.ϱ ⊕ 𝔰.κ → ℂ, K (-Pi.single 𝔰.z (1 : ℂ) + 𝔰.freeCols *ᵥ v) =
      ∫⁻ p : (Fin 𝔰.ϱ → ℂ) × ℝ, sphereMass 𝔰.k (1 + p.2) * ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        K ((unipotentOf q * embedH h).val.val *ᵥ (-Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ p.1 +
          𝔰.definiteCols *ᵥ √(1 + p.2) • Pi.single 𝔰.k₀ 1)) := by sorry

theorem lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ, K (𝔰.J₁ * 𝔰.frameCols + 𝔰.freeCols * p) =
      ∫⁻ t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ,
        (2 ^ 𝔰.ϱ)⁻¹ * sphereMass 𝔰.k (1 + (hermOfReal t 𝔰.top 𝔰.top).re) *
          ∫⁻ s : 𝔰.G₁, K (s.val.val * dualFrameOfGram (hermOfReal t)) ∂fixerHaar 𝔰 := by sorry

theorem lintegral_eq_dualFrameOfGram_mul {Z : 𝔰.FrameMatrix} (hZ : Z.det ≠ 0)
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ, K (𝔰.J₁ * 𝔰.frameCols * Z + 𝔰.freeCols * p) =
      ∫⁻ t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ,
        ‖Z.det‖ₑ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ *
            sphereMass 𝔰.k (1 + ((Z⁻¹ᴴ * hermOfReal t * Z⁻¹) 𝔰.top 𝔰.top).re) *
          ∫⁻ s : 𝔰.G₁, K (s.val.val * dualFrameOfGram (Z⁻¹ᴴ * hermOfReal t * Z⁻¹) * Z)
            ∂fixerHaar 𝔰 := by sorry

theorem inv_frameGram_inv_apply (Z : 𝔰.FrameMatrix) (a b : Fin (𝔰.ϱ + 1)) :
    (Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) a b =
      -(starRingEnd ℂ (Z⁻¹ 𝔰.top a) * Z⁻¹ 𝔰.top b) := by sorry

theorem one_add_inv_frameGram_inv_top (Z : 𝔰.FrameMatrix) :
    1 + ((Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) 𝔰.top 𝔰.top).re =
      oneSubNormSqInvCorner Z := by sorry

theorem sectionCoeff_conjTranspose_castSucc_apply (Z : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ)
    (b : Fin (𝔰.ϱ + 1)) :
    sectionCoeff Z Zᴴ a.castSucc b =
      (if b = 𝔰.top then 1 else 2⁻¹) * -(starRingEnd ℂ (Z⁻¹ 𝔰.top a.castSucc) * Z⁻¹ 𝔰.top b) := by sorry

theorem sectionCoeff_conjTranspose_top_apply (Z : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) :
    sectionCoeff Z Zᴴ 𝔰.top b = if b = 𝔰.top then -1 else 0 := by sorry

theorem dualFrameOfGram_mul_eq_gramSection_mul {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    dualFrameOfGram (Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) * Z =
      ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *
        𝔰.frameCols := by sorry

def gramSectionMeasure (𝔰 : Shape) : Measure 𝔰.G₁ :=
  (((volume.restrict 𝔰.openCell).prod (fixerHaar 𝔰)).withDensity
      fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ ENNReal.ofReal
        (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal p.1 ^ (𝔰.k - 1))).map
    fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ p.2 * gramSection p.1

instance : SFinite (gramSectionMeasure 𝔰) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem gramCoords_dualFrameOfGram_mul {Z : 𝔰.FrameMatrix} (hZ : Z.det ≠ 0)
    {t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ}
    (h_corner : 0 ≤ 1 + ((Z⁻¹ᴴ * hermOfReal t * Z⁻¹) 𝔰.top 𝔰.top).re) (s : 𝔰.G₁) :
    gramCoords 𝔰.J₁ (s.val.val * dualFrameOfGram (Z⁻¹ᴴ * hermOfReal t * Z⁻¹) * Z) = t := by sorry

theorem det_ne_zero_of_mem_openCell {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : Z.det ≠ 0 := by sorry

theorem enorm_det_pow_mul_sphereMass {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    ‖Z.det‖ₑ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ * sphereMass 𝔰.k (oneSubNormSqInvCorner Z) =
      ENNReal.ofReal (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal Z ^ (𝔰.k - 1)) := by sorry

theorem setLIntegral_openCell_frame_coords_le
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Z : 𝔰.FrameMatrix in 𝔰.openCell, ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ,
        K (𝔰.J₁ * 𝔰.frameCols * Z + 𝔰.freeCols * p) ≤
      ∫⁻ y : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ, K y := by sorry

seal Finset.sum in

theorem leGramFibre_gramSectionMeasure :
    LeGramFibre 𝔰.J₁ 𝔰.frameCols (gramSectionMeasure 𝔰) := by sorry

theorem lintegral_gramSection_le {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z : 𝔰.FrameMatrix in 𝔰.openCell,
        ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
          ∫⁻ s' : 𝔰.G₁, ∫⁻ s : 𝔰.G₁, f (s' * gramSection Z * s) ∂fixerHaar 𝔰 ∂fixerHaar 𝔰 ≤
      ∫⁻ γ : 𝔰.G₁, f γ := by sorry

end New.RealPlace

end
