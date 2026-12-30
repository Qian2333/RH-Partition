import Lib.General.Analysis.HolomorphicIntegrals
import New.Spanning.Bessel.Basic

noncomputable section

namespace New.RealPlace

open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape

variable {𝔰 : Shape}

def invCorner (Z : 𝔰.FrameMatrix) : ℂ := Z⁻¹ 𝔰.top 𝔰.top

def _root_.New.Shape.openCell : Set 𝔰.FrameMatrix :=
  {Z : 𝔰.FrameMatrix | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}

def oneSubNormSqInvCorner (Z : 𝔰.FrameMatrix) : ℝ := 1 - ‖invCorner Z‖ ^ 2

structure IsBoundedInCell (Z : 𝔰.FrameMatrix) (P : ℝ) : Prop where

  mem_openCell : Z ∈ 𝔰.openCell

  norm_inv_le : ‖Z⁻¹‖ ≤ P

  norm_le : ‖Z‖ ≤ P

  inv_sqrt_oneSubNormSqInvCorner_le : (√(oneSubNormSqInvCorner Z))⁻¹ ≤ P

def diagLast (x : ℂ) : 𝔰.FrameMatrix := diagonal (snoc 1 x)

def sectionCoeff (Z W : 𝔰.FrameMatrix) : 𝔰.FrameMatrix :=
  diagLast (𝔰 := 𝔰) 0 - 1 -
    diagLast (𝔰 := 𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2

def sectionFrame (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  (𝔰.frameCols * sectionCoeff Z W +
      𝔰.dualFrameCols * diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner W).sqrt) * Z

def sectionMatrix (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ +
    ((𝔰.frameCols * W⁻¹ - sectionFrame Z W * sectionCoeff W Z) *
      diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner W).sqrt⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

lemma mem_openCell {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ det Z ≠ 0 ∧ ‖invCorner Z‖ < 1 := by sorry

lemma invCorner_conjTranspose (Z : 𝔰.FrameMatrix) : invCorner Zᴴ = star (invCorner Z) := by sorry

lemma conjTranspose_mem_openCell_iff {Z : 𝔰.FrameMatrix} : Zᴴ ∈ 𝔰.openCell ↔ Z ∈ 𝔰.openCell := by sorry

lemma gramDiscReal_eq_norm_det_sq_mul {Z : 𝔰.FrameMatrix} (hdet : det Z ≠ 0) :
    gramDiscReal Z = ‖det Z‖ ^ 2 * oneSubNormSqInvCorner Z := by sorry

lemma mem_openCell_iff {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ 0 < gramDiscReal Z := by sorry

@[fun_prop]
lemma continuous_gramDiscReal : Continuous (gramDiscReal : 𝔰.FrameMatrix → ℝ) := by sorry

lemma isOpen_openCell : IsOpen 𝔰.openCell := by sorry

lemma oneSubNormSqInvCorner_pos {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    0 < oneSubNormSqInvCorner Z := by sorry

@[simp]
lemma sqrt_eq_sqrt_oneSubNormSqInvCorner {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (1 - invCorner Z * invCorner Zᴴ).sqrt = √(oneSubNormSqInvCorner Z) := by sorry

lemma one_sub_invCorner_mul_mem_slitPlane {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : 1 - invCorner Z * invCorner W ∈ slitPlane := by sorry

lemma differentiable_diagLast_apply (i j : Fin (𝔰.ϱ + 1)) :
    Differentiable ℂ fun x : ℂ ↦ diagLast (𝔰 := 𝔰) x i j := by sorry

lemma differentiableAt_sectionMatrix_uncurry {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : DifferentiableAt ℂ (uncurry sectionMatrix) (Z, W) := by sorry

lemma differentiableAt_sectionMatrix {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    DifferentiableAt ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z := by sorry

lemma norm_complex_sqrt_eq_sqrt_norm (z : ℂ) : ‖z.sqrt‖ = √‖z‖ := by sorry

lemma norm_diagLast_le (s : ℂ) : ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖ := by sorry

lemma norm_sectionCoeff_le {Z W : 𝔰.FrameMatrix} {P : ℝ} (hZ : ‖Z⁻¹‖ ≤ P) (hW : ‖W⁻¹‖ ≤ P) :
    ‖sectionCoeff Z W‖ ≤ 2 + 8 * P ^ 2 := by sorry

lemma norm_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : ‖(1 - invCorner Z * invCorner W).sqrt‖ ≤ 2 := by sorry

lemma norm_inv_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) :
    ‖(1 - invCorner Z * invCorner W).sqrt⁻¹‖ ≤ 2 * (√(oneSubNormSqInvCorner Z))⁻¹ := by sorry

lemma norm_sectionMatrix_le_pow {Z W : 𝔰.FrameMatrix} {P : ℝ} (hP : 8 ≤ P)
    (hZ : IsBoundedInCell Z P) (hW : W ∈ 𝔰.openCell) (hW_inv : ‖W⁻¹‖ ≤ P) :
    ‖sectionMatrix Z W‖ ≤ P ^ 12 := by sorry

lemma IsBoundedInCell.norm_sectionMatrix_le_pow {Z : 𝔰.FrameMatrix} {P : ℝ}
    (hZ : IsBoundedInCell Z P) (hP : 8 ≤ P) : ‖sectionMatrix Z Zᴴ‖ ≤ P ^ 12 := by sorry

lemma norm_fderiv_sectionMatrix_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r) (hP : 8 ≤ P)
    (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r := by sorry

lemma norm_sectionMatrix_le_and_norm_fderiv_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r)
    (hP : 8 ≤ P) (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖sectionMatrix Z Zᴴ‖ ≤ P ^ 12 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r := by sorry

section Perturbation

lemma IsBoundedInCell.isUnit_det_and_norm_inv_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsUnit Y.det ∧ ‖Y⁻¹‖ ≤ 2 * T ∧ ‖Y⁻¹ - Z⁻¹‖ ≤ 2 * T⁻¹ ^ 4 := by sorry

lemma IsBoundedInCell.inv_sq_le_oneSubNormSqInvCorner {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 0 < T) : T⁻¹ ^ 2 ≤ oneSubNormSqInvCorner Z := by sorry

lemma IsBoundedInCell.mul_oneSubNormSqInvCorner_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    (1 - 8 * T⁻¹ ^ 2) * oneSubNormSqInvCorner Z ≤ oneSubNormSqInvCorner Y := by sorry

lemma IsBoundedInCell.of_mem_ball {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsBoundedInCell Y (2 * T) := by sorry

lemma IsBoundedInCell.gramDiscReal_div_two_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 8 ≤ T) (hn : 𝔰.n ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    gramDiscReal Z / 2 ≤ gramDiscReal Y := by sorry

end Perturbation

theorem IsBoundedInCell.norm_sectionMatrix_le {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) :
    ‖sectionMatrix Z Zᴴ‖ ≤ T ^ 18 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ T ^ 25 := by sorry

open IsHermitianInvolution

theorem sectionMatrix_mul_frameCols {Z : 𝔰.FrameMatrix} :
    sectionMatrix Z Zᴴ * 𝔰.frameCols = sectionFrame Z Zᴴ := by sorry

lemma conjTranspose_inclMatrix_mul_mul_inclMatrix {l m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (u : l → n) (v : m → n) :
    (inclMatrix ℂ u)ᴴ * M * inclMatrix ℂ v = M.submatrix u v := by sorry

lemma frameCols_gram_frameCols : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols = diagLast 0 - 1 := by sorry

lemma frameCols_gram_dualFrameCols : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.dualFrameCols = diagLast 0 := by sorry

theorem frameCols_gram_sectionMatrix {Z : 𝔰.FrameMatrix} :
    𝔰.frameColsᴴ * 𝔰.J₁ * (sectionMatrix Z Zᴴ * 𝔰.frameCols) = Z := by sorry

theorem conjTranspose_actOnCols_mul_mul {m : Type} [Fintype m] [DecidableEq m]
    {C : Matrix 𝔰.BesselIndex m ℂ} (hC : Cᴴ * C = 1) (A J : Matrix m m ℂ) :
    (actOnCols C A)ᴴ * actOnCols C J * actOnCols C A = actOnCols C (Aᴴ * J * A) := by sorry

theorem sectionMatrix_isometry {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (sectionMatrix Z Zᴴ)ᴴ * 𝔰.J₁ * sectionMatrix Z Zᴴ = 𝔰.J₁ := by sorry

open scoped Classical in

noncomputable def gramSection (Z : 𝔰.FrameMatrix) : 𝔰.G₁ :=
  U.of isUnit (if Z ∈ 𝔰.openCell then sectionMatrix Z Zᴴ else 1) <| by
    split_ifs with hZ
    · exact sectionMatrix_isometry hZ
    · simp

@[fun_prop]
theorem measurable_gramSection : Measurable (gramSection : 𝔰.FrameMatrix → 𝔰.G₁) := by sorry

theorem coe_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
      sectionMatrix Z Zᴴ := by sorry

lemma gramSection_eventuallyEq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (fun Y : 𝔰.FrameMatrix ↦ ((gramSection Y : GL 𝔰.BesselIndex ℂ) :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) =ᶠ[nhds Z] fun Y : 𝔰.FrameMatrix ↦
        sectionMatrix Y Yᴴ := by sorry

lemma realFrameGram_eq_conjTranspose_mul (γ : 𝔰.G₁) :
    realFrameGram γ = 𝔰.frameColsᴴ * 𝔰.J₁ *
      (((γ : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * 𝔰.frameCols) := by sorry

theorem realFrameGram_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    realFrameGram (gramSection Z) = Z := by sorry

lemma conjTranspose_framePair_mul_mul (γ : 𝔰.G₁) :
    (framePair γ)ᴴ * 𝔰.J₁ * framePair γ =
      fromBlocks (diagLast 0 - 1) (realFrameGram γ) (realFrameGram γ)ᴴ (diagLast 0 - 1) := by sorry

lemma exists_eq_mul_gramSection_mul {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {γ : 𝔰.G₁}
    (hγ : realFrameGram γ = Z) :
    ∃ (q : 𝔰.UnipotentParams) (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (r : 𝔰.UnipotentParams)
      (l : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)),
      γ = unipotentOf q * embedH k * gramSection Z * (unipotentOf r * embedH l)⁻¹ := by sorry

end New.RealPlace

end
