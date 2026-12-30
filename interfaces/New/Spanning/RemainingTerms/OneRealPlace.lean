import New.Spanning.RemainingTerms.BorderedDeterminant

noncomputable section

namespace New

open Fintype Matrix MeasureTheory Real ComplexOrder Norms.L2Operator RealPlace Fin
  IsHermitianInvolution

variable {𝔰 : Shape}

section Frame

variable (γ : 𝔰.G₁)

def frameVolume : ℝ := ‖(((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * γ⁻¹.val.val * 𝔰.frameCols).det‖

def RealPlace.frameX₀Part : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) ℂ :=
  𝔰.definiteColsᴴ * γ.val.val * 𝔰.frameCols

lemma RealPlace.J₁_mulVec_eq_self {w : 𝔰.BesselIndex → ℂ}
    (hw : ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ *ᵥ w = 0) : 𝔰.J₁ *ᵥ w = w := by sorry

lemma RealPlace.form_frameCols_mulVec (x : Fin (𝔰.ϱ + 1) → ℂ) :
    star (𝔰.frameCols *ᵥ x) ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ x = -(‖x 𝔰.top‖ ^ 2 : ℝ) := by sorry

lemma frameVolume_pos (γ : 𝔰.G₁) : 0 < frameVolume γ := by sorry

lemma frameVolume_mul_left (hγ : γ ∈ besselU0) (y : 𝔰.G₁) :
    frameVolume (γ * y) = frameVolume y := by sorry

@[fun_prop]
lemma continuous_frameVolume : Continuous (frameVolume : 𝔰.G₁ → ℝ) := by sorry

def volumeRatio (y : 𝔰.G₁) : ℝ := frameVolume (γ⁻¹ * y) / frameVolume y

lemma volumeRatio_pos (y : 𝔰.G₁) : 0 < volumeRatio γ y := by sorry

lemma volumeRatio_inv (y : 𝔰.G₁) : volumeRatio γ⁻¹ (γ⁻¹ * y) = (volumeRatio γ y)⁻¹ := by sorry

lemma volumeRatio_mul_left {u : 𝔰.G₁} (hu : u ∈ besselU0) (y : 𝔰.G₁) :
    volumeRatio γ (u * y) = volumeRatio (u⁻¹ * γ) y := by sorry

@[fun_prop]
lemma measurable_volumeRatio : Measurable (volumeRatio γ) := by sorry

lemma RealPlace.posSemidef_neg_gram_mul_frameCols (γ : 𝔰.G₁) {m : Type} [Fintype m]
    (a : Matrix (Fin 𝔰.n) m ℂ) :
    (-((γ.val.val * (𝔰.frameCols * a))ᴴ * 𝔰.J₁ *
      (γ.val.val * (𝔰.frameCols * a)))).PosSemidef := by sorry

lemma RealPlace.gram_definiteCols_mul_eq {m : Type} {Y : Matrix 𝔰.BesselIndex m ℂ}
    (hY : 𝔰.frameColsᴴ * 𝔰.J₁ * Y = 0) :
    (𝔰.definiteColsᴴ * Y)ᴴ * (𝔰.definiteColsᴴ * Y) = Yᴴ * 𝔰.J₁ * Y := by sorry

def RealPlace.frameLeftInverse (y : 𝔰.G₁) : Matrix (Fin 𝔰.n) 𝔰.BesselIndex ℂ :=
  (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)⁻¹ *
    (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val)

lemma RealPlace.frameLeftInverse_mul_frameCols (y : 𝔰.G₁) :
    frameLeftInverse y * 𝔰.frameCols = 1 := by sorry

lemma RealPlace.volumeRatio_eq_norm_det (y : 𝔰.G₁) :
    volumeRatio γ y = ‖(frameLeftInverse y * γ.val.val * 𝔰.frameCols).det‖ := by sorry

lemma RealPlace.frameCols_J₁_gram :
    𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols = diagonal (Pi.single 𝔰.top (-1)) := by sorry

lemma RealPlace.realFrameGram_eq :
    realFrameGram γ = 𝔰.frameColsᴴ * 𝔰.J₁ * (γ.val.val * 𝔰.frameCols) := by sorry

lemma RealPlace.conjTranspose_realFrameGram_mulVec {γ : 𝔰.G₁} {x x' : Fin 𝔰.n → ℂ}
    (h_shared : γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x) :
    (realFrameGram γ)ᴴ *ᵥ x = Pi.single 𝔰.top (-x' 𝔰.top) ∧ ‖x' 𝔰.top‖ = ‖x 𝔰.top‖ := by sorry

lemma RealPlace.J₁_mul_coe (y : 𝔰.G₁) : 𝔰.J₁ * y.val.val = y⁻¹.val.valᴴ * 𝔰.J₁ := by sorry

lemma RealPlace.J₁_mul_one_sub_J₁_mul :
    𝔰.J₁ * ((1 - 𝔰.J₁) * 𝔰.frameCols) = -((1 - 𝔰.J₁) * 𝔰.frameCols) := by sorry

lemma RealPlace.J₁_mul_inv_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * y⁻¹.val.valᴴ = y.val.val * 𝔰.J₁ := by sorry

lemma RealPlace.J₁_mul_frameLeftInverse_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * (frameLeftInverse y)ᴴ = -(y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols) *
      (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)ᴴ⁻¹) := by sorry

lemma RealPlace.exists_eq_one_sub_J₁_mul {m : Type} {W : Matrix 𝔰.BesselIndex m ℂ}
    (hW : 𝔰.J₁ * W = -W) :
    ∃ a : Matrix (Fin 𝔰.n) m ℂ, W = (1 - 𝔰.J₁) * 𝔰.frameCols * a := by sorry

lemma RealPlace.eq_mul_of_J₁_mul_eq_neg {m : Type} {y : 𝔰.G₁} {ω : Matrix 𝔰.BesselIndex m ℂ}
    (hω : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)) :
    ω = 𝔰.J₁ * (frameLeftInverse y)ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * ω) := by sorry

lemma RealPlace.norm_det_eq_norm_det_mul_inclMatrix {n m : ℕ} {e : Fin m → Fin n}
    {N : Matrix (Fin n) (Fin n) ℂ} {p : Matrix (Fin n) (Fin m) ℂ} (hp : pᴴ * inclMatrix ℂ e = 1)
    (h_off : ∀ b : Fin n, b ∉ Set.range e → ∃ x x' : Fin n → ℂ, N *ᵥ x' = x ∧ pᴴ *ᵥ x = 0 ∧
      ‖x b‖ = 1 ∧ x' b = 1 ∧ ∀ a : Fin n, a > b → x a = 0 ∧ x' a = 0) :
    ‖N.det‖ = ‖(pᴴ * (N * inclMatrix ℂ e)).det‖ := by sorry

end Frame

section Subframe

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁}

def RealPlace.subframeIndex : Fin (i + 1) → Fin (𝔰.ϱ + 1) :=
  lastCases 𝔰.top fun l ↦ (castLE hi l).castSucc

@[simp]
lemma RealPlace.subframeIndex_castSucc (l : Fin i) :
    subframeIndex hi l.castSucc = (castLE hi l).castSucc := by sorry

@[simp]
lemma RealPlace.subframeIndex_last : subframeIndex hi (last i) = 𝔰.top := by sorry

lemma RealPlace.subframeIndex_injective : (subframeIndex hi).Injective := by sorry

lemma RealPlace.subframeIndex_self (b : Fin (𝔰.ϱ + 1)) : subframeIndex le_rfl b = b := by sorry

lemma RealPlace.le_and_ne_top_of_notMem_range {b : Fin (𝔰.ϱ + 1)}
    (hb : b ∉ Set.range (subframeIndex hi)) : i ≤ b ∧ b ≠ 𝔰.top := by sorry

abbrev RealPlace.subframeCols : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
  𝔰.frameCols * inclMatrix ℂ (subframeIndex hi)

abbrev RealPlace.subframeBlock (Z : 𝔰.FrameMatrix) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ :=
  Z.submatrix (subframeIndex hi) (subframeIndex hi)

structure RealPlace.IsNegativeBasis (γ y : 𝔰.G₁) (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) :
    Prop where

  J₁_mul : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)

  orthogonal : ∀ x x' : Fin (𝔰.ϱ + 1) → ℂ,
    γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x →
    x 𝔰.top = 0 → (𝔰.frameColsᴴ * 𝔰.J₁ * ω)ᴴ *ᵥ x = 0

  det_ne_zero : ((subframeCols hi)ᴴ * 𝔰.J₁ * ω).det ≠ 0

theorem RealPlace.IsNegativeBasis.volumeRatio_eq (hi_le : i ≤ 𝔰.ϱ)
    {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} (hω : IsNegativeBasis hi_le γ y ω)
    (hγ : NormOnePairOccursFrom j γ) (hij : i = min 𝔰.ϱ j) :
    volumeRatio γ y =
      ‖(((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi_le)ᴴ * 𝔰.J₁ * ω).det‖ /
        ‖((subframeCols hi_le)ᴴ * 𝔰.J₁ * ω).det‖ := by sorry

def RealPlace.dualProducts (Z : 𝔰.FrameMatrix) : Matrix (Fin 𝔰.n) (Fin (i + 1)) ℂ :=
  Z * inclMatrix ℂ (subframeIndex hi) * (subframeBlock hi Z)⁻¹

variable {Z : 𝔰.FrameMatrix}

lemma RealPlace.inclMatrix_mul_dualProducts (hδ : (subframeBlock hi Z).det ≠ 0) :
    (inclMatrix ℂ (subframeIndex hi))ᴴ * dualProducts hi Z = 1 := by sorry

lemma RealPlace.frameCols_mul_mul_subframeCols (hZ : realFrameGram γ = Z) :
    𝔰.frameColsᴴ * 𝔰.J₁ * (γ.val.val * subframeCols hi) = Z * inclMatrix ℂ (subframeIndex hi) := by sorry

structure RealPlace.IsTriangularBasis (y : 𝔰.G₁) (Z : 𝔰.FrameMatrix)
    (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Prop where

  J₁_mul : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)

  gram_eq_neg_one : ωᴴ * 𝔰.J₁ * ω = -1

  products_eq : 𝔰.frameColsᴴ * 𝔰.J₁ * ω = dualProducts hi Z * L

  triangular : ∀ a b : Fin (i + 1), a < b → L a b = 0

  det_ne_zero : L.det ≠ 0

end Subframe

lemma RealPlace.exists_isTriangularBasis {i : ℕ} {Z : 𝔰.FrameMatrix} (hi_le : i ≤ 𝔰.ϱ)
    (y : 𝔰.G₁) (hδ : (subframeBlock hi_le Z).det ≠ 0) :
    ∃ (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ),
      IsTriangularBasis hi_le y Z ω L := by sorry

section TriangularBasis

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁} {Z : 𝔰.FrameMatrix}
  {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}

namespace RealPlace.IsTriangularBasis

variable {hi}

lemma conjTranspose_subframeCols_mul_J₁_mul_eq (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) : (subframeCols hi)ᴴ * 𝔰.J₁ * ω = L := by sorry

lemma isNegativeBasis (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) (hδ : (subframeBlock hi Z).det ≠ 0) :
    IsNegativeBasis hi γ y ω := by sorry

lemma norm_dotProduct_J₁_mul_col_le_norm (h : IsTriangularBasis hi y Z ω L)
    (x : EuclideanSpace ℂ 𝔰.BesselIndex) (l : Fin (i + 1)) :
    ‖star x.ofLp ⬝ᵥ
      (𝔰.J₁ * (((y⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * ω)).col l‖ ≤ ‖x‖ := by sorry

lemma apply_eq_frameVector_dotProduct (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) (a l : Fin (i + 1)) :
    L a l = star (frameVector y (subframeIndex hi a)).ofLp ⬝ᵥ
      (𝔰.J₁ * (((y⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * ω)).col l := by sorry

lemma norm_det_le (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) {ρ : ℝ} (hρ : y ∈ frameBox ρ) :
    ‖L.det‖ ≤ ρ ^ (i + 1) := by sorry

lemma norm_det_eq_mul_norm_last (h : IsTriangularBasis hi y Z ω L) :
    ‖L.det‖ = ‖(L.submatrix castSucc castSucc).det‖ * ‖L (last i) (last i)‖ := by sorry

end RealPlace.IsTriangularBasis

def RealPlace.imageBasis (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
  (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi * (subframeBlock hi Z)⁻¹ * L

def RealPlace.differenceX₀ (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ)
    (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) : Matrix 𝔰.κ (Fin (i + 1)) ℂ :=
  𝔰.definiteColsᴴ * (imageBasis hi γ Z L - ω)

namespace RealPlace.IsTriangularBasis

variable {hi}

lemma conjTranspose_frameCols_mul_J₁_mul_sub_eq_zero (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) :
    𝔰.frameColsᴴ * 𝔰.J₁ * (imageBasis hi γ Z L - ω) = 0 := by sorry

lemma gram_differenceX₀ (h : IsTriangularBasis hi y Z ω L) (hZ : realFrameGram γ = Z) :
    (differenceX₀ hi γ Z ω L)ᴴ * differenceX₀ hi γ Z ω L =
      (imageBasis hi γ Z L - ω)ᴴ * 𝔰.J₁ * (imageBasis hi γ Z L - ω) := by sorry

lemma norm_det_mul_le_volumeRatio (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom j γ)
    (hij : i = min 𝔰.ϱ j) (hδ : (subframeBlock hi Z).det ≠ 0) :
    ‖(subframeBlock hi Z).det‖ * ‖(1 + differenceX₀ hi γ Z ω L * (differenceX₀ hi γ Z ω L)ᴴ).det‖ ≤
      2 ^ (i + 1) * ‖L.det‖ ^ 2 * volumeRatio γ y := by sorry

end RealPlace.IsTriangularBasis

lemma RealPlace.differenceX₀_eq_add (hδ : (subframeBlock hi Z).det ≠ 0) {γ₀ : 𝔰.G₁}
    {A : Matrix (Fin i) 𝔰.κ ℂ}
    (h_shift : frameX₀Part γ * inclMatrix ℂ (subframeIndex hi) =
      frameX₀Part γ₀ * inclMatrix ℂ (subframeIndex hi) +
        Aᴴ * (subframeBlock hi Z).submatrix castSucc id) :
    differenceX₀ hi γ Z ω L = differenceX₀ hi γ₀ Z ω L + Aᴴ * L.submatrix castSucc id := by sorry

lemma RealPlace.exists_common_vector_of_normOnePairOccursFrom (hi_le : i ≤ 𝔰.ϱ)
    (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom i γ) :
    ∃ (x : Fin 𝔰.n → ℂ) (c : Fin (i + 1) → ℂ),
      ‖x 𝔰.top‖ = 1 ∧
      c (last i) = 1 ∧
      ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi_le) *ᵥ c = 𝔰.frameCols *ᵥ x ∧
      subframeBlock hi_le Z *ᵥ c = Pi.single (last i) (-x 𝔰.top) := by sorry

end TriangularBasis

lemma RealPlace.norm_det_subframeBlock {γ : 𝔰.G₁} {i j : ℕ} {Z : 𝔰.FrameMatrix}
    (hi_le : i ≤ 𝔰.ϱ) (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom j γ) (hj : j ≤ 𝔰.n)
    (hij : i = min 𝔰.ϱ j) :
    ‖(subframeBlock hi_le Z).det‖ = ‖(Z.submatrix (castLE hj) (castLE hj)).det‖ := by sorry

section LastColumn

variable {γ : 𝔰.G₁} {i j : ℕ} {hi : i ≤ 𝔰.ϱ} {y : 𝔰.G₁} {Z : 𝔰.FrameMatrix}
  {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}

namespace RealPlace.IsTriangularBasis

lemma norm_last_le (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) (h_top : i = 𝔰.ϱ) {θ : ℝ}
    (hθ : besselLength y ≤ θ) : ‖L (last i) (last i)‖ ≤ θ := by sorry

lemma norm_last_sq_eq_one_add_dotProduct_differenceX₀ (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z)
    (hγ : NormOnePairOccursFrom i γ) (hδ : (subframeBlock hi Z).det ≠ 0) :
    (‖L (last i) (last i)‖ ^ 2 : ℝ) = 1 + star ((differenceX₀ hi γ Z ω L).col (last i)) ⬝ᵥ
      (differenceX₀ hi γ Z ω L).col (last i) := by sorry

lemma norm_last_sq_le (h : IsTriangularBasis hi y Z ω L) (hZ : realFrameGram γ = Z)
    (hγ : NormOnePairOccursFrom j γ) (hj : j ≤ 𝔰.n) (hij : i = min 𝔰.ϱ j)
    (hδ : (subframeBlock hi Z).det ≠ 0) {θ : ℝ} (hθ : besselLength y ≤ θ) :
    ‖L (last i) (last i)‖ ^ 2 ≤ θ ^ (2 * (j - i)) *
      ‖(1 + vecMulVec ((differenceX₀ hi γ Z ω L).col (last i))
        (star ((differenceX₀ hi γ Z ω L).col (last i)))).det‖ := by sorry

end RealPlace.IsTriangularBasis

theorem RealPlace.exists_majorant_volumeRatio_inv_pow (hi_le : i ≤ 𝔰.ϱ) {ρ θ : ℝ}
    (hρ : y ∈ frameBox ρ) (hθ : besselLength y ≤ θ) (hj : j ≤ 𝔰.n) (hij : i = min 𝔰.ϱ j)
    (hk : 7 ≤ 𝔰.k) {γ₀ : 𝔰.G₁} (hZ₀ : realFrameGram γ₀ = Z) (hγ₀ : NormOnePairOccursFrom j γ₀)
    (hδ : (subframeBlock hi_le Z).det ≠ 0) :
    ∃ φ : (Fin i → 𝔰.κ → ℂ) → ENNReal,
      Measurable φ ∧
      ∫⁻ A : Fin i → 𝔰.κ → ℂ, φ A ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ ((i + 1) * i) *
        (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ 𝔰.k / ‖(subframeBlock hi_le Z).det‖ ^ (𝔰.k + i)) ∧
      ∀ (γ : 𝔰.G₁) (A : Fin i → 𝔰.κ → ℂ), realFrameGram γ = Z → NormOnePairOccursFrom j γ →
        frameX₀Part γ * inclMatrix ℂ (subframeIndex hi_le) =
          frameX₀Part γ₀ * inclMatrix ℂ (subframeIndex hi_le) +
            (of A)ᴴ * (subframeBlock hi_le Z).submatrix castSucc id →
        ENNReal.ofReal ((volumeRatio γ y)⁻¹ ^ (𝔰.k + i)) ≤ φ A := by sorry

end LastColumn

lemma RealPlace.frameX₀Part_unipotentOf_inv_mul (γ : 𝔰.G₁) (q : 𝔰.UnipotentParams) :
    frameX₀Part ((unipotentOf q)⁻¹ * γ) =
      frameX₀Part γ + q.1ᴴ * Filling.isotropicRows (realFrameGram γ) := by sorry

end New

end
