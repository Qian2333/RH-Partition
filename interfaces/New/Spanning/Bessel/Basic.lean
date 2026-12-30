import Lib.DiscreteSeries.Bessel.Basic
import New.Spanning.MainTerm.SieveSystem

noncomputable section

section SizeFunction

open Matrix Subgroup Norms.L2Operator

namespace New

variable {𝔰 : Shape} {y s : 𝔰.G₁} (a : Fin (𝔰.ϱ + 1))

def besselLength (y : 𝔰.G₁) : ℝ := ⨅ s : besselS, (‖(s.val * y).val.val‖ + 1)

lemma besselLength_nonneg (y : 𝔰.G₁) : 0 ≤ besselLength y := by sorry

def frameBox (ρ : ℝ) : Set 𝔰.G₁ := {y : 𝔰.G₁ | ∀ a : Fin (𝔰.ϱ + 1), ‖frameVector y a‖ ≤ ρ}

@[fun_prop]
lemma continuous_frameVector : Continuous fun y : 𝔰.G₁ ↦ frameVector y a := by sorry

lemma frameVector_mul_of_mem_besselFixer (hs : s ∈ besselFixer) :
    frameVector (s * y) = frameVector y := by sorry

lemma frameVector_eq_sum (hs : s ∈ besselU) :
    frameVector y a = ∑ b : Fin (𝔰.ϱ + 1), frameMatrix s b a • frameVector (s * y) b := by sorry

lemma norm_frameVector_le : ‖frameVector y a‖ ≤ ‖y.val.val‖ := by sorry

lemma norm_sum_le_mul_norm_sum_frameVector {ι : Type*} [Fintype ι] (e : ι → Fin (𝔰.ϱ + 1))
    (c : ι → ℂ) (i : 𝔰.BesselIndex) :
    ‖∑ a : ι, c a * s.val i (𝔰.besselFrame (e a))‖ ≤
      ‖(s * y).val.val‖ * ‖∑ a : ι, c a • frameVector y (e a)‖ := by sorry

lemma besselLength_le_norm_mul_add_one (hs : s ∈ besselS) :
    besselLength y ≤ ‖(s * y).val.val‖ + 1 := by sorry

seal Finset.sum in

lemma RealPlace.exists_norm_le_of_besselLength_le {T : ℝ} (hT : besselLength y ≤ T) :
    ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ T := by sorry

lemma besselLength_besselS_mul (hs : s ∈ besselS) : besselLength (s * y) = besselLength y := by sorry

lemma besselLength_le_norm_inv_mul_mul_besselLength (x y : 𝔰.G₁) :
    besselLength y ≤ ‖(x⁻¹ * y).val.val‖ * besselLength x := by sorry

@[fun_prop]
lemma continuous_besselLength : Continuous (besselLength : 𝔰.G₁ → ℝ) := by sorry

end New

end SizeFunction

namespace New

open Matrix RealPlace Norms.L2Operator Finset WithLp Subgroup CStarRing InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

@[local simp]
lemma norm_J₁ : ‖𝔰.J₁‖ = 1 := by sorry

lemma norm_sum_rankOne_col {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    ‖∑ j : n, rankOne ℂ (toLp 2 (Z · j)) (PiLp.single 2 j (1 : ℂ))‖ = ‖Z‖ := by sorry

theorem norm_add_one_le_of_mem_frameBox (h_box : y ∈ frameBox M) (hM_one : 1 ≤ M)
    (h_dual : ∀ a : Fin 𝔰.ϱ, ‖toLp 2 fun i : 𝔰.BesselIndex ↦ y⁻¹.val i (eStar a)‖ ≤ M) :
    ‖y.val.val‖ + 1 ≤ 8 * (𝔰.ϱ + 1) * M := by sorry

lemma norm_inner_J₁_le {v w : EuclideanSpace ℂ 𝔰.BesselIndex} :
    ‖⟪v, toEuclideanLin 𝔰.J₁ w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := by sorry

theorem realFrameGram_eq_inner (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) :
    realFrameGram γ a b = ⟪frameVector y a, toEuclideanLin 𝔰.J₁ (frameVector (γ⁻¹ * y) b)⟫_ℂ := by sorry

theorem realFrameGram_mul_of_mem_besselFixer {s : 𝔰.G₁} (hs : s ∈ besselFixer) :
    realFrameGram (s * γ) = realFrameGram γ ∧ realFrameGram (γ * s) = realFrameGram γ := by sorry

theorem realFrameGram_eq_frameMatrix_mul (y : 𝔰.G₁) {s : 𝔰.G₁} (hs : s ∈ besselU) :
    realFrameGram y = (frameMatrix s)ᴴ * realFrameGram (s * y) := by sorry

lemma norm_realFrameGram_le_mul :
    ‖realFrameGram γ a b‖ ≤ ‖frameVector y a‖ * ‖frameVector (γ⁻¹ * y) b‖ := by sorry

lemma gramSchmidt_eq_of_sub_mem_span {ι V : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v w : ι → V}
    (h_sub : ∀ a : ι, v a - w a ∈ Submodule.span ℂ (w '' Set.Iio a)) :
    gramSchmidt ℂ v = gramSchmidt ℂ w := by sorry

noncomputable def orthoFrame : Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex :=
  gramSchmidt ℂ (frameVector y)

noncomputable def gramSchmidtMatrix : 𝔰.FrameMatrix :=
  unitriangularMatrix fun p ↦ ⟪orthoFrame y p.1.1, frameVector y p.1.2⟫_ℂ / ‖orthoFrame y p.1.1‖ ^ 2

lemma inner_orthoFrame_eq_zero_of_ne {a b : Fin (𝔰.ϱ + 1)} (hab : a ≠ b) :
    ⟪orthoFrame y a, orthoFrame y b⟫_ℂ = 0 := by sorry

lemma frameVector_eq_sum_orthoFrame :
    frameVector y b = ∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix y a b • orthoFrame y a := by sorry

lemma exists_frameVector_mul_eq_orthoFrame (y : 𝔰.G₁) :
    ∃ u ∈ besselU, frameMatrix u = gramSchmidtMatrix y ∧ frameVector (u * y) = orthoFrame y := by sorry

theorem orthoFrame_besselS_mul (y : 𝔰.G₁) {s : 𝔰.G₁} (hs : s ∈ besselS) :
    orthoFrame (s * y) = orthoFrame y := by sorry

lemma norm_orthoFrame_le : ‖orthoFrame y a‖ ≤ ‖frameVector y a‖ := by sorry

lemma one_le_norm_mul_norm_orthoFrame : 1 ≤ ‖y.val.val‖ * ‖orthoFrame y a‖ := by sorry

lemma orthoFrame_ne_zero : orthoFrame y a ≠ 0 := by sorry

theorem norm_orthoFrame_mem_Icc (h_size : besselLength y ≤ M) :
    ‖orthoFrame y a‖ ∈ Set.Icc M⁻¹ M := by sorry

lemma linearIndependent_orthoFrame : LinearIndependent ℂ (orthoFrame y) := by sorry

theorem gramSchmidtMatrix_besselS_mul (y : 𝔰.G₁) {s : 𝔰.G₁} (hs : s ∈ besselS) :
    gramSchmidtMatrix (s * y) * frameMatrix s = gramSchmidtMatrix y := by sorry

lemma continuous_orthoFrame : Continuous fun y : 𝔰.G₁ ↦ orthoFrame y a := by sorry

lemma continuous_gramSchmidtMatrix : Continuous (gramSchmidtMatrix : 𝔰.G₁ → 𝔰.FrameMatrix) := by sorry

lemma measurable_gramSchmidtMatrix : Measurable fun y : 𝔰.G₁ ↦ gramSchmidtMatrix y a b := by sorry

theorem besselLength_le_of_norm_orthoFrame (y : 𝔰.G₁) {M : ℝ} (hM : 1 ≤ M)
    (h_len : ∀ a : Fin (𝔰.ϱ + 1), ‖orthoFrame y a‖ ∈ Set.Icc M⁻¹ M) :
    besselLength y ≤ 8 * (𝔰.ϱ + 1) * M := by sorry

theorem besselLength_le_of_dual (hM : 1 ≤ M) (V : ℕ → EuclideanSpace ℂ 𝔰.BesselIndex)
    (hV_frame : ∀ a : Fin (𝔰.ϱ + 1), frameVector y a = V a) (h_len : ∀ a ≤ 2 * 𝔰.ϱ, ‖V a‖ ≤ M)
    (h_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      ⟪V a, toEuclideanLin 𝔰.J₁ (V b)⟫_ℂ = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    besselLength y ≤ 8 * (𝔰.ϱ + 1) * M := by sorry

end New

namespace New

section LinkDefs

open Matrix Fin Filling

variable {R : Type*} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ) (N : R)

def latticeMiddleGram : 𝔰.Form R :=
  let c : Matrix 𝔰.κ Unit R := of fun i _ ↦ if i = 𝔰.k₀ then -1 else 0
  (scaleAt 0 𝔰.k₀).fromBlocks c cᵀ (of fun _ _ ↦ -N)

def middleInclusionMatrix : Matrix (𝔰.κ ⊕ Unit) 𝔰.κ R :=
  fromRows (scaleAt (star p.1) 𝔰.k₀) (of fun () j ↦ if j = 𝔰.k₀ then -p⁻¹ else 0)

lemma fromCols_middleInclusionMatrix (p : Rˣ) :
    fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 (1 : Matrix Unit Unit R)) =
      fromBlocks (scaleAt (star (p : R)) 𝔰.k₀) 0
        (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then -(↑p⁻¹ : R) else 0)
        (1 : Matrix Unit Unit R) := by sorry

omit [StarRing R] in

lemma fromBlocks_scaleAt_mul_eq_one {a a' c c' : R} (ha : a * a' = 1) (hc : c * a' + c' = 0) :
    fromBlocks (scaleAt a 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c else 0)
        (1 : Matrix Unit Unit R) *
      fromBlocks (scaleAt a' 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c' else 0)
        (1 : Matrix Unit Unit R) = 1 := by sorry

omit [StarRing R] in

lemma fromBlocks_one_mul_eq_one {X Y : Matrix (𝔰.κ ⊕ Unit) (𝔰.κ ⊕ Unit) R} (hXY : X * Y = 1) :
    fromBlocks 1 0 0 (fromBlocks X 0 0 1) * fromBlocks 1 0 0 (fromBlocks Y 0 0 1) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) := by sorry

def besselLatticeBasis : GL 𝔰.BesselIndex R where

  val :=
    fromBlocks 1 0 0
      (fromBlocks
        (fromBlocks (scaleAt (star p⁻¹.1) 𝔰.k₀) 0
          (of fun _ j ↦ if j = 𝔰.k₀ then ↑(p * star p)⁻¹ else 0) 1)
        0 0 1)
  inv := fromBlocks 1 0 0 (fromBlocks (fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 1)) 0 0 1)
  val_inv := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_right_comm _ (↑p⁻¹ : R), ← star_mul]
  inv_val := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_comm (star (↑p⁻¹ : R))]

variable {𝔰} {T : 𝔰.Form R} (γ : T.G)

def frameDisc (N : R) (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) : R :=
  let d : R := leadingMinor Z 𝔰.top.castSucc
  Z.det * star Z.det - N ^ 2 * (d * star d)

lemma gram_besselLatticeBasis (p : Rˣ) (N : R) (hN : p * star ↑p = N) :
    (besselLatticeBasis 𝔰 p).valᴴ * (𝔰.middleGram N).splitGram * besselLatticeBasis 𝔰 p =
      (latticeMiddleGram 𝔰 N).splitGram := by sorry

abbrev framePair : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) R :=
  (frameImage 1).fromCols (frameImage γ.val.val)

abbrev isotropicFramePair : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) R :=
  (framePair γ).submatrix id (Sum.map castSucc castSucc)

lemma det_eq_add_of_row_eq_add {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A B C : Matrix m m R} (i : m) (h_row : A i = B i + C i) (hB : ∀ j ≠ i, B j = A j)
    (hC : ∀ j ≠ i, C j = A j) : A.det = B.det + C.det := by sorry

omit [StarRing R] in

lemma det_fromBlocks_single {n : Type*} [Fintype n] [DecidableEq n] (Z W : Matrix n n R) (i : n)
    (c : R) :
    (fromBlocks Z (single i i c) (single i i c) W).det =
      Z.det * W.det - c ^ 2 * (Z.adjugate i i * W.adjugate i i) := by sorry

lemma gram_framePair (N : R) (hN : star N = N) (γ : (𝔰.middleGram N).G) :
    (framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ =
      fromBlocks (single 𝔰.top 𝔰.top (-N)) ((𝔰.middleGram N).frameGram γ)
        ((𝔰.middleGram N).frameGram γ)ᴴ (single 𝔰.top 𝔰.top (-N)) := by sorry

theorem det_gram_framePair (N : R) (hN : star N = N) (γ : (𝔰.middleGram N).G) :
    ((framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ).det =
      (-1) ^ 𝔰.n * frameDisc N ((𝔰.middleGram N).frameGram γ) := by sorry

def linkMatrix : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) 𝔰.BesselIndex R :=
  let m (x : T.G) : Matrix 𝔰.MiddleIndex 𝔰.BesselIndex R := x.val.val.toRows₂.toRows₁
  (m 1).fromRows (m γ⁻¹)

def link : Submodule R (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → R) :=
  ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker.map (linkMatrix γ).mulVecLin

end LinkDefs

section BesselSystem

open MeasureTheory Matrix ComplexConjugate Real Fintype Set Norms.L2Operator Floors.FloorGroups
  RealPlace

variable (𝔰 : Shape)

def Shape.openCellConst : ℝ := volU 𝔰.k / volU 𝔰.r * sphereDensity 𝔰.k 1

lemma Shape.openCellConst_pos (𝔰 : Shape) : 0 < 𝔰.openCellConst := by sorry

def Shape.scaledVolumeRatio : ℝ := volU 𝔰.k / volU 𝔰.r * π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k)

variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] [DecidableEq I] (W : 𝔰.G₁ → EuclideanSpace ℂ I)

def scaledBesselLength (y : 𝔰.G₁) (b : ℝ) : ℝ := max 1 (besselLength y / b ^ (6 * 𝔰.n))

lemma one_le_scaledBesselLength (y : 𝔰.G₁) (b : ℝ) : 1 ≤ scaledBesselLength y b := by sorry

lemma le_scaledBesselLength {y : 𝔰.G₁} {b : ℝ} (hb : 2 ≤ b)
    (h_large : b ^ (6 * 𝔰.n + 2) / 2 < besselLength y) : b ≤ scaledBesselLength y b := by sorry

abbrev InCut (y : 𝔰.G₁) (b : ℝ) : Prop := besselLength y ≤ b ^ (6 * 𝔰.n + 2)

def RealPlace.gramDiscReal (Z : 𝔰.FrameMatrix) : ℝ := (frameDisc 1 Z).re

def pairingBoundSq (y : 𝔰.G₁) (deg ρ d : ℝ) : ℝ :=
  (ρ ^ (9 * 𝔰.n) / gramDiscReal (realFrameGram y)) ^ (10 ^ 5 * 𝔰.n ^ 4) *
    (d ^ 2 / (deg * 𝔰.openCellConst * (gramDiscReal (realFrameGram y) / 2) ^ (𝔰.k - 1)))

def besselOrbitalIntegral {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) :
    EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun x ↦ ∫ y : G, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ

def SchurLe (W : 𝔰.G₁ → EuclideanSpace ℂ I) (D : ENNReal) : Prop :=
  ∀ φ : 𝔰.G₁ → ℂ, Integrable φ →
    ∫⁻ γ : 𝔰.G₁, ‖∫ y : 𝔰.G₁, φ y • W (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ D * ∫⁻ y : 𝔰.G₁, ‖φ y‖ₑ ^ 2

def RealPlace.HasSchurBound (W : 𝔰.G₁ → EuclideanSpace ℂ I)
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (B : ℝ) (D : ENNReal) : Prop :=
  ∃ V : List (𝔰.BesselIndex × 𝔰.BesselIndex) → C(𝔰.G₁, EuclideanSpace ℂ I),
    W = V [] ∧
    ∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),

      IsBesselFunction rep (V w) ∧

      (∀ (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
        HasDerivAt (V w ∘ γ)
          (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t)) t) ∧

      (w.length ≤ 2 * 𝔰.n ^ 2 → SchurLe (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D))

def normalizedOrbitalIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  (√𝔰.openCellConst * √(‖(p 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / card I *
      ∏ a ∈ Finset.range 𝔰.ϱ, ‖(p a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) •
    besselOrbitalIntegral volume W (weylElem 𝔰.ϱ p * y)

def HasLocalBounds (b : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (deg : ℝ)
    (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop :=

  SieveSystem unitOrOne (fun z ↦ z⁻¹.1) 𝔰.ϱ J wave ((1 + b⁻¹ ^ 10) / deg)
    (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6))
    (fun ξ ↦ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ‖⁻¹) ∧

  ∀ σ ∈ floorGroup 𝔰.ϱ, ∀ p q : ℕ → ℂˣ,
    realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ →
    q 𝔰.ϱ = p 𝔰.ϱ →
    J 𝔰.n p q = inner ℂ (normalizedOrbitalIntegral σ W p) (normalizedOrbitalIntegral σ W q)

inductive FullOrCut

  | full

  | cut

abbrev FullOrCut.select {α : Type*} (W W' : α) : FullOrCut → α
  | .full => W
  | .cut => W'

structure IsDecayMajorant (b : ℝ) (f : ℕ) (W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I))
    (A : 𝔰.G₁ → ENNReal) (a : ENNReal) : Prop where

  measurable : Measurable A

  fixesLeft : besselS.FixesLeft A

  pow_mul_enorm_le (t : FullOrCut) (y : 𝔰.G₁) :
    .ofReal (scaledBesselLength y b ^ (3 * 𝔰.r ^ 3 * f)) * ‖W t y‖ₑ ≤ A y

  le_bound (y : 𝔰.G₁) : A y ≤ a

  bound_ne_top : a ≠ ⊤

  bound_mul_lintegral_le :
    a * ∫⁻ y : 𝔰.G₁, A y ∂besselQuotMeasure ≤ .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I

structure IsCutPair (b : ℝ) (f : ℕ) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)) : Prop where

  isBesselFunction (t : FullOrCut) : IsBesselFunction rep (W t)

  integrable : Integrable (W .full) besselQuotMeasure

  lintegral_sq_full_eq : ∫⁻ y : 𝔰.G₁, ‖W .full y‖ₑ ^ 2 ∂besselQuotMeasure = card I

  lintegral_sq_cut_le : ∫⁻ y : 𝔰.G₁, ‖W .cut y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I

  inCut_of_ne_zero (y : 𝔰.G₁) : W .cut y ≠ 0 → InCut y b

  lintegral_sq_sub_le : ∫⁻ y : 𝔰.G₁, ‖W .cut y - W .full y‖ₑ ^ 2 ∂besselQuotMeasure ≤
    .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I

  lt_besselLength_of_ne (y : 𝔰.G₁) :
    W .cut y ≠ W .full y → b ^ (6 * 𝔰.n + 2) / 2 < besselLength y

  exists_majorant : ∃ (A : 𝔰.G₁ → ENNReal) (a : ENNReal), IsDecayMajorant b f W A a

variable (𝔰)

structure BesselSystem (b : ℝ) (f : ℕ) where

  Index : Type

  [fintype : Fintype Index]
  [decEq : DecidableEq Index]

  [nonempty : Nonempty Index]

  besselFn : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ Index)

  deg : ℝ

  deg_pos : 0 < deg

  rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup Index ℂ

  isCutPair : IsCutPair b f rep besselFn

  irreducible (M : Matrix Index Index ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h).1) → M ∈ range (scalar Index)

  hasSchurBound : ∀ P ≥ b ^ 5, HasSchurBound (besselFn FullOrCut.full) rep P
    (ENNReal.ofReal deg⁻¹ * card Index)

  eight_mul_rank_le : 8 * 𝔰.r ≤ b

  bandLimit : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ

  hasLocalBounds : HasLocalBounds b (besselFn .cut) deg bandLimit

attribute [instance] BesselSystem.fintype BesselSystem.decEq BesselSystem.nonempty

end BesselSystem

end New

end
