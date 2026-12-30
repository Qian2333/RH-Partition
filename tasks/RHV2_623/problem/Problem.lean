import New.Spanning.RemainingTerms.ColumnLattice
import New.Spanning.RemainingTerms.FrameParts
import New.Spanning.RemainingTerms.LinkLattice
import New.Spanning.RemainingTerms.SchurTest

namespace New.Filling

open MeasureTheory Matrix Fintype RealPlace ENNReal Real Pointwise Fin
  DoubleCoset AddSubgroup Finset LinearMap
open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible] {j : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}

omit [S.IsAdmissible] in

lemma HasCellRank.of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
    (h_rank : S.HasCellRank j γ) : S.HasCellRank j δ := by sorry

omit [S.IsAdmissible] in

lemma frameProducts_eq_of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) :
    S.frameProducts δ = S.frameProducts γ := by sorry

omit [S.IsAdmissible] in

lemma termsOver.of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
    (h_over : γ ∈ S.termsOver c s c') : δ ∈ S.termsOver c s c' := by sorry

omit [S.IsAdmissible] in

lemma col_frameMiddle_sub_mem {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) (i : 𝔰.MiddleIndex) :
    (frameMiddle (S.translateByClassReps c c' δ) - frameMiddle (S.translateByClassReps c c' γ))ᴴ.col
      i ∈
      S.ideleM • colLattice (Ô E)
        (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ := by sorry

variable [HasPrimitiveRoot5040 E]

section

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible]

lemma realFrameGram_ratToInf_congr {δ : S.G E} (hδ : S.frameProducts δ = S.frameProducts γ)
    {v : InfinitePlace E} : realFrameGram (S.ratToInf δ v) = realFrameGram (S.ratToInf γ v) := by sorry

lemma realFrameGram_inv_mul_ratToInf {u : 𝔰.G₁} (hu : u ∈ besselU0) {δ : S.G E}
    (hδ : S.frameProducts δ = S.frameProducts γ) {v : InfinitePlace E} :
    realFrameGram (u⁻¹ * S.ratToInf δ v) = realFrameGram (S.ratToInf γ v) := by sorry

lemma norm_det_submatrix_realFrameGram (v : InfinitePlace E) :
    ‖((realFrameGram (S.ratToInf γ v)).submatrix (castLE j.is_le) (castLE j.is_le)).det‖ =
      (|S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)) ^ 2 / S.N ^ j.1 *
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by sorry

lemma HasCellRank.norm_det_subframeBlock (h_rank : S.HasCellRank j γ) (v : InfinitePlace E) :
    ‖(subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det‖ =
      (|S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)) ^ 2 / S.N ^ j.1 *
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by sorry

lemma col_conjTranspose_mul_mem {m m' n : Type} [Fintype m] [DecidableEq m]
    {M : Matrix m n (𝔸f E)} {P : Matrix m' m (𝔸f E)} (hP : IsIntMatrix (Ô E) P)
    {K : Submodule (Ô E) (n → 𝔸f E)} (hM : ∀ r : m, Mᴴ.col r ∈ K) (i : m') :
    (P * M)ᴴ.col i ∈ K := by sorry

variable (S j)

abbrev initialIsotropicIndex : Fin (min 𝔰.ϱ j) ↪ Fin 𝔰.ϱ := castLEEmb (min_le_left 𝔰.ϱ j)

noncomputable def shiftScaling (v : InfinitePlace E) :
    Matrix (Fin (min 𝔰.ϱ j)) (Fin (min 𝔰.ϱ j)) ℂ :=
  diagonal fun l ↦ S.M / S.basisScale v (.inl (initialIsotropicIndex j l))

noncomputable def eichlerShift (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ)
    (v : InfinitePlace E) : 𝔰.G₁ :=
  unipotentOf (inclMatrix ℂ (initialIsotropicIndex j) * ((S.shiftScaling j v)ᴴ * of (x v)), 0)

noncomputable def kernelBound (γ : S.G E) (v : InfinitePlace E) : ℝ :=
  ‖(S.shiftScaling j v).det‖⁻¹ ^ (2 * 𝔰.k) *
    ((2 * S.frameBoxRadius ^ 2) ^ ((min 𝔰.ϱ j + 1) * min 𝔰.ϱ j) *
      (2 ^ (min 𝔰.ϱ j + 1) * (S.b ^ (6 * 𝔰.n + 2)) ^ (2 * (j - min 𝔰.ϱ j))) ^ 𝔰.k /
      ‖(subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det‖ ^
        (𝔰.k + min 𝔰.ϱ j))

variable {S j}

def IsLatticeTranslate (c : S.Classes) (γ p₀ p : S.G E) (l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E) :
    Prop :=
  IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l) ∧
    (frameImage (p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (p₀ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ +
        fromRows (fromRows (S.M • (l * (isotropicRows (S.frameProducts γ)).submatrix
          (initialIsotropicIndex j) id)) 0) 0

@[fun_prop]
lemma measurable_eichlerShift : Measurable (S.eichlerShift j) := by sorry

lemma eichlerShift_mem (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) (v : InfinitePlace E) :
    S.eichlerShift j x v ∈ besselU0 := by sorry

lemma IsLatticeTranslate.frameX₀Part_eq {p p₀ : S.G E} {q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hq : IsLatticeTranslate c γ p₀ p q) (v : InfinitePlace E) :
    frameX₀Part (S.ratToInf p v) = frameX₀Part (S.ratToInf p₀ v) +
      ((S.shiftScaling j v)ᴴ * of (conjColumnsAtInfinity E 𝔰 (Fin (min 𝔰.ϱ j)) q v))ᴴ *
        (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j)
          id := by sorry

lemma frameX₀Part_eichlerShift_inv_mul {p p₀ : S.G E} (hp : S.frameProducts p = S.frameProducts γ)
    (hp₀ : S.frameProducts p₀ = S.frameProducts γ) {q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hq : IsLatticeTranslate c γ p₀ p q) (v : InfinitePlace E) {u : 𝔰.G₁} (hu : u ∈ besselU0)
    (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) :
    frameX₀Part ((u * S.eichlerShift j x v)⁻¹ * S.ratToInf p v) =
      frameX₀Part (u⁻¹ * S.ratToInf p₀ v) +
        ((S.shiftScaling j v)ᴴ * of ((conjColumnsAtInfinity E 𝔰 (Fin (min 𝔰.ϱ j)) q + x) v))ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j)
            id := by sorry

lemma frameMiddle_translateByClassReps_sub {p p' : S.G E}
    (hZ : S.frameProducts p' = S.frameProducts p) :
    frameMiddle (S.translateByClassReps c c' p') - frameMiddle (S.translateByClassReps c c' p) =
      S.classCoordX₀ c * finAdeleMatrix
        (frameMiddle (p' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) -
          frameMiddle (p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₁ := by sorry

end

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.det_subframeBlock_ne_zero (h_rank : S.HasCellRank j γ) (v : InfinitePlace E) :
    (subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det ≠ 0 := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

lemma HasCellRank.exists_isLatticeTranslate (h_rank : S.HasCellRank j γ) {p₀ p : S.G E}
    (hZ₀ : S.frameProducts p₀ = S.frameProducts γ) (hZ : S.frameProducts p = S.frameProducts γ)
    (h_rows : ∀ r : 𝔰.MiddleIndex,
      (frameMiddle (S.translateByClassReps c c' p) - frameMiddle
        (S.translateByClassReps c c' p₀))ᴴ.col r ∈
        S.ideleM • colLattice (Ô E)
          (finAdeleMatrix ((isotropicRows (S.frameProducts γ)).submatrix (initialIsotropicIndex j)
            id))ᴴ) :
    ∃ l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E, IsLatticeTranslate c γ p₀ p l := by sorry

omit [S.IsAdmissible] in

lemma tsum_orbit_le_of_isLatticeTranslate (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (w : S.G E → ℝ≥0∞) (bound : ℝ≥0∞)
    (h_coset : ∀ B : Set (S.G E), B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') →
      ∀ p₀ ∈ B, ∀ l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E,
        (∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p)) → ∑' p : B, w p ≤ bound) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'), w p ≤
      .ofReal (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) ^ 𝔰.k) * bound := by sorry

lemma tsum_schurWeight_fibre_le {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p))
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (h_over : γ ∈ S.termsOver c s c')
    (q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E) {i : ℕ} {C : ℝ≥0∞}
    (hC : ∀ p ∈ B, l p = q →
      ∏ v : NumberField.InfinitePlace E,
        ENNReal.ofReal ((volumeRatio (S.ratToInf p v) (y v))⁻¹ ^ (𝔰.k + i)) ≤ C) :
    ∑' p : {p ∈ B | l p = q}, S.schurWeight c' p i y ≤ .ofReal S.tailScale * C := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.exists_majorant_lintegral_le_kernelBound (h_rank : S.HasCellRank j γ)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) {g₀ : 𝔰.G₁}
    (hg₀_gram : realFrameGram g₀ = realFrameGram (S.ratToInf γ v))
    (hg₀_pair : NormOnePairOccursFrom j g₀) :
    ∃ φ : (Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) → ℝ≥0∞, Measurable φ ∧
      ∫⁻ A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ A ≤ .ofReal (S.kernelBound j γ v) ∧
      ∀ (g : 𝔰.G₁) (A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ),
        realFrameGram g = realFrameGram (S.ratToInf γ v) → NormOnePairOccursFrom j g →
        frameX₀Part g = frameX₀Part g₀ + ((S.shiftScaling j v)ᴴ * of A)ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j) id →
        .ofReal ((volumeRatio g (y v))⁻¹ ^ (𝔰.k + min 𝔰.ϱ j)) ≤ φ A := by sorry

lemma exists_tsum_schurWeight_le {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    (hp₀ : p₀ ∈ B) {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p)) {u y : NumberField.InfinitePlace E → 𝔰.G₁}
    (hu : ∀ v : NumberField.InfinitePlace E, u v ∈ besselU0)
    (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ) (hy : y ∈ S.boxedPoints) :
    ∃ φ : (NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) → ℝ≥0∞, Measurable φ ∧
      ∫⁻ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ x ≤
        ∏ v : NumberField.InfinitePlace E, .ofReal (S.kernelBound j γ v) ∧
      ∀ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ,
        ∑' p : B, S.schurWeight c' p (min 𝔰.ϱ j) (u * S.eichlerShift j x * y) ≤
          .ofReal S.tailScale * ∑' w : S.columnLattice (Fin (min 𝔰.ϱ j)) c, φ (w +ᵥ x) := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

lemma norm_det_shiftScaling (v : NumberField.InfinitePlace E) :
    ‖(S.shiftScaling j v).det‖ =
      (S.M * √S.N) ^ min 𝔰.ϱ j / |S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma kernelBound_le (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) (v : NumberField.InfinitePlace E) :
    S.kernelBound j γ v ≤
      ((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ min 𝔰.ϱ j *
        ((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ) /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
lemma kernelBound_nonneg (hb : 0 ≤ S.b) (v : NumberField.InfinitePlace E) :
    0 ≤ S.kernelBound j γ v := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma prod_kernelBound_le (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∏ v : NumberField.InfinitePlace E, S.kernelBound j γ v ≤
      S.tailScale * (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (√(S.minorNorm j γ))⁻¹ ^ 𝔰.k := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

lemma tsum_schurWeight_ratToInf_mul {i : ℕ} {u : S.G E} (hu : u ∈ S.classUnipotent₀ c)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurWeight c' p i (S.ratToInf u * y) =
      ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurWeight c' p i y := by sorry

set_option synthInstance.maxHeartbeats 200000 in

lemma tsum_schurIntegral_le (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurIntegral c c' δ (min 𝔰.ϱ j) ≤
      .ofReal (S.unipotentCovolume * (card S.BesselCoord * S.tailScale ^ 2 *
        (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) / √(S.minorNorm j γ)) ^ 𝔰.k)) := by sorry

theorem sq_tsum_amplitudeMajorant_doubleCoset_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) :
    (∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ) ^ 2 ≤
      .ofReal ((S.unipotentCovolume * card S.BesselCoord * S.tailScale ^ 2 *
          (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)) ^ 2 *
        (S.N ^ numInfPlaces E / S.minorGauge j c c' γ) ^ 𝔰.k) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment (hj : j ≠ 0) :
    S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j := by sorry

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in

lemma b_pow_div_M_sq_le : S.b ^ 13 / (S.M : ℝ) ^ 2 ≤ (S.b ^ 4 * S.M)⁻¹ := by sorry

lemma tsum_amplitudeMajorant_orbit_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0)
    (h_disc_le : S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm j γ) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ ≤
      .ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ)) := by sorry

end New.Filling
