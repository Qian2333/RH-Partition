import New.Spanning.Unfolding.Link

noncomputable section

section LinkLifts

open Matrix Module ComplexOrder Fintype RingHom Finset Algebra

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {σ τ : Type}

lemma liouville_gram [Fintype σ] [Fintype τ]
    [DecidableEq σ] [HasPrimitiveRoot5040 E] {Q : Matrix τ τ E}
    (hQ : ∀ w : NumberField.InfinitePlace E, (Q.map (Φ w)).PosDef) (a b : Matrix τ σ E)
    (v v' : GL σ (𝔸f E)) (h_det : (aᴴ * Q * b).det ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (h_index :
      let δ : 𝔸f E := (v.valᴴ * (finAdeleMatrix (aᴴ * Q * b) * v'.val)).det
      IsUnit δ → x ≤ genIndex δ) :
    x ^ 2 ≤ genIndex v.val.det ^ 2 *
        (|↑(Algebra.norm ℚ (aᴴ * Q * a).det)| * |↑(Algebra.norm ℚ (bᴴ * Q * b).det)| *
          genIndex v'.val.det ^ 2) := by sorry

lemma gram_linkMatrix_mul {S : Filling E 𝔰} {γ γ' : S.G E} {t : Matrix 𝔰.BesselIndex σ E}
    {t' : Matrix 𝔰.BesselIndex τ E} (ht : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (ht' : (isotropicFramePair γ')ᴴ * S.ratGram * t' = 0) (a b : E) :
    (linkMatrix γ * t)ᴴ * (a • S.ratMiddle E).fromBlocks 0 0 (-b • S.ratMiddle E) *
        (linkMatrix γ' * t') =
      a • (tᴴ * S.ratGram * t') - b • (tᴴ * S.ratGram * ((γ * γ'⁻¹).val.val * t')) := by sorry

lemma gram_linkForm_eq_zero_of_le_link [Fintype τ] [DecidableEq τ] {S : Filling E 𝔰} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} [Fintype σ]
    {u : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E}
    (hv : colSpan v ≤ link γ) (hu : colSpan u ≤ link γ) : vᴴ * S.linkForm * u = 0 := by sorry

variable [Fintype τ] [DecidableEq τ] (S : Filling E 𝔰) (c : S.Classes) {c' : S.Classes} {γ : S.G E}
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E)
  (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)

def linkMetric : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) E :=
  (2⁻¹ : E) • (S.ratMiddle E).fromBlocks 0 0 (S.ratMiddle E) +
    (S.N : E)⁻¹ • ((zRowBlockDiagonal (S.ratMiddle E))ᴴ * zRowBlockDiagonal (S.ratMiddle E))

def linkDiscSq (e : GL τ (𝔸f E)) : ℝ :=
  |↑(Algebra.norm ℚ (vᴴ * S.linkMetric * v).det)| * genIndex e.val.det ^ 2

variable {S} (γ) {R : Type*} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G)

lemma framePair_last_eq_zRowBlockDiagonal_mul :
    ((framePair k).submatrix id
        (Sum.map (fun _ : Unit ↦ 𝔰.top) fun _ : Unit ↦ 𝔰.top))ᴴ * T.splitGram =
      zRowBlockDiagonal T * linkMatrix k := by sorry

lemma classCoord_eq_fromBlocks :
    S.classCoord c =
      fromBlocks 1 0 0 (((S.classCoordX₀ c).fromCols (fromRows 0 1)).fromBlocks 0 0 1) := by sorry

def HasIntegralLifts (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)) : Prop :=
  ∃ ρ : Type, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)),
    (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
    IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w) ∧
    finAdeleMatrix (linkMatrix γ * t) * w = m

lemma gram_classCoordX₀ : (S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c = 1 := by sorry

omit [Fintype τ] [DecidableEq τ] in

lemma classCoord_gram :
    (S.classCoord c * finAdeleMatrix t)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
        (S.classCoord c * finAdeleMatrix t') =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by sorry

variable [Fintype σ] {c γ v t t' k}

lemma linkMetric_eq_smul_fromBlocks :
    S.linkMetric = (2⁻¹ : E) • fromBlocks S.positiveGram 0 0 S.positiveGram := by sorry

lemma linkMetric_posDef (w : NumberField.InfinitePlace E) : (S.linkMetric.map (Φ w)).PosDef := by sorry

open Sum in

lemma dotProduct_linkMetric_mulVec (p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) :
    star p ⬝ᵥ S.linkMetric *ᵥ q =
      2⁻¹ * (star (linkSource E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 q +
        star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkTarget E 𝔰 q) := by sorry

theorem linkMetric_form_of_mem_link {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (hq : q ∈ link γ) :
    star p ⬝ᵥ S.linkMetric *ᵥ q =
      star (linkSource E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 q := by sorry

lemma det_gram_linkMetric_ne_zero (h : HasLeftInv v) : (vᴴ * S.linkMetric * v).det ≠ 0 := by sorry

omit [CMType E] in

lemma card_eq_finrank_colSpan {v : Matrix σ τ E} (h : HasLeftInv v) :
    Fintype.card τ = Module.finrank E (colSpan v) := by sorry

lemma classCoord_mul_framePair :
    S.classCoord c * finAdeleMatrix (framePair γ) = framePair (S.translateByClassReps c c' γ) := by sorry

lemma classCoord_mul_isotropicFramePair :
    S.classCoord c * finAdeleMatrix (isotropicFramePair γ) =
      isotropicFramePair (S.translateByClassReps c c' γ) := by sorry

lemma framePair_translateByClassReps_mul_classCoord {S : Filling E 𝔰} {ι ρ : Type} [Fintype ι]
    [Fintype ρ] (c c' : S.Classes) (γ : S.G E) (g : ι → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1))
    (t : Matrix 𝔰.BesselIndex ρ E) :
    ((framePair (S.translateByClassReps c c' γ)).submatrix id g)ᴴ *
      (S.latticeMiddle (𝔸f E)).splitGram *
        (S.classCoord c * finAdeleMatrix t) =
      finAdeleMatrix (((framePair γ).submatrix id g)ᴴ * S.ratGram * t) := by sorry

lemma isIntMatrix_framePair {O : Subring R} (hk : IsIntMatrix O k.val.val) :
    IsIntMatrix O (framePair k) := by sorry

end New.Filling

end LinkLifts

section GaugeDefs

open NumberField Matrix Fin Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section

variable (S : Filling E 𝔰) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (c : S.Classes)
  (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) (k : S.GFin)

abbrev IndexBelow : Type := {a : Fin 𝔰.ϱ // a.val < j}

abbrev isotropicRows : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) R := Z.submatrix (castSucc (n := 𝔰.ϱ)) id

def paddedLeading [CommRing R] : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  of fun a b ↦ if a.1 < ↑j then Z a b else if a = b then 1 else 0

@[simp]
lemma det_paddedLeading [CommRing R] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R} :
    (paddedLeading j Z).det = leadingMinor Z j := by sorry

abbrev frameMiddle (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
    Matrix 𝔰.MiddleIndex (Fin (𝔰.ϱ + 1)) R :=
  (frameImage (R := R) (𝔰 := 𝔰) γ).toRows₂.toRows₁

def latticeDisc : Submodule E (𝔰.κ → E) → ℝ := sublatticeDiscriminant (S.gram_classCoordX₀ c)

def isotropicRowsIndex : ℕ :=
  submoduleIndex
    (colLattice (Ô E)
      (submatrix ((S.latticeMiddle (𝔸f E)).frameGram k) (fun a : IndexBelow j ↦ a.1.castSucc) id)ᴴ)
    (colLattice (Ô E) (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ)

def torsionIndex : ℕ :=
  submoduleIndex (colLattice (Ô E) (isotropicFramePair k))
    (intVectors (Ô E) 𝔰.BesselIndex ⊓ (colSpan (isotropicFramePair k)).restrictScalars (Ô E))

def minorNorm (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) : ℝ :=
  |(Algebra.norm ℚ (leadingMinor (S.frameProducts γ) j) : ℝ)| /
    S.N ^ (2 * (j - 𝔰.ϱ) * numInfPlaces E)

abbrev subframeIndices (j : Fin (𝔰.ϱ + 2)) : Finset (Fin (𝔰.ϱ + 1)) :=
  {a : Fin (𝔰.ϱ + 1) | a.val < j.val ∨ a = 𝔰.top}

def subframeMinor (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) : E :=
  ((S.frameProducts γ).submatrix ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))
    ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))).det

def minorGauge (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ : S.G E) : ℝ :=
  |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| /
    (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) * S.isotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.N ^ numInfPlaces E)

def maxGauge (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ : S.G E) : ℝ :=
  max (S.minorGauge j c c' γ) (S.termDiscNorm γ)

def IsNearRepresentative (c c' : S.Classes) (γ : S.G E) : Prop :=
  S.IsNear γ ∧ (DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ c') γ).out = γ

def IsNearTermAt (c : S.Classes) (t : S.reducedImage besselS) (p : S.Classes × S.G E) : Prop :=
  (S.IsNearRepresentative c p.1 p.2 ∧ ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2) ∧
    ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 ∧ (Subgroup.groupEquivQuotientProdSubgroup s).2 = t

omit [HasPrimitiveRoot5040 E] in

lemma isotropicRowsIndex_top : S.isotropicRowsIndex ⊤ k = 1 := by sorry

end

section

omit [HasPrimitiveRoot5040 E]

lemma HasCellRank.minorNorm_pos {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : 0 < S.minorNorm j γ := by sorry

lemma HasCellRank.inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : S.HasCellRank j γ⁻¹ := by sorry

lemma HasCellRank.paddedLeading_mul_inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) :
    paddedLeading j (S.frameProducts γ) * (paddedLeading j (S.frameProducts γ))⁻¹ = 1 := by sorry

lemma HasCellRank.exists_shared_frame_vector {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {b : Fin (𝔰.ϱ + 1)} (hjb : j.val ≤ b.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ w =
      frameImage γ.val.val *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ b := by sorry

lemma HasCellRank.unique {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {j' : Fin (𝔰.ϱ + 2)} (h' : S.HasCellRank j' γ) : j = j' := by sorry

end

end New.Filling

end GaugeDefs

section FrameForm

open Matrix

lemma New.Filling.isotropicRows_conjTranspose_mul_eq {R σ : Type*} [CommRing R] [StarRing R]
    {𝔰 : Shape} {T : 𝔰.Form R} {k : T.G} {n : Matrix 𝔰.BesselIndex σ R}
    (h_isotropic : (isotropicFramePair k)ᴴ * T.splitGram * n = 0)
    (h_z : zRowBlockDiagonal T * linkMatrix k * n = 0) :
    (isotropicRows (T.frameGram k))ᴴ * -n.toRows₁ =
      (frameMiddle k.val.val)ᴴ * T * n.toRows₂.toRows₁ := by sorry

end FrameForm

section LastRow

open Matrix Fin

lemma New.det_updateRow_of_mulVec_eq_single {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : Matrix n n R} {i : n} {y : n → R} (hy : B *ᵥ y = Pi.single i 1) (r : n → R) :
    (B.updateRow i r).det = r ⬝ᵥ y * B.det := by sorry

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

lemma minorNorm_inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} :
    S.minorNorm j γ⁻¹ = S.minorNorm j γ := by sorry

lemma HasCellRank.abs_norm_det_updateRow_paddedLeading {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)}
    {γ : S.G E} [HasPrimitiveRoot5040 E] (h : S.HasCellRank j γ) :
    |(Algebra.norm ℚ ((paddedLeading j (S.frameProducts γ)).updateRow 𝔰.top
        (S.frameProducts γ 𝔰.top)).det : ℝ)| =
      S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ := by sorry

lemma HasCellRank.abs_norm_subframeMinor {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) :
    |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| = S.N ^ (2 * numInfPlaces E) * S.minorNorm j
      γ := by sorry

theorem HasCellRank.subframeMinor_ne_zero {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) : S.subframeMinor j γ ≠ 0 := by sorry

lemma HasCellRank.minorGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.minorGauge j c c' γ = S.N ^ numInfPlaces E * S.minorNorm j γ /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by sorry

lemma HasCellRank.maxGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.maxGauge j c c' γ = (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by sorry

end New.Filling

end LastRow

end
