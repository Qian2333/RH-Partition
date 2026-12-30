import New.Spanning.RemainingTerms.BorderedDeterminant

namespace New.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

abbrev IndexNotBelow (j : Fin (𝔰.ϱ + 2)) : Type := {a : Fin 𝔰.ϱ // ¬a.1 < j}

abbrev lastPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G) :
    Matrix 𝔰.BesselIndex (Unit ⊕ Unit) R :=
  (framePair k).submatrix id (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top)

noncomputable def eStarCols (R : Type) [CommRing R] (j : Fin (𝔰.ϱ + 2)) :
    Matrix 𝔰.BesselIndex (IndexNotBelow j) R :=
  (diagonal 1).submatrix id (inr ∘ inr ∘ sumCompl (fun a : Fin 𝔰.ϱ ↦ a.1 < j) ∘ inr)

structure IsOrthogonalLift (j : Fin (𝔰.ϱ + 2)) (γ : S.G E)
    (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)
    (u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E) : Prop where

  orthogonal : (isotropicFramePair γ)ᴴ * S.ratGram * u = 0

  linkMatrix_mul : linkMatrix γ * u = fromCols 0 v

  dual : (eStarCols E j)ᴴ * S.ratGram * u = fromCols 1 0

lemma HasCellRank.exists_isotropic_inter_vector (hj : S.HasCellRank j γ) (d : Fin 𝔰.ϱ → E) :
    ∃ x y : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
      (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a) ∧
      γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y := by sorry

lemma exists_orthogonal_lift [Fintype τ] [DecidableEq τ] (hj : S.HasCellRank j γ)
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hL : colSpan v = link γ) :
    ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E, IsOrthogonalLift j γ v u := by sorry

section OrthogonalLift

variable {τ : Type} {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E}

lemma IsOrthogonalLift.apply_inl (hu : IsOrthogonalLift j γ v u) (i : IndexNotBelow j) :
    (∀ a : IndexNotBelow j, u (inl i.val) (inl a) = if i = a then 1 else 0) ∧
      ∀ b : τ, u (inl i.val) (inr b) = 0 := by sorry

lemma IsOrthogonalLift.orthogonal_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₁ = 0 := by sorry

lemma IsOrthogonalLift.linkMatrix_mul_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    linkMatrix γ * u.toCols₁ = 0 := by sorry

lemma IsOrthogonalLift.toCols₁_eq_fromRows (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ = fromRows u.toCols₁.toRows₁ 0 := by sorry

lemma IsOrthogonalLift.conjTranspose_isotropicRows_mul_eq_zero (hu : IsOrthogonalLift j γ v u) :
    (isotropicRows (S.frameProducts γ))ᴴ * u.toCols₁.toRows₁ = 0 := by sorry

lemma IsOrthogonalLift.toCols₁_mul_framePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * framePair γ = 0 := by sorry

lemma IsOrthogonalLift.toCols₁_mul_self (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u = 0 := by sorry

lemma IsOrthogonalLift.gram_add_border (hu : IsOrthogonalLift j γ v u) :
    u.toCols₂ᴴ * S.ratGram * u.toCols₂ + (S.N⁻¹ : E) •
        (((lastPair γ)ᴴ * S.ratGram * u.toCols₂)ᴴ * ((lastPair γ)ᴴ * S.ratGram * u.toCols₂)) =
      vᴴ * S.linkMetric * v := by sorry

end OrthogonalLift

abbrev listPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (j : Fin (𝔰.ϱ + 2)) (k : T.G) :
    Matrix 𝔰.BesselIndex (IndexBelow j ⊕ IndexBelow j) R :=
  (isotropicFramePair k).submatrix id (.map Subtype.val Subtype.val)

lemma abs_norm_det_gram_eq_abs_norm_subframeMinor_sq :
    |(norm ℚ ((fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
        fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)).det : ℝ)| =
      |(norm ℚ (S.subframeMinor j γ) : ℝ)| ^ 2 := by sorry

section Index

variable {k : S.GFin} {σ μ : Type} [Fintype σ] [Fintype μ] [DecidableEq μ]
  {ι : Matrix 𝔰.BesselIndex σ (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)}

lemma submoduleIndex_colLattice_dvd_preimageLattice {μ : Type} [Fintype μ] [DecidableEq μ]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {M : Matrix μ α (𝔸f E)} {P : Matrix μ β (𝔸f E)}
    (h_span : ∀ x : β, P.col x ∈ colSpan M) :
    submoduleIndex (colLattice (Ô E) M)
        (intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)) ∣
      submoduleIndex (intVectors (Ô E) α) (preimageLattice (Ô E) M) := by sorry

lemma toRows₂_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₂ =
      fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 := by sorry

lemma toRows₁_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₁ =
      fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ := by sorry

lemma torsionIndex_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (isotropicFramePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k)) :
    S.torsionIndex k ∣ submoduleIndex (colLattice (Ô E) (q * isotropicFramePair k))
      (intVectors (Ô E) μ ⊓ (colSpan (q * isotropicFramePair k)).restrictScalars (Ô E)) := by sorry

lemma isotropicRowsIndex_mul_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (framePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k))
    (h_span : ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k)) :
    S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
        (preimageLattice (Ô E) (q * listPair j k)) := by sorry

end Index

end New.Filling
