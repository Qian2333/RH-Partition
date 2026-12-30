import New.Spanning.RemainingTerms.Discriminants
import New.Spanning.RemainingTerms.OrthogonalLifts
import New.Spanning.Unfolding.ReducedPoints

namespace New.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

lemma IsOrthogonalLift.exists_basis_orthogonal {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u) :
    ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E), HasLeftInv (fromCols u.toCols₁ y) ∧
      u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
      card 𝔰.BesselIndex = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) := by sorry

section Classes

variable {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {μ : Type} [Fintype μ] [DecidableEq μ]
  {a : GL (IndexNotBelow j) (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)} {ρ ρ' : Type}
  {t : Matrix 𝔰.BesselIndex ρ E} {t' : Matrix 𝔰.BesselIndex ρ' E}

variable (c q) in

noncomputable abbrev classOf (t : Matrix 𝔰.BesselIndex ρ E) : Matrix μ ρ (𝔸f E) :=
  q * (S.classCoord c * finAdeleMatrix t)

lemma classCoord_orthogonal (ht : u.toCols₁ᴴ * S.ratGram * t = 0)
    (a : GL (IndexNotBelow j) (𝔸f E)) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t) = 0 := by sorry

lemma gram_classOf
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (ht : u.toCols₁ᴴ * S.ratGram * t = 0) (ht' : u.toCols₁ᴴ * S.ratGram * t' = 0) :
    (classOf c q t)ᴴ * (Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B) * classOf c q t' =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by sorry

lemma IsOrthogonalLift.toCols₁_mul_toCols₂ (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := by sorry

lemma IsOrthogonalLift.toCols₁_mul_isotropicFramePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 := by sorry

lemma IsOrthogonalLift.toCols₁_mul_lastPair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 := by sorry

lemma classCoord_mul_listPair :
    S.classCoord c * finAdeleMatrix (listPair j γ) = listPair j (S.translateByClassReps c c' γ) := by sorry

lemma IsOrthogonalLift.exists_mul_classOf_eq_and_linkMatrix_mul_eq [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q) :
    ∃ w : Matrix (IndexNotBelow j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w ∧
      finAdeleMatrix (linkMatrix γ * u) * w = finAdeleMatrix v := by sorry

lemma IsOrthogonalLift.col_mem_colLattice_isotropicFramePair {τ : Type} {S : Filling E 𝔰}
    {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {a : GL (IndexNotBelow j) (𝔸f E)}
    (hu : IsOrthogonalLift j γ v u)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)) (k : S.GFin)
    (x : IndexNotBelow j) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val).col x ∈
      colLattice (Ô E) (isotropicFramePair k) := by sorry

lemma IsOrthogonalLift.gram_classOf_add_border (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hN : (S.N : E) ≠ 0) :
    let J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
    let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
    (classOf c q u.toCols₂)ᴴ * (J₀ + (principalIdele (.mk0 (S.N : E) hN))⁻¹ •
        (J₀ * p * pᴴ * J₀)) * classOf c q u.toCols₂ =
      finAdeleMatrix (vᴴ * S.linkMetric * v) := by sorry

lemma IsOrthogonalLift.linkDiscSq_mul_sq_eq [HasPrimitiveRoot5040 E] [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u) (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hj : S.HasCellRank j γ) (hk : IsIntMatrix (Ô E) (framePair (S.translateByClassReps c c' γ)))
    (h_rank : card μ = card (IndexBelow j ⊕ IndexBelow j) + card τ) {e : GL τ (𝔸f E)}
    (h_prim : IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val)) :
    let F : Matrix μ (IndexBelow j ⊕ IndexBelow j) (𝔸f E) :=
      q * listPair j (S.translateByClassReps c c' γ)
    let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
      (preimageLattice (Ô E) F)
    S.linkDiscSq v e * latticeIndex ^ 2 = S.minorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
        (q * isotropicFramePair (S.translateByClassReps c c' γ)).col x ∈ colSpan F := by sorry

end Classes

variable [Fintype τ]

lemma exists_lifts_linkDiscSq_le [HasPrimitiveRoot5040 E] [DecidableEq τ]
    {t : S.ResidueGL} (hγ : γ ∈ S.termsOver c t c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hv : HasLeftInv v) (hL : colSpan v = link γ) :
    let k : S.GFin := S.translateByClassReps c c' γ
    let w : ℝ := S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k
    ∃ e : GL τ (𝔸f E),
      HasIntegralLifts c γ (finAdeleMatrix v * e.val) ∧
      S.linkDiscSq v e * w ^ 2 ≤ S.minorNorm j γ ^ 2 ∧
      w ≠ 0 := by sorry

lemma isotropicRowsIndex_mul_torsionIndex_ne_zero [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    S.isotropicRowsIndex j (S.translateByClassReps c c' γ) * S.isotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.torsionIndex (S.translateByClassReps c c' γ) ≠ 0 := by sorry

lemma isotropicRowsIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ) := by sorry

lemma isotropicRowsIndex_inv_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ := by sorry

lemma torsionIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.torsionIndex (S.translateByClassReps c c' γ) := by sorry

lemma maxGauge_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.maxGauge j c c' γ := by sorry

variable (c γ) in

def HasLevelLifts (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)) : Prop :=
  ∃ ρ : Type, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)),
    (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
    IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w) ∧
    IsIntMatrix (Ô E) (S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * w).toRows₁) ∧
    finAdeleMatrix (linkMatrix γ * t) * w = m

section LevelLifts

variable {σ : Type} {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}

omit [Fintype τ] in

lemma HasLevelLifts.hasIntegralLifts (h_lift : HasLevelLifts c γ m) : HasIntegralLifts c γ m := by sorry

lemma HasLevelLifts.mul (h_lift : HasLevelLifts c γ m) {V : Matrix τ σ (𝔸f E)}
    (hV : IsIntMatrix (Ô E) V) : HasLevelLifts c γ (m * V) := by sorry

omit [Fintype τ] in

lemma HasLevelLifts.submatrix (h_lift : HasLevelLifts c γ m) (e : σ → τ) :
    HasLevelLifts c γ (m.submatrix id e) := by sorry

end LevelLifts

variable [DecidableEq τ]

section Index

variable {n l : Type} {M N K : Submodule (Ô E) (n → 𝔸f E)}

lemma submoduleIndex_ideleM_smul_eq {L L' : Submodule (Ô E) (n → 𝔸f E)}
    (h_index : submoduleIndex L' L ≠ 0) (h_le : L' ≤ L) :
    submoduleIndex (S.ideleM • L) L = submoduleIndex (S.ideleM • L') L' := by sorry

lemma submoduleIndex_inf (M N K : Submodule (Ô E) (n → 𝔸f E)) :
    submoduleIndex (N ⊓ K) M = submoduleIndex K (M ⊓ N) * submoduleIndex N M := by sorry

lemma submoduleIndex_inf_of_le (h_le : M ≤ N) : submoduleIndex (N ⊓ K) M = submoduleIndex K M := by sorry

lemma submoduleIndex_inf_comap [HasPrimitiveRoot5040 E] {L : Submodule (Ô E) (l → 𝔸f E)}
    (f : (n → 𝔸f E) →ₗ[Ô E] l → 𝔸f E) (h_le : M ≤ N) :
    submoduleIndex (N ⊓ L.comap f) M = submoduleIndex L (M.map f) := by sorry

end Index

lemma submoduleIndex_ideleM_smul_isotropicRows_dvd [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    submoduleIndex (S.ideleM • colLattice (Ô E) P) (colLattice (Ô E) P) ∣
      S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by sorry

omit [DecidableEq τ] [Fintype τ] in

lemma IsOrthogonalLift.eq_mul_of_isotropicRows_mul_eq_zero {σ : Type}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u)
    (hj : S.HasCellRank j γ) {ω : Matrix (Fin 𝔰.ϱ) σ (𝔸f E)}
    (hω : (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * ω = 0) :
    ω = finAdeleMatrix u.toCols₁.toRows₁ * ω.submatrix (fun a : IndexNotBelow j ↦ a.1) id := by sorry

omit [Fintype τ] [DecidableEq τ] in

lemma hasLevelLifts_of_col_mem (hj : S.HasCellRank j γ) {ρ : Type} [Fintype ρ]
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w))
    (h_mem : ∀ b : τ, (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ *ᵥ
        (S.classCoord c * finAdeleMatrix t * w).toRows₁.col b ∈
      S.ideleM • colLattice (Ô E) (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ) :
    HasLevelLifts c γ (finAdeleMatrix (linkMatrix γ * t) * w) := by sorry

variable [HasPrimitiveRoot5040 E]

lemma exists_basis_mulVec_mem_ideleM_smul {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {m : Matrix (Fin 𝔰.ϱ) τ (𝔸f E)} (hm : IsIntMatrix (Ô E) m) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    ∃ B : GL τ (𝔸f E), IsIntMatrix (Ô E) B.val ∧
      (∀ b : τ, P *ᵥ (m *ᵥ B.val.col b) ∈ S.ideleM • colLattice (Ô E) P) ∧
      genIndex B.val.det ≤ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by sorry

theorem exists_hasLevelLifts_linkDiscSq_le {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hv : HasLeftInv v)
    (hL : colSpan v = link γ) :
    ∃ e : GL τ (𝔸f E), HasLevelLifts c γ (finAdeleMatrix v * e.val) ∧
      S.torsionIndex (S.translateByClassReps c c' γ) ^ 2 * S.linkDiscSq v e ≤
        (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.minorGauge j c c' γ /
          S.N ^ numInfPlaces E) ^ 2 := by sorry

end New.Filling
