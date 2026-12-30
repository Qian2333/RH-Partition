import New.Spanning.RemainingTerms.LinkLattice
import New.Spanning.RemainingTerms.LinkVectors

open Matrix Submodule Module Finset Fin Fintype Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰}

section

omit [HasPrimitiveRoot5040 E]

lemma zRowBlockDiagonal_mul_linkMatrix_mul_classCoord {ρ : Type} [Fintype ρ] (c c' : S.Classes)
    (γ : S.G E) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)) :
    zRowBlockDiagonal (S.latticeMiddle (𝔸f E)) * linkMatrix (S.translateByClassReps c c' γ) *
        (S.classCoord c * finAdeleMatrix t * w) =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) *
        (finAdeleMatrix (linkMatrix γ * t) * w) := by sorry

lemma isotropicFramePair_mul_classCoord_eq_zero {γ : S.G E} {ρ : Type} [Fintype ρ]
    (c c' : S.Classes) {t : Matrix 𝔰.BesselIndex ρ E}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0) (w : Matrix ρ τ (𝔸f E)) :
    (isotropicFramePair (S.translateByClassReps c c' γ))ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t * w) = 0 := by sorry

lemma toRows_classCoord_mul {γ : S.G E} {ρ : Type} [Fintype ρ] (c : S.Classes)
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)} {p : Matrix 𝔰.κ τ (𝔸f E)}
    (hp : (finAdeleMatrix (linkMatrix γ * t) * w).toRows₁ = fromRows p 0) :
    (S.classCoord c * finAdeleMatrix t * w).toRows₂.toRows₁ = S.classCoordX₀ c * p := by sorry

end

section

variable {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

lemma HasLevelLifts.exists_orthogonal_split [Fintype τ] [DecidableEq τ] {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} {f : GL (τ ⊕ Fin r) (𝔸f E)}
    (h_lift : HasLevelLifts c γ (finAdeleMatrix (fromCols m y) * f.val))
    (h_orth : mᴴ * S.linkMetric * y = 0) :
    ∃ (a : GL τ (𝔸f E)) (v : GL (Fin r) (𝔸f E)) (z : Matrix τ (Fin r) (𝔸f E)),
      HasLevelLifts c γ (finAdeleMatrix m * a.val) ∧
      HasLevelLifts c γ (finAdeleMatrix m * z + finAdeleMatrix y * v.val) ∧
      S.linkDiscSq m a * S.linkDiscSq y v = S.linkDiscSq (fromCols m y) f := by sorry

variable [Fintype τ] {s : S.ResidueGL} {x : ℕ}

lemma HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal (hs : S.Agrees s)
    (h_term : γ ∈ S.termsOver c s c') {r : ℕ}
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralLifts c γ w) {ρ : Fin r → Unit ⊕ Unit} (hx : x ≤ S.meetNorm s)
    (hρ : x ≠ 1 → ρ.Bijective)
    (h_unit : IsUnit ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ
      id).det) :
    x ≤ genIndex ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.abs_norm_minor_gram_linkVectors_mul_le (h_cell : S.HasCellRank j γ) {r : ℕ}
    (hr : r ≤ 1 + (j - 𝔰.ϱ)) {ρ : Fin r → Fin 2} (hρ : ρ.Injective) :
    |(Algebra.norm ℚ
        (((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix ρ ρ).det : ℝ)| *
        S.minorNorm j γ ^ 2 ≤
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by sorry

lemma minorNorm_sq_le_linkDiscSq_mul (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (hx : x ≤ S.meetNorm s) {r : ℕ} (hr_le : r ≤ 1 + (j - 𝔰.ϱ))
    (hr_eq : x ≠ 1 → r = 2) {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E}
    (hy_le : colSpan y ≤ link γ) (hy_inv : HasLeftInv (zRowBlockDiagonal (S.ratMiddle E) * y))
    (v : GL (Fin r) (𝔸f E)) {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralLifts c γ w)
    (h_forms : finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E) * y) * v.val) :
    x ^ 2 * S.minorNorm j γ ^ 2 ≤
      S.linkDiscSq y v * (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by sorry

lemma submoduleIndex_termLattice (V : Submodule E (𝔰.κ → E)) :
    submoduleIndex (S.termLattice c c' γ) (saturatedLattice (S.gram_classCoordX₀ c) V) =
      sublatticeIndex (S.gram_classCoordX₀ c) V
        ((frameMiddle (S.translateByClassReps c c' γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ
          *
          S.latticeMiddle (𝔸f E))
        (S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ)))ᴴ) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma toRows₁_mul_eq_fromRows_zero {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) (a : Matrix τ τ (𝔸f E)) :
    (finAdeleMatrix m * a).toRows₁ = fromRows (finAdeleMatrix m.toRows₁.toRows₁ * a) 0 := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma gram_linkMetric_eq_gram_toRows₁ {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) :
    mᴴ * S.linkMetric * m = m.toRows₁.toRows₁ᴴ * m.toRows₁.toRows₁ := by sorry

end

lemma HasLevelLifts.discriminant_sq_le {c : S.Classes} {γ : S.G E} {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} (hm : HasLeftInv m)
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0)
    {a : GL (Fin r) (𝔸f E)} (h_lift : HasLevelLifts c γ (finAdeleMatrix m * a.val))
    (c' : S.Classes) :
    let V : Submodule E (𝔰.κ → E) := colSpan m.toRows₁.toRows₁
    let L : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
      saturatedLattice (S.gram_classCoordX₀ c) V ⊓ S.termLattice c c' γ
    r = finrank E V ∧
      IsLatticeOfRank (finrank E V) L ∧
      discriminant (finrank E V) L ^ 2 ≤ S.linkDiscSq m a := by sorry

variable (S) in

structure LinkSplitting (c c' : S.Classes) (j : Fin (𝔰.ϱ + 2)) (x : ℕ) (γ γ' : S.G E) (i : ℕ) where

  CommonIndex : Type
  [fintypeCommonIndex : Fintype CommonIndex]

  commonCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) CommonIndex E

  complCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E

  complLattice : GL (Fin i) (𝔸f E)

  complShear : Matrix CommonIndex (Fin i) (𝔸f E)

  colSpan_common : colSpan commonCols = link γ ⊓ link γ'

  colSpan_compl_le : colSpan complCols ≤ link γ

  eq_zero_of_mulVec_mem : ∀ t : Fin i → E, complCols *ᵥ t ∈ link γ ⊓ link γ' → t = 0

  colSpan_fromCols : colSpan (fromCols commonCols complCols) = link γ

  hasIntegralLifts :
    HasIntegralLifts c γ
      (finAdeleMatrix commonCols * complShear + finAdeleMatrix complCols * complLattice.val)

  isLatticeOfRank_commonPart :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ')

  discriminant_sq_mul_le :
    (S.torsionIndex (S.translateByClassReps c c' γ) *
        discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') * x) ^ 2 *
      S.linkDiscSq complCols complLattice ≤ S.levelGauge j c c' γ ^ 2

section

omit [HasPrimitiveRoot5040 E]

lemma HasCellRank.finrank_link_inf_le {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    finrank E ↥(link γ ⊓ link γ') ≤ finrank E (commonLink γ γ') + (1 + (j - 𝔰.ϱ)) := by sorry

lemma HasCellRank.finrank_link_inf_eq_add_two {γ γ' : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (h_top : 𝔰.ϱ < j) (h_corank : S.linkCorank γ γ' = 0) :
    finrank E ↥(link γ ⊓ link γ') = finrank E (commonLink γ γ') + 2 := by sorry

omit [CMType E] in

lemma IsKernelExtension.card_add_eq_finrank [Fintype τ] {P : Type} [Fintype P] [DecidableEq τ]
    {A : Matrix τ P E} {x : Matrix P τ E} {L : Submodule E (P → E)} {r : ℕ} {y : Matrix P (Fin r) E}
    (h_ext : IsKernelExtension A x L y) : Fintype.card τ + r = finrank E L := by sorry

end

seal Finset.univ in

theorem nonempty_linkSplitting {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)} {s : S.ResidueGL}
    {x : ℕ} (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) (hx : x ≤ S.meetNorm s)
    (h_top : x ≠ 1 → 𝔰.ϱ < j) (h_corank : x ≠ 1 → S.linkCorank γ γ' = 0) :
    Nonempty (S.LinkSplitting c c' j x γ γ' (S.linkCorank γ γ')) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma HasIntegralLifts.isIntMatrix_linkForm {c c' : S.Classes} {s : S.ResidueGL} {γ γ' : S.G E}
    {σ : Type} [Fintype σ] {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}
    {w' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ (𝔸f E)} (h_lift : HasIntegralLifts c γ w)
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s c')
    (h_lift' : HasIntegralLifts c γ' w') :
    IsIntMatrix (Ô E) (wᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) * w') := by sorry

end New.Filling
