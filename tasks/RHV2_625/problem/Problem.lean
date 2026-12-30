import New.Spanning.Unfolding.Climbing

noncomputable section

open Matrix Module Fin Sum Function

namespace New

lemma mem_colSpan_submatrix {F m n n' : Type} [Field F] [Fintype n] [Fintype n']
    {P : Matrix m n F} {e : n' → n} (he : Injective e) {v : m → F} :
    v ∈ colSpan (P.submatrix id e) ↔
      ∃ x : n → F, (∀ a : n, a ∉ Set.range e → x a = 0) ∧ P *ᵥ x = v := by sorry

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

def frameSum (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  colSpan (frameImage 1) ⊔ colSpan (frameImage γ.val.val)

def framePerp (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  ((framePair γ)ᴴ * S.ratGram).mulVecLin.ker

variable (E 𝔰) in

def inclPositive : (𝔰.κ → E) →ₗ[E] (𝔰.MiddleIndex → E) where
  toFun v := v ⊕ᵥ 0
  map_add' v w := by rw [← elim_add_add, add_zero]
  map_smul' c v := by ext (i | i) <;> simp

def linkedX₀ (γ : S.G E) : Submodule E (𝔰.κ → E) :=
  (inclPositive E 𝔰).range.comap (linkIsometry γ ∘ₗ inclPositive E 𝔰)

def framePerpToX₀ (γ : S.G E) : framePerp γ →ₗ[E] (𝔰.κ → E) :=
  (LinearMap.funLeft E E 𝔰.indexX₀).domRestrict (framePerp γ)

lemma framePerpToX₀_apply (y : framePerp γ) : framePerpToX₀ γ y = y.val ∘ 𝔰.indexX₀ := by sorry

lemma mem_commonIsotropic_iff :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicSpan 1 ∧ y ∈ isotropicSpan γ.val.val := by sorry

lemma commonIsotropic_le_isotropicSpan_one (γ : S.G E) : commonIsotropic γ ≤ isotropicSpan 1 := by sorry

lemma commonIsotropic_le_isotropicSpan_coe (γ : S.G E) :
    commonIsotropic γ ≤ isotropicSpan γ.val.val := by sorry

omit [CMType E] in

lemma mem_range_inclPositive {a : 𝔰.MiddleIndex → E} :
    a ∈ (inclPositive E 𝔰).range ↔ a (inr ()) = 0 := by sorry

lemma mem_linkedX₀ : v ∈ linkedX₀ γ ↔ linkIsometry γ (v ⊕ᵥ 0) (inr ()) = 0 := by sorry

lemma colSpan_framePair (γ : S.G E) : colSpan (framePair γ) = frameSum γ := by sorry

lemma mem_framePerp_iff_orthogonal :
    y ∈ framePerp γ ↔ ∀ w ∈ frameSum γ, star w ⬝ᵥ S.ratGram *ᵥ y = 0 := by sorry

lemma form_frameImage_one (x : Fin (𝔰.ϱ + 1) → E) (y : 𝔰.BesselIndex → E) :
    star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      ∑ a : Fin 𝔰.ϱ, star (x a.castSucc) * y (eStar a) - S.N * (star (x 𝔰.top) * y 𝔰.z) := by sorry

lemma form_frameImage_coe (x : Fin (𝔰.ϱ + 1) → E) (y : 𝔰.BesselIndex → E) :
    star (frameImage γ.val.val *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ γ⁻¹.val.val *ᵥ y := by sorry

lemma orthogonal_frame_iff :
    (∀ x : Fin (𝔰.ϱ + 1) → E, star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y = 0) ↔
      (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧ y 𝔰.z = 0 := by sorry

lemma mem_framePerp :
    y ∈ framePerp γ ↔ y ∈ isotropicPerp γ ∧ y 𝔰.z = 0 ∧ (γ⁻¹.val.val *ᵥ y) 𝔰.z = 0 := by sorry

lemma linkIsometry_comp_indexX₀ (hy : y ∈ framePerp γ) :
    linkIsometry γ ((y ∘ 𝔰.indexX₀) ⊕ᵥ 0) = ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ 0 := by sorry

lemma exists_mem_isotropicPerp_comp_eq (γ : S.G E) (v : 𝔰.κ → E) :
    ∃ y ∈ isotropicPerp γ, y ∘ 𝔰.indexX₀ = v ∧ (γ⁻¹.val.val *ᵥ y) 𝔰.z = 0 ∧
      linkIsometry γ (v ⊕ᵥ 0) (inr ()) = y 𝔰.z := by sorry

theorem range_framePerpToX₀ (γ : S.G E) : (framePerpToX₀ γ).range = linkedX₀ γ := by sorry

theorem form_framePerpToX₀ (y y' : framePerp γ) :
    star (framePerpToX₀ γ y) ⬝ᵥ framePerpToX₀ γ y' = star y.val ⬝ᵥ S.ratGram *ᵥ y'.val := by sorry

lemma commonIsotropic_le_framePerp (γ : S.G E) : commonIsotropic γ ≤ framePerp γ := by sorry

theorem ker_framePerpToX₀ (γ : S.G E) :
    (framePerpToX₀ γ).ker = (commonIsotropic γ).submoduleOf (framePerp γ) := by sorry

lemma form_self_eq_zero_iff_mem_commonIsotropic (hy : y ∈ framePerp γ) :
    star y ⬝ᵥ S.ratGram *ᵥ y = 0 ↔ y ∈ commonIsotropic γ := by sorry

omit [CMType E] in

lemma isotropicSpan_le_colSpan_frameImage (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :
    isotropicSpan M ≤ colSpan (frameImage M) := by sorry

lemma commonIsotropic_le_colSpan_frameImage_one (γ : S.G E) :
    commonIsotropic γ ≤ colSpan (frameImage 1) := by sorry

lemma commonIsotropic_le_colSpan_frameImage_coe (γ : S.G E) :
    commonIsotropic γ ≤ colSpan (frameImage γ.val.val) := by sorry

theorem frameSum_inf_framePerp (γ : S.G E) : frameSum γ ⊓ framePerp γ = commonIsotropic γ := by sorry

lemma mem_ker_zRowBlockDiagonal {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker ↔
      p (inl (inr ())) = 0 ∧ p (inr (inr ())) = 0 := by sorry

theorem mem_commonLink : v ∈ commonLink γ γ' ↔
    v ∈ linkedX₀ γ ∧ linkIsometry γ (v ⊕ᵥ 0) = linkIsometry γ' (v ⊕ᵥ 0) := by sorry

theorem commonLink_self (γ : S.G E) : commonLink γ γ = linkedX₀ γ := by sorry

lemma commonLink_le_linkedX₀_inf (γ γ' : S.G E) : commonLink γ γ' ≤ linkedX₀ γ ⊓ linkedX₀ γ' := by sorry

lemma finrank_commonLink (γ γ' : S.G E) :
    finrank E (commonLink γ γ') =
      finrank E ↥(link γ ⊓ link γ' ⊓ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker) := by sorry

lemma finrank_linkedX₀_add_finrank_inf_le (γ γ' : S.G E) :
    finrank E (linkedX₀ γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLink γ γ') + (𝔰.k + 1) := by sorry

lemma inv_mulVec_z_eq_of_pairOccursAt {ζ : E} (h_pair : PairOccursAt γ ζ 1 𝔰.top)
    (hy : y ∈ isotropicPerp γ) : (γ⁻¹.val.val *ᵥ y) 𝔰.z = star ζ * y 𝔰.z := by sorry

lemma HasCellRank.le_of_termDisc_eq_zero {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : j.val ≤ 𝔰.ϱ := by sorry

lemma HasCellRank.linkedX₀_eq_top {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : linkedX₀ γ = ⊤ := by sorry

theorem CharsAgree.linkedX₀_eq_top [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ)
    (h_disc : S.termDisc γ = 0) : linkedX₀ γ = ⊤ := by sorry

theorem disjoint_colSpan_frameImage (h_disc : S.termDisc γ ≠ 0) :
    Disjoint (colSpan (frameImage 1))
      (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) := by sorry

lemma commonIsotropic_eq_bot (h_disc : S.termDisc γ ≠ 0) : commonIsotropic γ = ⊥ := by sorry

lemma finrank_colSpan_frameImage (γ : S.G E) :
    finrank E (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) = 𝔰.n := by sorry

lemma finrank_frameSum_add_finrank_framePerp (γ : S.G E) :
    finrank E (frameSum γ) + finrank E (framePerp γ) = 𝔰.r := by sorry

lemma finrank_linkedX₀_add_finrank_commonIsotropic (γ : S.G E) :
    finrank E (linkedX₀ γ) + finrank E (commonIsotropic γ) = finrank E (framePerp γ) := by sorry

lemma finrank_frameSum_of_termDisc_ne_zero (h_disc : S.termDisc γ ≠ 0) :
    finrank E (frameSum γ) = 𝔰.n + 𝔰.n := by sorry

theorem finrank_linkedX₀_add_one (h_disc : S.termDisc γ ≠ 0) :
    finrank E (linkedX₀ γ) + 1 = 𝔰.k := by sorry

lemma HasCellRank.finrank_linkedX₀_add_sub {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ) :
    finrank E (linkedX₀ γ) + (j.val - 𝔰.ϱ) = 𝔰.k := by sorry

def flagSpan (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (j : Fin (𝔰.ϱ + 2)) :
    Submodule E (𝔰.BesselIndex → E) :=
  colSpan ((frameImage M).submatrix id (castLE j.is_le))

omit [CMType E] in

lemma mem_flagSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} {j : Fin (𝔰.ϱ + 2)} :
    y ∈ flagSpan M j ↔ ∃ x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = 0) ∧ frameImage M *ᵥ x = y := by sorry

omit [CMType E] in

lemma mem_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} :
    y ∈ isotropicSpan M ↔ ∃ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ frameImage M *ᵥ x = y := by sorry

lemma finrank_flagSpan_coe (γ : S.G E) (j : Fin (𝔰.ϱ + 2)) :
    finrank E (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) = j := by sorry

lemma frameImage_mulVec_mem_commonIsotropic {x x' : Fin (𝔰.ϱ + 1) → E}
    (hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x') (h_top : x 𝔰.top = 0 ∨ x' 𝔰.top = 0) :
    frameImage 1 *ᵥ x ∈ commonIsotropic γ := by sorry

omit [CMType E] in

lemma flagSpan_sup_eq_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    {j : Fin (𝔰.ϱ + 2)} {I : Submodule E (𝔰.BesselIndex → E)} (hj : j.val ≤ 𝔰.ϱ)
    (hI : I ≤ isotropicSpan M)
    (h_coeff : ∀ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 → ∃ x' : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x' a = x a) ∧ frameImage M *ᵥ x' ∈ I) :
    flagSpan M j ⊔ I = isotropicSpan M := by sorry

lemma _root_.New.NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ := by sorry

lemma _root_.New.NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 := by sorry

omit [CMType E] in

lemma leadingMinor_eq_zero_of_mulVec_eq_zero {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {x : Fin (𝔰.ϱ + 1) → E} (hx_ne : x ≠ 0)
    (hZx : Z *ᵥ x = 0) (h_above : ∀ b : Fin (𝔰.ϱ + 1), j.val ≤ b.val → x b = 0) :
    leadingMinor Z j = 0 := by sorry

lemma HasCellRank.isLeast_normOnePairOccursFrom {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val := by sorry

lemma CharsAgree.disjoint_flagSpan_one {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) :
    Disjoint (flagSpan 1 j)
      (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) := by sorry

lemma CharsAgree.disjoint_flagSpan_coe {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) :
    Disjoint (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) (colSpan (frameImage 1)) := by sorry

theorem HasCellRank.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_rank : S.HasCellRank j γ) (h_disc : S.termDisc γ = 0) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 := by sorry

theorem HasCellRank.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_rank : S.HasCellRank j γ) (h_disc : S.termDisc γ = 0) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ := by sorry

theorem CharsAgree.disjoint_flagSpan_one_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (h_rank : S.HasCellRank j γ) : Disjoint (flagSpan 1 j) (commonIsotropic γ) := by sorry

theorem CharsAgree.disjoint_flagSpan_coe_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (h_rank : S.HasCellRank j γ) : Disjoint (flagSpan γ j) (commonIsotropic γ) := by sorry

theorem CharsAgree.add_finrank_commonIsotropic_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) (h_rank : S.HasCellRank j γ) :
    j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ := by sorry

theorem CharsAgree.hasCellRank_of_add_finrank_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (hj : j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ) : S.HasCellRank j γ := by sorry

lemma mulVec_mem_isotropicSpan_one {u : S.G E} (hu : u ∈ besselU) (hy : y ∈ isotropicSpan 1) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 := by sorry

lemma mulVec_mem_isotropicSpan_one_iff {u : S.G E} (hu : u ∈ besselU) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 ↔ y ∈ isotropicSpan 1 := by sorry

theorem commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    commonIsotropic (u * γ * u') =
      (commonIsotropic γ).map (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).mulVecLin := by sorry

theorem finrank_commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    finrank E (commonIsotropic (u * γ * u')) = finrank E (commonIsotropic γ) := by sorry

lemma unipotentChar_ratToFin_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u * u')) =
      S.unipotentChar (S.ratToFin u) * S.unipotentChar (S.ratToFin u') := by sorry

lemma unipotentChar_ratToFin_conj {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u⁻¹ * u' * u)) = S.unipotentChar (S.ratToFin u') := by sorry

theorem charsAgree_mul_mul_iff_of_mem_besselU {u u' : S.G E} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) :
    S.CharsAgree (u * γ * u') ↔ S.CharsAgree γ := by sorry

lemma isotropicSpan_eq_iff_finrank :
    isotropicSpan 1 = isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) ↔
      finrank E (commonIsotropic γ) = 𝔰.ϱ := by sorry

variable (S) in

def remainingTerms : Set (S.G E) :=
  {γ : S.G E | S.termDisc γ ≠ 0 ∨
    S.CharsAgree γ ∧ S.termDisc γ = 0 ∧ isotropicSpan 1 ≠ isotropicSpan γ.val.val}

lemma mem_remainingTerms_iff :
    γ ∈ S.remainingTerms ↔ S.termDisc γ ≠ 0 ∨ S.CharsAgree γ ∧ S.termDisc γ = 0 ∧
      isotropicSpan 1 ≠ isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) := by sorry

lemma isStable_remainingTerms : S.IsStable S.remainingTerms := by sorry

omit [CMType E] in
lemma flagSpan_zero (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : flagSpan M 0 = ⊥ := by sorry

lemma _root_.New.NormOnePairOccursFrom.notMem_remainingTerms
    (h_occurs : NormOnePairOccursFrom 0 γ) :
    γ ∉ S.remainingTerms := by sorry

lemma CharsAgree.normOnePairOccursFrom_zero [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ)
    (hγ : γ ∉ S.remainingTerms) : NormOnePairOccursFrom 0 γ := by sorry

end Filling

end New

end
