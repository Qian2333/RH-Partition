import Lib.DiscreteSeries.Bruhat.BigCell
import New.Spanning.Unfolding.Terms

noncomputable section

section StableCells
open Matrix Fin Fintype New.Floors FloorGroups Sum Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

omit [StarRing F] in

lemma splitGram_mulVec (v : 𝔰.BesselIndex → F) :
    T.splitGram *ᵥ v = (fun a : Fin 𝔰.ϱ ↦ v (eStar a)) ⊕ᵥ
      (T *ᵥ (fun b : 𝔰.MiddleIndex ↦ v (inr (inl b))) ⊕ᵥ fun a : Fin 𝔰.ϱ ↦ v (inl a)) := by sorry

@[simp ↓]
lemma linkMatrix_mulVec {γ : T.G} (t : 𝔰.BesselIndex → F) :
    linkMatrix γ *ᵥ t = (fun b : 𝔰.MiddleIndex ↦ t (inr (inl b))) ⊕ᵥ
      fun b : 𝔰.MiddleIndex ↦ (γ⁻¹.val.val *ᵥ t) (inr (inl b)) := by sorry

@[simp ↓]
lemma orthogonal_isotropicFramePair_iff {γ : T.G} {t : 𝔰.BesselIndex → F} :
    t ∈ ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker ↔
      (∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) ∧ ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ t) (eStar a) = 0 := by sorry

lemma mem_link {γ : T.G} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → F} :
    p ∈ link γ ↔ ∃ a : Fin 𝔰.ϱ → F, (γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0))) ∘ inr = p ∘ inl ⊕ᵥ 0 := by sorry

lemma NormOnePairOccursFrom.inv {j : ℕ} {γ : T.G} (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j γ⁻¹ := by sorry

lemma Filling.exists_frameImage_eq_of_pairOccursAt {γ : T.G} {j : Fin (𝔰.ϱ + 2)} {c : F}
    (h_shared : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ c 1 a) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by sorry

lemma Filling.exists_frameImage_eq_of_normOnePairOccursFrom {γ : T.G} {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j γ) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by sorry

lemma NormOnePairOccursFrom.besselU_mul {j : ℕ} {γ u : T.G} (hu : u ∈ besselU)
    (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j (u * γ) := by sorry

lemma mulVec_apply_inr_of_mem_besselU {u : T.G} (hu : u ∈ besselU) {t : 𝔰.BesselIndex → F}
    (ht : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) :
    (u.val.val *ᵥ t) (inr i) = t (inr i) := by sorry

lemma Filling.link_inv_mul_mul_of_mem_besselU {γ u u' : T.G} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) : link (u⁻¹ * γ * u') = link γ := by sorry

lemma Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU {F : Type} [CommRing F] [StarRing F]
    {T : 𝔰.Form F} {γ u u' : T.G} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (N : F) :
    frameDisc N (T.frameGram (u⁻¹ * γ * u').val) = frameDisc N (T.frameGram γ) := by sorry

lemma Filling.isStable_hasCellRank {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}
    (j : Fin (𝔰.ϱ + 1 + 1)) : S.IsStable {γ : S.G E | S.HasCellRank j γ} := by sorry

theorem Filling.frameDisc_weylElem_mul {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {σ : T.G} {p : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ) (N : A) :
    let t : A := T.frameGram σ 𝔰.top 𝔰.top
    let d : A := ∏ a : Fin 𝔰.ϱ, (p a).val
    frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).val) = d * star d * (t * star t - N ^ 2) := by sorry

lemma Filling.mem_link_weylElem_mul_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {ρ : T.G} (hρ : ρ ∈ floorGroup 𝔰.ϱ) (r : ℕ → Aˣ)
    {v : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → A} :
    v ∈ link (weylElem 𝔰.ϱ r * ρ) ↔ ρ.val.val.toBlocks₂₂.toBlocks₁₁ *ᵥ (v ∘ inr) = v ∘ inl := by sorry

theorem Filling.link_weylElem_mul_eq_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {σ τ : T.G} {p q : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hτ : τ ∈ floorGroup 𝔰.ϱ) :
    link (weylElem 𝔰.ϱ p * σ) = link (weylElem 𝔰.ϱ q * τ) ↔ σ = τ := by sorry

end New

end StableCells

section LinkIsometry

open Matrix Module Fin Sum Function

namespace New

lemma rank_conjTranspose_eq {F m n : Type} [Field F] [StarRing F] [Fintype m] [Fintype n]
    (A : Matrix m n F) : Aᴴ.rank = A.rank := by sorry

lemma colSpan_fromCols {K m n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ K) (B : Matrix m n₂ K) : colSpan (A.fromCols B) = colSpan A ⊔ colSpan B := by sorry

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

def isotropicSpan (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : Submodule E (𝔰.BesselIndex → E) :=
  colSpan ((frameImage M).submatrix id castSucc)

def commonIsotropic (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  isotropicSpan 1 ⊓ isotropicSpan γ.val.val

def isotropicPerp (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker

variable (S) in

def positiveGram : 𝔰.Form E := diagonal (1 ⊕ᵥ fun _ : Unit ↦ S.N)

variable (E 𝔰) in

def linkSource : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E) :=
  .funLeft E E (Sum.elim (inl ∘ inl) (inr ∘ inr))

variable (E 𝔰) in

def linkTarget : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E) :=
  .funLeft E E (Sum.elim (inr ∘ inl) (inl ∘ inr))

omit [CMType E] in

lemma eq_of_linkSource_eq_of_linkTarget_eq {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (h_source : linkSource E 𝔰 p = linkSource E 𝔰 q)
    (h_target : linkTarget E 𝔰 p = linkTarget E 𝔰 q) : p = q := by sorry

lemma dotProduct_positiveGram_mulVec_eq_sum_add (a b : 𝔰.MiddleIndex → E) :
    star a ⬝ᵥ S.positiveGram *ᵥ b =
      ∑ j : 𝔰.κ, star (a (inl j)) * b (inl j) + S.N * (star (a (inr ())) * b (inr ())) := by sorry

lemma dotProduct_ratMiddle_mulVec_eq_sum_sub (a b : 𝔰.MiddleIndex → E) :
    star a ⬝ᵥ S.ratMiddle E *ᵥ b =
      ∑ j : 𝔰.κ, star (a (inl j)) * b (inl j) - S.N * (star (a (inr ())) * b (inr ())) := by sorry

lemma eq_zero_of_positiveGram_form_eq_zero {a : 𝔰.MiddleIndex → E}
    (h_norm : star a ⬝ᵥ S.positiveGram *ᵥ a = 0) : a = 0 := by sorry

lemma mem_isotropicPerp {γ : S.G E} {y : 𝔰.BesselIndex → E} : y ∈ isotropicPerp γ ↔
    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧ ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ y) (eStar a) = 0 := by sorry

lemma link_eq_map (γ : S.G E) : link γ = (isotropicPerp γ).map (linkMatrix γ).mulVecLin := by sorry

lemma mem_link_iff_exists_mem_isotropicPerp {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ ∃ y ∈ isotropicPerp γ, linkMatrix γ *ᵥ y = p := by sorry

lemma linkMatrix_mulVec_mem_link {γ : S.G E} {y : 𝔰.BesselIndex → E} (hy : y ∈ isotropicPerp γ) :
    linkMatrix γ *ᵥ y ∈ link γ := by sorry

lemma linkSource_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkSource E 𝔰 (linkMatrix γ *ᵥ y) =
      (y ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ (γ⁻¹.val.val *ᵥ y) 𝔰.z := by sorry

lemma linkTarget_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkTarget E 𝔰 (linkMatrix γ *ᵥ y) =
      ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.z := by sorry

lemma ratGram_form_of_eStar_eq_zero {y y' : 𝔰.BesselIndex → E}
    (hy : ∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) (hy' : ∀ a : Fin 𝔰.ϱ, y' (eStar a) = 0) :
    star y ⬝ᵥ S.ratGram *ᵥ y' =
      star (fun b : 𝔰.MiddleIndex ↦ y (inr (inl b))) ⬝ᵥ
        S.ratMiddle E *ᵥ fun b : 𝔰.MiddleIndex ↦ y' (inr (inl b)) := by sorry

lemma form_linkSource_eq_form_linkTarget {γ : S.G E} {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (hq : q ∈ link γ) :
    star (linkSource E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 q =
      star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkTarget E 𝔰 q := by sorry

lemma eq_zero_of_linkSource_or_linkTarget_eq_zero {γ : S.G E}
    {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (h_zero : linkSource E 𝔰 p = 0 ∨ linkTarget E 𝔰 p = 0) : p = 0 := by sorry

omit [CMType E] in

lemma mem_isotropicSpan_one {y : 𝔰.BesselIndex → E} :
    y ∈ isotropicSpan (𝔰 := 𝔰) 1 ↔ ∀ i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ, y (inr i) = 0 := by sorry

omit [CMType E] in

lemma isotropicSpan_eq_map (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :
    isotropicSpan M = (isotropicSpan 1).map M.mulVecLin := by sorry

lemma mem_isotropicSpan_coe {γ : S.G E} {y : 𝔰.BesselIndex → E} :
    y ∈ isotropicSpan γ ↔ γ⁻¹.val.val *ᵥ y ∈ isotropicSpan 1 := by sorry

lemma mem_commonIsotropic {γ : S.G E} {y : 𝔰.BesselIndex → E} :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicPerp γ ∧ linkMatrix γ *ᵥ y = 0 := by sorry

lemma finrank_isotropicSpan_coe (γ : S.G E) : finrank E (isotropicSpan γ.val.val) = 𝔰.ϱ := by sorry

lemma colSpan_isotropicFramePair (γ : S.G E) :
    colSpan (isotropicFramePair γ) = isotropicSpan 1 ⊔ isotropicSpan γ.val.val := by sorry

lemma rank_isotropicFramePair_add_finrank_commonIsotropic (γ : S.G E) :
    (isotropicFramePair γ).rank + finrank E (commonIsotropic γ) = 2 * 𝔰.ϱ := by sorry

lemma rank_add_finrank_isotropicPerp (γ : S.G E) :
    (isotropicFramePair γ).rank + finrank E (isotropicPerp γ) = 𝔰.r := by sorry

lemma finrank_link_add_finrank_commonIsotropic (γ : S.G E) :
    finrank E (link γ) + finrank E (commonIsotropic γ) = finrank E (isotropicPerp γ) := by sorry

lemma finrank_link (γ : S.G E) : finrank E (link γ) = 𝔰.k + 1 := by sorry

lemma bijective_domRestrict_link {γ : S.G E}
    {f : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E)}
    (h_inj : ∀ p ∈ link γ, f p = 0 → p = 0) : Bijective (f.domRestrict (link γ)) := by sorry

def linkSourceEquiv (γ : S.G E) : link γ ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  .ofBijective ((linkSource E 𝔰).domRestrict (link γ))
    (bijective_domRestrict_link fun _ hp h ↦
      eq_zero_of_linkSource_or_linkTarget_eq_zero hp (.inl h))

def linkTargetEquiv (γ : S.G E) : link γ ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  .ofBijective ((linkTarget E 𝔰).domRestrict (link γ))
    (bijective_domRestrict_link fun _ hp h ↦
      eq_zero_of_linkSource_or_linkTarget_eq_zero hp (.inr h))

lemma linkSourceEquiv_apply (γ : S.G E) (p : link γ) : linkSourceEquiv γ p = linkSource E 𝔰 p := by sorry

lemma linkTargetEquiv_apply (γ : S.G E) (p : link γ) : linkTargetEquiv γ p = linkTarget E 𝔰 p := by sorry

def linkIsometry (γ : S.G E) : (𝔰.MiddleIndex → E) ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  (linkSourceEquiv γ).symm ≪≫ₗ linkTargetEquiv γ

lemma linkIsometry_linkSource {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) : linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by sorry

lemma exists_mem_link_linkSource_eq (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ∃ p ∈ link γ, linkSource E 𝔰 p = a := by sorry

theorem dotProduct_positiveGram_mulVec_linkIsometry (γ : S.G E) (a b : 𝔰.MiddleIndex → E) :
    star (linkIsometry γ a) ⬝ᵥ S.positiveGram *ᵥ linkIsometry γ b =
      star a ⬝ᵥ S.positiveGram *ᵥ b := by sorry

def perpToPositive (γ : S.G E) : isotropicPerp γ →ₗ[E] (𝔰.MiddleIndex → E) :=
  (linkSource E 𝔰 ∘ₗ (linkMatrix γ).mulVecLin).domRestrict (isotropicPerp γ)

lemma perpToPositive_apply (γ : S.G E) (y : isotropicPerp γ) :
    perpToPositive γ y = linkSource E 𝔰 (linkMatrix γ *ᵥ y) := by sorry

lemma commonIsotropic_le_isotropicPerp (γ : S.G E) : commonIsotropic γ ≤ isotropicPerp γ := by sorry

lemma ker_perpToPositive (γ : S.G E) :
    (perpToPositive γ).ker = (commonIsotropic γ).submoduleOf (isotropicPerp γ) := by sorry

lemma perpToPositive_surjective (γ : S.G E) : Surjective (perpToPositive γ) := by sorry

theorem ker_perpToPositive_and_surjective (γ : S.G E) :
    commonIsotropic γ ≤ isotropicPerp γ ∧
    (perpToPositive γ).ker = (commonIsotropic γ).submoduleOf (isotropicPerp γ) ∧
    Surjective (perpToPositive γ) := by sorry

lemma mem_link_iff_linkIsometry {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by sorry

theorem linkIsometry_eq_iff {γ γ' : S.G E} :
    linkIsometry γ = linkIsometry γ' ↔ link γ = link γ' := by sorry

theorem linkIsometry_inv_mul_mul_of_mem_besselU {γ u u' : S.G E} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) :
    linkIsometry (u⁻¹ * γ * u') = linkIsometry γ := by sorry

lemma dotProduct_linkForm_mulVec_eq_sub (S : Filling E 𝔰)
    (p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) :
    star p ⬝ᵥ S.linkForm *ᵥ q =
      star (linkSource E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 q -
        star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveGram *ᵥ linkTarget E 𝔰 q := by sorry

lemma _root_.New.mem_link_iff_orthogonal {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ ∀ q ∈ link γ, star q ⬝ᵥ S.linkForm *ᵥ p = 0 := by sorry

theorem linkIsometry_frameImage_mulVec {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    linkIsometry γ (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) =
      (0 : 𝔰.κ → E) ⊕ᵥ fun _ : Unit ↦ -(c' / S.N) := by sorry

theorem mul_dotProduct_comp_indexX₀_eq_sub {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    S.N * (star ((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⬝ᵥ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) =
      c' * star c' - S.N ^ 2 * (c 𝔰.top * star (c 𝔰.top)) := by sorry

lemma exists_frameImage_eq_iff {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    (∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c) ↔
      (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by sorry

lemma exists_frameImage_eq_of_frameProducts_mulVec_eq_zero {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E}
    (h_ker : S.frameProducts γ *ᵥ c = 0) :
    ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c := by sorry

lemma termDisc_eq_zero_iff_exists {γ : S.G E} :
    S.termDisc γ = 0 ↔
      ∃ x y : Fin (𝔰.ϱ + 1) → E, y ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage γ *ᵥ y := by sorry

lemma frameImage_mulVec_eq_zero_iff {γ : S.G E} {y : Fin (𝔰.ϱ + 1) → E} :
    frameImage (𝔰 := 𝔰) γ *ᵥ y = 0 ↔ y = 0 := by sorry

theorem termDisc_eq_zero_iff {γ : S.G E} :
    S.termDisc γ = 0 ↔ colSpan (frameImage 1) ⊓ colSpan (frameImage γ.val.val) ≠ ⊥ := by sorry

end Filling

end New

end LinkIsometry

end
