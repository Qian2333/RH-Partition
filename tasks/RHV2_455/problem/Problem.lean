import New.Spanning.RemainingTerms.Box
import New.Spanning.RemainingTerms.SiegelLemma
import New.Spanning.Unfolding.BesselLevelStructure

noncomputable section

section FlagsAndCellRanks

open NumberField Matrix Fintype

namespace New

variable {R : Type*} {E : Type} [CommRing R] [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  [StarRing R] {T : 𝔰.Form R}

abbrev Filling.zRowBlockDiagonal (T : 𝔰.Form R) :
    Matrix (Unit ⊕ Unit) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) R :=
  T.toRows₂.fromBlocks 0 0 T.toRows₂

def commonLink (γ γ' : T.G) : Submodule R (𝔰.κ → R) :=
  (link γ ⊓ link γ' ⊓ (Filling.zRowBlockDiagonal T).mulVecLin.ker).map
    (LinearMap.funLeft R R (Sum.inl ∘ .inl))

def PairOccursAt (γ : T.G) (c c' : R) (a : Fin (𝔰.ϱ + 1)) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → R,
    frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) *ᵥ x = frameImage γ.val.val *ᵥ y ∧
    x a = c ∧ y a = c' ∧ ∀ b : Fin (𝔰.ϱ + 1), b > a → x b = 0 ∧ y b = 0

def NormOnePairOccursFrom (j : ℕ) (γ : T.G) : Prop :=
  ∃ c : R, c * star c = 1 ∧ ∀ a : Fin (𝔰.ϱ + 1), j ≤ a.val → PairOccursAt γ c 1 a

namespace Filling

abbrev ratGram : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (S.ratMiddle E).splitGram

abbrev linkForm : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) E :=
  (S.ratMiddle E).fromBlocks 0 0 (-S.ratMiddle E)

def classCoord (c : S.Classes) :
    Matrix (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (𝔸f E) :=
  (S.classBasis c)⁻¹.val

def classCoordX₀ (c : S.Classes) : Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E) :=
  middleInclusionMatrix 𝔰 S.piN * ((c.out⁻¹ : Gf E 𝔰.κ) : Matrix 𝔰.κ 𝔰.κ (𝔸f E))

abbrev pairCountScale : ℝ :=
  Nat.card (S.reducedImage besselS) * card S.Classes / S.N ^ (𝔰.k * numInfPlaces E)

@[mk_iff]
structure HasCellRank (j : Fin (𝔰.ϱ + 1 + 1)) (γ : S.G E) : Prop where

  normOnePairOccursFrom : NormOnePairOccursFrom j.val γ

  leadingMinor_ne_zero : leadingMinor (S.frameProducts γ) j ≠ 0

  lt_iff_termDisc_ne_zero : 𝔰.ϱ < j.val ↔ S.termDisc γ ≠ 0

def termDiscNorm (γ : S.G E) : ℝ := ∏ v : InfinitePlace E, ‖Φ v (S.termDisc γ)‖

def IsNear (γ : S.G E) : Prop :=
  ∃ y ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y ∈ S.boxedPoints

def CharsAgree (γ : S.G E) : Prop :=
  ∀ᵉ (u ∈ besselU) (u' ∈ besselU), u * γ = γ * u' →
    S.unipotentChar (S.ratToFin u) = S.unipotentChar (S.ratToFin u')

end Filling

end New

end FlagsAndCellRanks

namespace New.Filling

open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Floors FloorGroups Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

lemma frameImage_mul : frameImage (s * s').val.val = s.val.val * frameImage s'.val.val := by sorry

lemma frameImage_mul_of_mem_besselU0 (hu : u ∈ besselU0) :
    frameImage (γ * u).val.val = frameImage γ.val.val := by sorry

lemma frameImage_inv_mul_eq_iff :
    frameImage (s⁻¹ * s').val.val = frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) ↔
      frameImage s.val.val = frameImage s'.val.val := by sorry

lemma form_frameImage_mulVec (γ : S.G E) (y : Fin (𝔰.ϱ + 1) → E) :
    star (frameImage γ.val.val *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage γ.val.val *ᵥ y =
      star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y := by sorry

lemma star_mul_last_eq_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by sorry

lemma frameProducts_mulVec_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by sorry

lemma eq_zero_of_ratMiddle_form_eq_zero (w : 𝔰.MiddleIndex → E) (hw : w (Sum.inr ()) = 0)
    (h_norm : star w ⬝ᵥ S.ratMiddle E *ᵥ w = 0) :
    w = 0 := by sorry

lemma frameImage_mulVec_eStar_eq_zero {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (a : Fin 𝔰.ϱ) :
    (frameImage γ.val.val *ᵥ y) (eStar a) = 0 := by sorry

lemma neg_mul_frameImage_mulVec_z_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) :
    -(S.N * (frameImage γ.val.val *ᵥ y) 𝔰.z) = D := by sorry

lemma mul_sum_norm_sq_frameImage_mulVec_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (v : InfinitePlace E) :
    S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by sorry

lemma exists_frameImage_one_mulVec_eq_of_nonpos {t : 𝔰.BesselIndex → E}
    (h_dual : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) {v : InfinitePlace E}
    (h_nonpos : S.N * ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 ≤ 0) :
    ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x = t := by sorry

lemma norm_sq_middle_part_eq {D : E} {t : 𝔰.BesselIndex → E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (ht : frameImage γ.val.val *ᵥ y = t) :
    (∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) ∧
    -(S.N * t 𝔰.z) = D ∧
    (∀ v : InfinitePlace E, S.N * ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2) ∧
    ∀ v : InfinitePlace E, S.N * ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 ≤ 0 →
      ∃ x : Fin (𝔰.ϱ + 1) → E,
        frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x = t := by sorry

lemma map_termDisc_eq_norm {γ : S.G E} (v : InfinitePlace E) :
    Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := by sorry

lemma hasCellRank_last (h_disc_ne : S.termDisc γ ≠ 0) : S.HasCellRank (last (𝔰.ϱ + 1)) γ := by sorry

theorem termDisc_pos_or_eq_zero (γ : S.G E) :
    ((∀ v : InfinitePlace E, 0 < Φ v (S.termDisc γ)) ∧ (S.frameProducts γ).det ≠ 0) ∨
      S.termDisc γ = 0 := by sorry

lemma gramDiscReal_realFrameGram_ratToInf {γ : S.G E} (v : InfinitePlace E) :
    RealPlace.gramDiscReal (realFrameGram (S.ratToInf γ v)) =
      (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 * ‖Φ v (S.termDisc γ)‖ := by sorry

lemma ratToInf_mem_besselU0 (hu : u ∈ besselU0) (v : InfinitePlace E) :
    S.ratToInf u v ∈ besselU0 := by sorry

lemma frameImage_ratToInf_mulVec (γ : S.G E) (v : InfinitePlace E) (a i : 𝔰.BesselIndex)
    (y : Fin (𝔰.ϱ + 1) → E) :
    (frameImage (S.ratToInf γ v).val.val *ᵥ fun l : Fin (𝔰.ϱ + 1) ↦
        S.basisScale v a / S.basisScale v (𝔰.besselFrame l) * Φ v (y l)) i =
      S.basisScale v a / S.basisScale v i * Φ v ((frameImage γ.val.val *ᵥ y) i) := by sorry

lemma _root_.New.NormOnePairOccursFrom.ratToInf {γ : S.G E} (v : InfinitePlace E) {j : ℕ}
    (h_pair : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j (S.ratToInf γ v) := by sorry

lemma termsOver.isIntMatrix_translateByClassReps :
    γ ∈ S.termsOver c r c' → IsIntMatrix (Ô E) (S.translateByClassReps c c' γ).val.val := by sorry

lemma classCoord_conj_splitGram (c : S.Classes) :
    (S.classCoord c)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * S.classCoord c =
      (S.ratMiddle (𝔸f E)).splitGram := by sorry

lemma frameImage_translateByClassReps :
    frameImage (S.translateByClassReps c c' γ).val.val =
      S.classCoord c * finAdeleMatrix (frameImage γ.val.val) := by sorry

lemma frameGram_translateByClassReps :
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ) = finAdeleMatrix
      (S.frameProducts γ) := by sorry

lemma IsNear.mul_of_mem_besselU0 {u' : (S.ratMiddle E).G} (h_near : S.IsNear γ)
    (hu : u ∈ besselU0) (hu' : u' ∈ besselU0) :
    S.IsNear (u * γ * u') := by sorry

lemma mem_besselS_of_frameImage_eq_one (h_fix : frameImage s.val.val = frameImage 1) :
    s ∈ besselS := by sorry

lemma pow_le_tailScale [S.IsAdmissible] {e : ℕ} (he : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) :
    S.b ^ e ≤ S.tailScale := by sorry

lemma tailScale_pow_four [S.IsAdmissible] :
    S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E) := by sorry

lemma tailScale_pow_mul_identitySecondMoment_le [S.IsAdmissible] :
    S.tailScale ^ 44 * S.identitySecondMoment ≤ S.mainSecondMoment := by sorry

lemma two_le_M : 2 ≤ S.M := by sorry

lemma two_le_b : 2 ≤ S.b := by sorry

lemma b_pos : 0 < S.b := by sorry

lemma two_le_tailScale [S.IsAdmissible] : 2 ≤ S.tailScale := by sorry

lemma one_le_tailScale [S.IsAdmissible] : 1 ≤ S.tailScale := by sorry

lemma identitySecondMoment_nonneg : 0 ≤ S.identitySecondMoment := by sorry

lemma mainSecondMoment_nonneg : 0 ≤ S.mainSecondMoment := by sorry

lemma pairCountScale_pos : 0 < S.pairCountScale := by sorry

lemma mul_sq_le_cube (S : Filling E 𝔰) {C : ℕ} (hC : C ≤ 10 ^ 5) : C * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := by sorry

lemma IsNear.norm_frameProducts_le [S.IsAdmissible] (w : InfinitePlace E)
    (i j : Fin (𝔰.ϱ + 1)) (h_near : S.IsNear γ) :
    ‖Φ w (S.frameProducts γ i j)‖ ≤ S.b ^ (134 * 𝔰.n) := by sorry

lemma IsNear.norm_map_leadingMinor_sq_le [S.IsAdmissible] (l : Fin (𝔰.ϱ + 1 + 1))
    (w : InfinitePlace E) (h_near : S.IsNear γ) :
    ‖Φ w (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2) := by sorry

lemma termsOver.inv_mul_mem_reducedImage [S.IsAdmissible] (hγ : γ ∈ S.termsOver c r c')
    {r' : S.ResidueGL} {d : S.Classes} (hu : u ∈ S.termsOver c r' d)
    (h_same_frame : frameImage γ.val.val = frameImage u.val.val) :
    r⁻¹ * r' ∈ S.reducedImage besselS := by sorry

lemma termsOver.eq_and_mem_classUnipotent₀ [S.IsAdmissible] (hγ : γ ∈ S.termsOver c r c')
    {d : S.Classes} (hu : u ∈ S.termsOver c r d)
    (h_same_frame : frameImage γ.val.val = frameImage u.val.val) :
    c' = d ∧ γ⁻¹ * u ∈ S.classUnipotent₀ c' := by sorry

lemma isIntegral_frameProducts [S.IsAdmissible] (hγ : γ ∈ S.termsOver c r c')
    (i j : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (S.frameProducts γ i j) := by sorry

end New.Filling

end
