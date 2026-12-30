import New.Spanning.Unfolding.Terms

noncomputable section

section OrbitBound

open Real Finset Fintype ComplexOrder

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

noncomputable def cellRankSecondMoment (j : Fin (𝔰.ϱ + 2)) : ℝ :=
  if 𝔰.ϱ < j then S.mainSecondMoment else S.identitySecondMoment / S.tailScale ^ 16

noncomputable def orbitBound (j : Fin (𝔰.ϱ + 2)) (x : ℝ) : ℝ :=
  S.tailScale ^ 2 * √(S.cellRankSecondMoment j /
    (S.pairCountScale * (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * x) ^ 𝔰.k))

variable {S} {γ : S.G E}

lemma norm_map_termDisc_le (v : NumberField.InfinitePlace E) :
    ‖Φ v (S.termDisc γ)‖ ≤ ‖Φ v (leadingMinor (S.frameProducts γ) ⊤)‖ ^ 2 := by sorry

lemma IsNear.termDiscNorm_le [S.IsAdmissible] (h_near : S.IsNear γ) :
    S.termDiscNorm γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by sorry

lemma cellRankSecondMoment_nonneg [S.IsAdmissible] (j : Fin (𝔰.ϱ + 2)) :
    0 ≤ S.cellRankSecondMoment j := by sorry

lemma orbitBound_top [S.IsAdmissible] (x : ℝ) : S.orbitBound ⊤ x = S.tailScale ^ 2 *
    √(S.mainSecondMoment / (S.pairCountScale *
      (S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) * x ^ 𝔰.k))) := by sorry

lemma pairCountScale_le_mainSecondMoment [S.IsAdmissible] :
    S.pairCountScale ≤ S.mainSecondMoment := by sorry

lemma IsNear.inv_pow_le_orbitBound [S.IsAdmissible] (h_near : S.IsNear γ)
    (h_one_le : 1 ≤ S.termDiscNorm γ) :
    (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ ≤ S.orbitBound ⊤ (S.termDiscNorm γ) := by sorry

variable (S) in

noncomputable def pairingBoundConst : ℝ :=
  ∏ v : NumberField.InfinitePlace E,
    (S.frameBoxRadius ^ (9 * 𝔰.n) / (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2) ^ (10 ^ 5 * 𝔰.n ^ 4) *
      ((card (S.besselSystem v).Index : ℝ) ^ 2 / ((S.besselSystem v).deg * 𝔰.openCellConst *
        ((∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 / 2) ^ (𝔰.k - 1)))

lemma prod_pairingBoundSq_eq :
    ∏ v : NumberField.InfinitePlace E,
        pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg S.frameBoxRadius
          (card (S.besselSystem v).Index) =
      S.pairingBoundConst / S.termDiscNorm γ ^ (10 ^ 5 * 𝔰.n ^ 4 + (𝔰.k - 1)) := by sorry

lemma prod_frameScaleSq_bounds [S.IsAdmissible] (v : NumberField.InfinitePlace E) :
    (S.b ^ (60 * 𝔰.n ^ 2))⁻¹ ≤ ∏ a : Fin 𝔰.n, S.frameScaleSq v a ∧
    ∏ a : Fin 𝔰.n, S.frameScaleSq v a ≤ S.b ^ (46 * 𝔰.n ^ 2) ∧
    ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a)) ≤
      (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 𝔰.k * S.b ^ (92 * 𝔰.n ^ 3) := by sorry

lemma pairingBoundConst_le_mul [S.IsAdmissible] :
    S.pairingBoundConst ≤ 2 ^ (𝔰.k * numInfPlaces E) * S.tailScale * (card S.BesselCoord ^ 2 /
      (S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E * S.frameScaleProd ^ 2)) := by sorry

lemma two_pow_mul_pairCountScale_mul_le [S.IsAdmissible] :
    2 ^ (𝔰.k * numInfPlaces E) * (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k)) ≤
      S.tailScale * (S.scaledSiegelConst * volÔ E ^ 𝔰.n) := by sorry

lemma pairingBoundConst_le [S.IsAdmissible] :
    S.pairingBoundConst ≤ (S.unipotentCovolume * S.tailScale ^ 2 / 2) ^ 2 *
      (S.mainSecondMoment / (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k))) := by sorry

lemma prod_pairingBoundSq_le [S.IsAdmissible] (h_one_le : 1 ≤ S.termDiscNorm γ) :
    ∏ v : NumberField.InfinitePlace E,
        pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg S.frameBoxRadius
          (card (S.besselSystem v).Index) ≤
      (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ) / 2) ^ 2 := by sorry

end New.Filling

end OrbitBound

end
