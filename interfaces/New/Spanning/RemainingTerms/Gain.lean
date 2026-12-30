import New.Spanning.RemainingTerms.Cut

namespace New.Filling

open NumberField Matrix Module Pointwise ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

omit [HasPrimitiveRoot5040 E] in
lemma commonLink_comm : commonLink γ γ' = commonLink γ' γ := by sorry

omit [HasPrimitiveRoot5040 E] in
lemma linkCorank_comm : S.linkCorank γ γ' = S.linkCorank γ' γ := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma linkCorank_eq_zero_iff : S.linkCorank γ γ' = 0 ↔ link γ = link γ' := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma le_finrank_commonLink_add (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    𝔰.k ≤ finrank E (commonLink γ γ') + S.linkCorank γ γ' + (j - 𝔰.ϱ) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma termDisc_eq_zero_iff_of_link_eq (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ')
    (h_link : link γ = link γ') : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma abs_norm_det_smul {i : ℕ} {a : E} {r : ℝ} (ha : ∀ v : InfinitePlace E, ‖Φ v a‖ = r)
    (A : Matrix (Fin i) (Fin i) E) :
    |(Algebra.norm ℚ (a • A).det : ℝ)| =
      r ^ (2 * i * numInfPlaces E) * |(Algebra.norm ℚ A.det : ℝ)| := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma positiveGram_posDef (w : InfinitePlace E) : (S.positiveGram.map (Φ w)).PosDef := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma abs_norm_det_gram_sub_le {i : ℕ} {b b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (h_gram : b'ᴴ * S.positiveGram * b' = bᴴ * S.positiveGram * b) :
    |(Algebra.norm ℚ ((b - b')ᴴ * S.positiveGram * (b - b')).det : ℝ)| ≤
      (2 ^ 2) ^ (2 * i * numInfPlaces E) *
        |(Algebra.norm ℚ (bᴴ * S.positiveGram * b).det : ℝ)| := by sorry

def sourceCols {σ : Type} (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E) :
    Matrix 𝔰.MiddleIndex σ E :=
  (of fun a : σ ↦ linkSource E 𝔰 (y.col a))ᵀ

omit [HasPrimitiveRoot5040 E] in

lemma conjTranspose_mul_mul_apply_eq_dotProduct {m σ : Type} [Fintype m] (Q : Matrix m m E)
    (y y' : Matrix m σ E) (a a' : σ) :
    (yᴴ * Q * y') a a' = star (y.col a) ⬝ᵥ Q *ᵥ y'.col a' := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma gram_linkMetric_eq_gram_sourceCols {i : ℕ}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ) :
    yᴴ * S.linkMetric * y = (sourceCols y)ᴴ * S.positiveGram * sourceCols y := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma gram_linkForm_eq_gram_sourceCols_sub {i : ℕ}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ)
    (hy' : colSpan y' ≤ link γ') {b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (hb' : ∀ l : Fin i, linkIsometry γ (b'.col l) = linkIsometry γ' ((sourceCols y').col l)) :
    yᴴ * S.linkForm * y' = (sourceCols y)ᴴ * S.positiveGram * (sourceCols y' - b') := by sorry

lemma one_le_mul_linkDiscSq {i : ℕ} {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E}
    (hy : colSpan y ≤ link γ) (hy' : colSpan y' ≤ link γ') {v v' : GL (Fin i) (𝔸f E)}
    (h_det : (yᴴ * S.linkForm * y').det ≠ 0)
    (h_int : IsIntMatrix (Ô E)
      (v.valᴴ * (finAdeleMatrix ((S.M⁻¹ : E) • (yᴴ * S.linkForm * y')) * v'.val))) :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq y v * S.linkDiscSq y' v') := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma det_conjTranspose_mul_linkForm_mul_ne_zero {ρ : Type} [Fintype ρ] {i : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) ρ E}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hm : colSpan m ≤ link γ')
    (hmy : colSpan (fromCols m y) = link γ) (hy' : colSpan y' ≤ link γ')
    (hy'_indep : ∀ t : Fin i → E, y' *ᵥ t ∈ link γ' ⊓ link γ → t = 0) :
    (yᴴ * S.linkForm * y').det ≠ 0 := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma gram_finAdeleMatrix_mul {n σ τ ι : Type} [Fintype n] [Fintype σ] [Fintype τ] (r : E)
    (B : Matrix n n E) (a : Matrix n σ E) (b : Matrix n τ E) (w : Matrix σ ι (𝔸f E))
    (w' : Matrix τ ι (𝔸f E)) :
    (finAdeleMatrix a * w)ᴴ * finAdeleMatrix (r • B) * (finAdeleMatrix b * w') =
      wᴴ * (finAdeleMatrix (r • (aᴴ * B * b)) * w') := by sorry

lemma LinkSplitting.one_le_mul_linkDiscSq {x' i : ℕ} (D : S.LinkSplitting c c' j x γ γ' i)
    (D' : S.LinkSplitting c c' j' x' γ' γ i) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq D.complCols D.complLattice * S.linkDiscSq D'.complCols D'.complLattice) := by sorry

lemma levelGauge_pos (h_over : γ ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ) :
    0 < S.levelGauge j c c' γ := by sorry

seal Finset.univ in

lemma torsionIndex_mul_discriminant_commonPart_le (h_agrees : S.Agrees s)
    (h_meet : x ≤ S.meetNorm s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    S.torsionIndex (S.translateByClassReps c c' γ) *
          discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
        (S.torsionIndex (S.translateByClassReps c c' γ') *
          discriminant (finrank E (commonLink γ' γ)) (S.commonPart c c' γ' γ)) *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := by sorry

lemma frameImage_conjTranspose_mulVec {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R}
    (k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (a : Fin 𝔰.ϱ → R) (m : 𝔰.MiddleIndex → R) :
    ((frameImage k)ᴴ * T.splitGram) *ᵥ (a ⊕ᵥ (m ⊕ᵥ 0)) =
      (isotropicRows (T.frameGram k))ᴴ *ᵥ a + ((frameMiddle k)ᴴ * T) *ᵥ m := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma mulVec_sub_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → E} {v : 𝔰.κ → E}
    (hv : v ∈ commonLink γ γ') {t : 𝔰.BesselIndex → E} (ht : t = a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0))
    (h_orth : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ t = 0) :
    (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ
        ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ t) - t ∈
      colSpan (isotropicFramePair γ') := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma exists_sub_one_mul_eq_isotropicFramePair_mul_add {r : ℕ} {p : Matrix 𝔰.κ (Fin r) E}
    (hp : colSpan p ≤ commonLink γ γ') {P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin r) E}
    (hP : P = fromBlocks 1 0 0 (fromRows (fromRows p 0) 0)) :
    ∃ (W : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ Fin r) E)
      (Z : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E),
      ((↑(γ' * γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1) * P =
        isotropicFramePair γ' * W +
          Z * ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma translateByClassReps_mul_classCoord (δ : S.G E) :
    (S.translateByClassReps c c δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) * S.classCoord c =
      S.classCoord c * finAdeleMatrix (δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) := by sorry

lemma sub_one_mulVec_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → 𝔸f E} {v : 𝔰.κ → 𝔸f E}
    (hv : v ∈ saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ'))
    {y : 𝔰.BesselIndex → 𝔸f E} (hy : y = a ⊕ᵥ (S.classCoordX₀ c *ᵥ v ⊕ᵥ 0))
    (h_orth : ((frameImage (S.translateByClassReps c c' γ :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
      (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ y = 0) :
    ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *ᵥ y ∈
      colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) := by sorry

lemma map_commonPart_le (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c') :
    (S.commonPart c c' γ γ').map
        (((frameMiddle (S.translateByClassReps c c' γ' :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
          S.latticeMiddle (𝔸f E) * S.classCoordX₀ c).mulVecLin.restrictScalars (Ô E)) ≤
      (intVectors (Ô E) 𝔰.BesselIndex ⊓
          (colSpan (isotropicFramePair (S.translateByClassReps c c' γ'))).restrictScalars (Ô E)).map
          (S.ideleM •
            ((frameImage (S.translateByClassReps c c' γ' :
              Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
              (S.latticeMiddle (𝔸f E)).splitGram).mulVecLin.restrictScalars (Ô E)) ⊔
        S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ')))ᴴ := by sorry

lemma pairLattice_eq_commonPart_inf :
    S.pairLattice c c' γ γ' = S.commonPart c c' γ γ' ⊓ S.termLattice c c' γ' := by sorry

lemma submoduleIndex_pairLattice_dvd_torsionIndex (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    submoduleIndex (S.pairLattice c c' γ γ') (S.commonPart c c' γ γ') ∣
      S.torsionIndex (S.translateByClassReps c c' γ') := by sorry

lemma isLatticeOfRank_and_pairDiscriminant_le (h_agrees : S.Agrees s)
    (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ') ∧
    S.pairDiscriminant c c' γ γ' ≤
      discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
        S.torsionIndex (S.translateByClassReps c c' γ') := by sorry

lemma isLatticeOfRank_pairLattice (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ') := by sorry

lemma one_le_pairDiscriminant (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    1 ≤ S.pairDiscriminant c c' γ γ' := by sorry

lemma pairLattice_comm : S.pairLattice c c' γ γ' = S.pairLattice c c' γ' γ := by sorry

lemma pairDiscriminant_comm : S.pairDiscriminant c c' γ γ' = S.pairDiscriminant c c' γ' γ := by sorry

seal Finset.univ in

theorem pairDiscriminant_sq_le (h_agrees : S.Agrees s) (h_meet : x ≤ S.meetNorm s)
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    (S.pairDiscriminant c c' γ γ' *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ)) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := by sorry

lemma IsNear.levelGauge_le [S.IsAdmissible] (h_near : S.IsNear γ) (h_over : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) : S.levelGauge j c c' γ ≤ S.discriminantBound := by sorry

end New.Filling
