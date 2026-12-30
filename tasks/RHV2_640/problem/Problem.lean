import New.Spanning.RemainingTerms.Data
import New.Spanning.Unfolding.TermStructure

noncomputable section

open Matrix Sum NumberField

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}
  {j : Fin (𝔰.ϱ + 2)}

def linkVectors (γ : S.G E) : Matrix 𝔰.MiddleIndex (Fin 2) E :=
  (of ![Pi.single (inr ()) 1, (linkIsometry γ).symm (Pi.single (inr ()) 1)])ᵀ

abbrev lastFramePair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G) :
    Matrix 𝔰.BesselIndex (Fin 2) R :=
  (framePair k).submatrix id ![inr 𝔰.top, inl 𝔰.top]

lemma linkVectors_mulVec (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a =
      ![S.N * a (inr ()), S.N * linkIsometry γ a (inr ())] := by sorry

theorem linkVectors_mulVec_eq_zero_iff (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a = 0 ↔ a ∈ (linkedX₀ γ).map (inclPositive E 𝔰) := by sorry

lemma frameImage_conjTranspose_mulVec_eq_zero_iff (γ : S.G E) (y : 𝔰.BesselIndex → E) :
    ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ y = 0 ↔
      (∀ a : Fin 𝔰.ϱ,
        ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y) (eStar a) = 0) ∧
      ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y) 𝔰.z = 0 := by sorry

lemma linkIsometry_perpToPositive_apply (γ : S.G E) (y : isotropicPerp γ) :
    linkIsometry γ (perpToPositive γ y) (inr ()) = y.val 𝔰.z := by sorry

lemma linkVectors_mulVec_perpToPositive (γ : S.G E) (y : isotropicPerp γ) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ perpToPositive γ y =
      -(((lastFramePair γ)ᴴ * S.ratGram) *ᵥ y.val) := by sorry

lemma isIntMatrix_lastFramePair_mul (k : S.latticeStabilizer) :
    IsIntMatrix (Ô E) ((lastFramePair k.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) := by sorry

theorem linkVectors_mulVec_perpToPositive_mem {c c' : S.Classes} {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (y : isotropicPerp γ)
    (hy : ((↑) : E → 𝔸f E) ∘ y.val ∈ preimageLattice (Ô E) (S.classCoord c)) :
    ((↑) : E → 𝔸f E) ∘ (((linkVectors γ)ᴴ * S.positiveGram) *ᵥ perpToPositive γ y) ∈
      intVectors (Ô E) (Fin 2) := by sorry

lemma elim_mem_preimageLattice_classCoord_iff (c : S.Classes) (a : Fin 𝔰.ϱ → E) (v : 𝔰.κ → E) :
    ((↑) : E → 𝔸f E) ∘ (a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0) : 𝔰.BesselIndex → E) ∈
        preimageLattice (Ô E) (S.classCoord c) ↔
      (∀ i : Fin 𝔰.ϱ, (a i : 𝔸f E) ∈ Ô E) ∧ ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c := by sorry

theorem exists_lift_mem_linkedX₀_iff_exists_orthogonal (c : S.Classes) (γ : S.G E) (v : 𝔰.κ → E) :
    ((∃ y : isotropicPerp γ,
        ((↑) : E → 𝔸f E) ∘ y.val ∈ preimageLattice (Ô E) (S.classCoord c) ∧
        (∀ i : Fin 𝔰.ϱ, S.ideleM⁻¹ • (y.val (inl i) : 𝔸f E) ∈ Ô E) ∧
        perpToPositive γ y = v ⊕ᵥ 0) ∧
      v ∈ linkedX₀ γ) ↔
    (((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c ∧
      ∃ a : Fin 𝔰.ϱ → E, (∀ i : Fin 𝔰.ϱ, S.ideleM⁻¹ • (a i : 𝔸f E) ∈ Ô E) ∧
        ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ
          (a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0)) = 0) := by sorry

theorem HasCellRank.exists_linkIsometry_symm_eq_smul (hγ : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) :
    ∃ μ : E, (linkIsometry γ).symm (Pi.single (inr ()) 1) = μ • Pi.single (inr ()) 1 := by sorry

lemma HasCellRank.termDisc_eq_mul_linkIsometry_symm (hγ : S.HasCellRank j γ) :
    S.termDisc γ =
      leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j) *
        (1 - star ((linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())) *
          (linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())) := by sorry

lemma gram_linkVectors (γ : S.G E) :
    (linkVectors γ)ᴴ * S.positiveGram * linkVectors γ =
      !![(S.N : E), S.N * (linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ());
        S.N * star ((linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())), S.N] := by sorry

lemma HasCellRank.det_gram_linkVectors_mul (hγ : S.HasCellRank j γ) :
    ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det *
        (leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j)) =
      S.N ^ 2 * S.termDisc γ := by sorry

lemma HasCellRank.norm_det_gram_linkVectors (hγ : S.HasCellRank j γ) (v : InfinitePlace E) :
    ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ 2 * ‖Φ v (S.termDisc γ)‖ / ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 := by sorry

theorem linearIndependent_linkVectors (h_disc : S.termDisc γ ≠ 0) :
    LinearIndependent E (linkVectors γ).col := by sorry

theorem prod_norm_det_gram_linkVectors [HasPrimitiveRoot5040 E] (h_disc : S.termDisc γ ≠ 0)
    (c c' : S.Classes) :
    ∏ v : InfinitePlace E, ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ numInfPlaces E * S.termDiscNorm γ / S.minorGauge ⊤ c c' γ := by sorry

theorem linearIndependent_linkVectors_and_prod_norm_det [HasPrimitiveRoot5040 E]
    (h_disc : S.termDisc γ ≠ 0) (c c' : S.Classes) :
    LinearIndependent E (linkVectors γ).col ∧
    ∏ v : InfinitePlace E, ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ numInfPlaces E * S.termDiscNorm γ / S.minorGauge ⊤ c c' γ := by sorry

def zFormIndex : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ ↦ 1) fun _ ↦ 0

lemma zFormIndex_injective : zFormIndex.Injective := by sorry

def linkVectorPairs (γ : S.G E) : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E :=
  (of fun a : Unit ⊕ Unit ↦
    ((linkSourceEquiv γ).symm (-(linkVectors γ).col (zFormIndex a))).val)ᵀ

lemma col_linkVectorPairs_mem (γ : S.G E) (a : Unit ⊕ Unit) : (linkVectorPairs γ).col a ∈ link γ := by sorry

lemma linkSource_col_linkVectorPairs (γ : S.G E) (a : Unit ⊕ Unit) :
    linkSource E 𝔰 ((linkVectorPairs γ).col a) = -(linkVectors γ).col (zFormIndex a) := by sorry

lemma conjTranspose_linkVectorPairs_mul_mulVec_apply {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (a : Unit ⊕ Unit) :
    (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ p) a =
      -(((linkVectors γ)ᴴ * S.positiveGram) *ᵥ linkSource E 𝔰 p) (zFormIndex a) := by sorry

omit [CMType E] in
lemma col_mem_of_colSpan_le {m σ : Type} [Fintype σ] {y : Matrix m σ E} {V : Submodule E (m → E)}
    (hy : colSpan y ≤ V) (a : σ) : y.col a ∈ V := by sorry

lemma linkVectorPairs_mul_linkMetric_mul {σ : Type} [Fintype σ]
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E} (hw : colSpan w ≤ link γ) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * w = zRowBlockDiagonal (S.ratMiddle E) * w := by sorry

lemma gram_linkVectorPairs (γ : S.G E) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * linkVectorPairs γ =
      ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix zFormIndex zFormIndex := by sorry

end New.Filling
