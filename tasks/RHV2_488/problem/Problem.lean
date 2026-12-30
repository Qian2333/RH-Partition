import Lib.Weil.Periods.PointLattice

open Matrix

noncomputable section

namespace New

section DegreeZeroPart

variable {R ι ι' ι'' : Type*} [CommRing R] {w : ι → ℤ} {w' : ι' → ℤ} {w'' : ι'' → ℤ}

def degreeZeroPart (w' : ι' → ℤ) (w : ι → ℤ) (A : Matrix ι' ι R) : Matrix ι' ι R :=
  of fun i k ↦ if w' i = w k then A i k else 0

lemma degreeZeroPart_apply (A : Matrix ι' ι R) (i : ι') (k : ι) :
    degreeZeroPart w' w A i k = if w' i = w k then A i k else 0 := by sorry

lemma hasDegreeGe_degreeZeroPart (A : Matrix ι' ι R) :
    HasDegreeGe w' w 0 (degreeZeroPart w' w A) := by sorry

lemma HasDegreeGe.sub_degreeZeroPart {A : Matrix ι' ι R} (hA : HasDegreeGe w' w 0 A) :
    HasDegreeGe w' w 1 (A - degreeZeroPart w' w A) := by sorry

lemma degreeZeroPart_one [DecidableEq ι] : degreeZeroPart w w (1 : Matrix ι ι R) = 1 := by sorry

lemma degreeZeroPart_mul [Fintype ι'] {A : Matrix ι'' ι' R} {B : Matrix ι' ι R}
    (hA : HasDegreeGe w'' w' 0 A) (hB : HasDegreeGe w' w 0 B) :
    degreeZeroPart w'' w (A * B) = degreeZeroPart w'' w' A * degreeZeroPart w' w B := by sorry

lemma IsIntMatrix.degreeZeroPart {O : Subring R} {A : Matrix ι' ι R} (hA : IsIntMatrix O A) :
    IsIntMatrix O (degreeZeroPart w' w A) := by sorry

variable [StarRing R]

lemma HasDegreeGe.conjTranspose {d : ℤ} {A : Matrix ι' ι R} (hA : HasDegreeGe w' w d A) :
    HasDegreeGe (-w) (-w') d Aᴴ := by sorry

lemma degreeZeroPart_conjTranspose (A : Matrix ι' ι R) :
    degreeZeroPart (-w) (-w') Aᴴ = (degreeZeroPart w' w A)ᴴ := by sorry

end DegreeZeroPart

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

lemma isPrimitiveMatrix_submatrix_of_mem_intGL {κ : Type} [DecidableEq κ] {a : GL ι (𝔸f E)}
    (ha : a ∈ intGL ι (Ô E)) {p : κ → ι} (hp : Function.Injective p) :
    IsPrimitiveMatrix (Ô E) (a.val.submatrix id p) := by sorry

lemma Space.frame_mul_conjTranspose (x : Gf E ι) :
    (V.xFin * x.val).val * (V.xFin * x.val).valᴴ = V.J⁻¹.map (algebraMap E (𝔸f E)) := by sorry

lemma exists_gram_eq_degreeZeroPart [HasPrimitiveRoot5040 E] {w : ι → ℤ} {k : GL ι (𝔸f E)}
    (hk : k ∈ intGL ι (Ô E)) (hG_deg : HasDegreeGe (-w) w 0 (k.valᴴ * k.val))
    (hG'_deg : HasDegreeGe w (-w) 0 (k⁻¹.val * k⁻¹.valᴴ)) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe w w 1 (n.val - 1) ∧
      n.valᴴ * (k.valᴴ * k.val) * n.val = degreeZeroPart (-w) w (k.valᴴ * k.val) := by sorry

namespace Grading

lemma exists_basis_hasDegreeGe (Z : GL ι (𝔸f E)) :
    ∃ b : GL ι (𝔸f E),
      Z⁻¹ * b ∈ intGL ι (Ô E) ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val := by sorry

lemma map_gradedGram_apply_eq_zero [Fintype X]
    (M : E) {i k : ι} (h_ne : -Y.gradeOf i ≠ Y.gradeOf k) :
    (gradedGram Y.indexEquiv M).map (algebraMap E (𝔸f E)) i k = 0 := by sorry

lemma degreeZeroPart_mulVec_gradeProj (A : Matrix ι ι (𝔸f E)) (e : ℤ) (y : ι → 𝔸f E) :
    degreeZeroPart Y.gradeOf Y.gradeOf A *ᵥ Y.gradeProj e y =
      Y.gradeProj e (degreeZeroPart Y.gradeOf Y.gradeOf A *ᵥ y) := by sorry

lemma exists_gram_mul_eq_gram_degreeZeroPart [Fintype X]
    [HasPrimitiveRoot5040 E] {x : Gf E ι} {b : GL ι (𝔸f E)}
    (hb_int : (V.xFin * x.val)⁻¹ * b ∈ intGL ι (Ô E))
    (hb_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val)
    (hb_inv_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe Y.gradeOf Y.gradeOf 1 (n.val - 1) ∧
      (b.val * n.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) * (b.val * n.val) =
        (degreeZeroPart Y.gradeOf Y.gradeOf b.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) *
          degreeZeroPart Y.gradeOf Y.gradeOf b.val := by sorry

lemma exists_isGraded [Fintype X] [HasPrimitiveRoot5040 E] (x : Gf E ι) :
    ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) := by sorry

end Grading

end New

end
