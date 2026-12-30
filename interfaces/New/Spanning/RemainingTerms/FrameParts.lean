import New.Spanning.RemainingTerms.Data
import New.Spanning.RemainingTerms.FrameCount

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

lemma finAdeleMatrix_mul {l m n : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m n E) :
    finAdeleMatrix (A * B) = finAdeleMatrix A * finAdeleMatrix B := by sorry

lemma finAdeleMatrix_add {m n : Type} (A B : Matrix m n E) :
    finAdeleMatrix (A + B) = finAdeleMatrix A + finAdeleMatrix B := by sorry

lemma exists_mul_eq_of_finAdeleMatrix_mul_eq {m n ι : Type} [Fintype m] [Fintype n]
    {M : Matrix m n E}
    {T : Matrix m ι E} {U : Set (Matrix n ι (𝔸f E))} (hU : IsOpen U) {s : Matrix n ι (𝔸f E)}
    (hs : s ∈ U) (h_solves : finAdeleMatrix M * s = finAdeleMatrix T) :
    ∃ w : Matrix n ι E, finAdeleMatrix w ∈ U ∧ M * w = T := by sorry

lemma exists_isIntMatrix_mul_eq_of_col_mem {σ τ ι : Type} [Fintype ι] {M : Matrix σ τ (𝔸f E)}
    {ξ : Matrix σ ι (𝔸f E)} (h_col : ∀ j : τ, M.col j ∈ colLattice (Ô E) ξ) :
    ∃ W : Matrix ι τ (𝔸f E), IsIntMatrix (Ô E) W ∧ ξ * W = M := by sorry

lemma colLattice_smul {σ ι : Type} [Fintype ι] (a : (𝔸f E)ˣ) (M : Matrix σ ι (𝔸f E)) :
    colLattice (Ô E) (a • M) = a • colLattice (Ô E) M := by sorry

lemma injective_restrictScalars_mulVecLin {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} {l : Matrix τ κ (𝔸f E)} (hl : l * m = 1) :
    Function.Injective (m.mulVecLin.restrictScalars (Ô E)) := by sorry

lemma isIntMatrix_mul_finAdeleMatrix_inv_smul {σ κ n : Type} [Fintype κ] {H : Matrix σ κ (𝔸f E)}
    {v : Matrix κ n E} {δ : E} (hδ : δ ≠ 0) {d : (𝔸f E)ˣ} (hd : d.val = δ)
    (h_mem : ∀ i : n, ((↑) : E → 𝔸f E) ∘ v.col i ∈ d • preimageLattice (Ô E) H) :
    IsIntMatrix (Ô E) (H * finAdeleMatrix (δ⁻¹ • v)) := by sorry

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma submoduleIndex_colLattice_mul {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} (hm : HasLeftInv m) {A : GL τ (𝔸f E)} (hA : IsIntMatrix (Ô E) A.val) :
    submoduleIndex (colLattice (Ô E) (m * A.val)) (colLattice (Ô E) m) = genIndex A.val.det := by sorry

lemma submoduleIndex_colLattice_gram_transpose {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ}
    {y : Matrix κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by sorry

section Saturated

variable {κ P : Type} [Fintype κ] [DecidableEq κ] [Fintype P] {H' : Matrix κ P (𝔸f E)}
  {H : Matrix P κ (𝔸f E)}

lemma coe_mem_saturatedLattice (h_inv : H' * H = 1) {V : Submodule E (κ → E)} {v : κ → E}
    (hv : v ∈ V) (hv_int : ((↑) : E → 𝔸f E) ∘ v ∈ preimageLattice (Ô E) H) :
    ((↑) : E → 𝔸f E) ∘ v ∈ saturatedLattice h_inv V := by sorry

lemma submoduleIndex_smul_saturatedLattice (h_inv : H' * H = 1) (V : Submodule E (κ → E))
    {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ) =
      genIndex d.val ^ finrank E V := by sorry

end Saturated

def framePartX₀ (γ : S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (frameMiddle γ.val.val).toRows₁

omit [HasPrimitiveRoot5040 E] in

lemma frameProducts_castSucc_apply (γ : S.G E) (i : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ i.castSucc a = γ.val.val (.inr (.inr i)) (𝔰.besselFrame a) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma frameProducts_top_apply (γ : S.G E) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ 𝔰.top a = -(S.N : E) * γ.val.val 𝔰.z (𝔰.besselFrame a) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma apply_inr_besselFrame_eq {γ γ' : S.G E} (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a) := by sorry

lemma exists_framePartX₀_mul_eq_sub_smul (c : S.Classes) {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hη : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η)) :
    ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) •
        (η * isotropicRows (S.frameProducts γ)) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma frameMiddle_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    frameMiddle (S.translateByClassReps c c' γ).val.val =
      (S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))) *
        finAdeleMatrix (frameMiddle γ.val.val) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma frameMiddle_translateByClassReps_mul_classCoordX₀ (c c' : S.Classes) (γ : S.G E) :
    (frameMiddle (S.translateByClassReps c c' γ).val.val)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c =
      (finAdeleMatrix (framePartX₀ γ))ᴴ := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma col_framePartX₀_sub_mem {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ' = S.frameProducts γ) (i : Fin (𝔰.ϱ + 1)) :
    ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ S.classLatticeX₀ c := by sorry

structure IsLift {r : ℕ} (γ : S.G E) (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E))
    (w : Matrix (Fin 𝔰.ϱ) (Fin r) E) : Prop where

  isIntMatrix : IsIntMatrix (Ô E) (finAdeleMatrix w * a.val)

  orthogonal : (framePartX₀ γ)ᴴ * y + (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w) = 0

omit [HasPrimitiveRoot5040 E] in

lemma exists_isLift {c c' : S.Classes} {γ : S.G E} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)}
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c c' γ) :
    ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift γ y a w := by sorry

lemma submoduleIndex_gram_eq_discriminant_sq {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma exists_conjTranspose_mul_eq_of_row_mem {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} {w : Matrix (Fin 𝔰.ϱ) (Fin r) E} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_rows : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧ ηᴴ * y = w := by sorry

lemma IsLift.exists_conjTranspose_framePartX₀_mul_eq_neg {c : S.Classes} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {γ : S.G E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_congr : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w' * a.val) i - (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * γ))ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by sorry

noncomputable def complementLattice (S : Filling E 𝔰) {r : ℕ} (c : S.Classes)
    (y : Matrix 𝔰.κ (Fin r) E) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (LinearMap.ker yᴴ.mulVecLin)

lemma coe_mem_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {v : 𝔰.κ → E}
    (h_orthogonal : yᴴ *ᵥ v = 0) (hv : ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c) :
    ((↑) : E → 𝔸f E) ∘ v ∈ S.complementLattice c y := by sorry

lemma submoduleIndex_smul_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {l : ℕ} (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • S.complementLattice c y) (S.complementLattice c y) : ℝ) =
      genIndex d.val ^ l := by sorry

variable {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ γ' : S.G E}

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.sum_norm_sq_sub_mul_inv_lt_one (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val ∨ k = 𝔰.top) (w : InfinitePlace E) :
    ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeading j (S.frameProducts γ))⁻¹) i k)‖ ^ 2 < 1 := by sorry

lemma HasCellRank.exists_framePartX₀_sub_eq {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E, IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧
      framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) := by sorry

lemma HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u * γ') = framePartX₀ γ := by sorry

variable [S.IsAdmissible]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in

lemma genIndex_algebraMap_le_pow_of_norm_sq_le {x : E} {e : ℕ}
    (h_place : ∀ v : InfinitePlace E, ‖Φ v x‖ ^ 2 ≤ S.b ^ e) :
    genIndex (x : 𝔸f E) ≤ S.b ^ (e * numInfPlaces E) := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma IsNear.genIndex_M_mul_leadingMinor_le {γ : S.G E} (j : Fin (𝔰.ϱ + 2)) (h_near : S.IsNear γ) :
    genIndex ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by sorry

omit [S.IsAdmissible] in

lemma frameModulus_mem_integralAdeles_of_isIntegral {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    (S.frameModulus j Z : 𝔸f E) ∈ Ô E := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma IsNear.genIndex_frameModulus_le {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h_near : S.IsNear γ) :
    genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by sorry

end New.Filling
