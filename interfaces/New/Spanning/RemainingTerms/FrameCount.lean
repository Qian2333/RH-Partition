import Lib.GLn.SchurModule.Basic
import New.Spanning.Unfolding.ReducedPoints

section MiddleRelation

open Matrix Finset Pointwise Fin

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {c : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

lemma HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le (h : S.HasCellRank j γ)
    (k : Fin (𝔰.ϱ + 1)) (hk : k.val < j → k = 𝔰.top) :
    let y : 𝔰.BesselIndex → E := frameImage γ *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ k

    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧

    ∀ v : NumberField.InfinitePlace E, 5 * ∑ i : 𝔰.κ, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ 1 := by sorry

lemma col_eq_zero_of_norm_lt_one {n : Type} {l : Matrix 𝔰.κ n E}
    (hl_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l)) {i : n}
    (h_short : ∀ v : NumberField.InfinitePlace E, ∑ a : 𝔰.κ, ‖Φ v (l a i)‖ ^ 2 < 1) :
    l.col i = 0 := by sorry

lemma IsNearTermAt.eq_of_frameImage_eq [S.IsAdmissible]
    {t : S.reducedImage besselS} {p p' : S.Classes × S.G E}
    {u u' : S.G E} (hu : u ∈ S.classUnipotent₀ c) (hu' : u' ∈ S.classUnipotent₀ c)
    (hp : S.IsNearTermAt c t p) (hp' : S.IsNearTermAt c t p')
    (h_frame : frameImage (u * p.2).val.val = frameImage (u' * p'.2).val.val) :
    p = p' := by sorry

end New.Filling

end MiddleRelation

namespace New.Filling

open NumberField Matrix Finset Norms.L2Operator

lemma norm_adjugate_le {n : ℕ} {B : ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : ∀ i j : Fin (n + 1), ‖A i j‖ ≤ B) (i j : Fin (n + 1)) :
    ‖A.adjugate i j‖ ≤ (n ^ 2 * B) ^ n := by sorry

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma norm_adjugate_le_pow {e : ℕ} {A : 𝔰.FrameMatrix}
    (hA : ∀ i j : Fin (𝔰.ϱ + 1), ‖A i j‖ ≤ S.b ^ e) (i j : Fin (𝔰.ϱ + 1)) :
    ‖A.adjugate i j‖ ≤ S.b ^ ((2 + e) * 𝔰.ϱ) := by sorry

lemma norm_coeff_le_norm_sum_frameVector {y : 𝔰.G₁} (h_box : y ∈ frameBox S.frameBoxRadius)
    (h_size : besselLength y ≤ S.b ^ (7 * 𝔰.n)) (x : Fin (𝔰.ϱ + 1) → ℂ) (a : Fin (𝔰.ϱ + 1)) :
    ‖x a‖ ≤ S.b ^ (46 * 𝔰.n ^ 2) * ‖∑ l : Fin (𝔰.ϱ + 1), x l • frameVector y l‖ := by sorry

lemma sum_smul_frameVector_eq (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E)
    (x : Fin (𝔰.ϱ + 1) → E) :
    ∑ k : Fin (𝔰.ϱ + 1), (Φ v (x k) / S.basisScale v (𝔰.besselFrame k)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) k =
      .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        fun i : 𝔰.BesselIndex ↦ Φ v ((frameImage γ *ᵥ x) i) / S.basisScale v i) := by sorry

lemma norm_basisScale_besselFrame_le [S.IsAdmissible] (v : InfinitePlace E) (a k : Fin (𝔰.ϱ + 1)) :
    ‖S.basisScale v (𝔰.besselFrame a)‖ ≤
      S.b ^ (23 * 𝔰.ϱ) * ‖S.basisScale v (𝔰.besselFrame k)‖ := by sorry

lemma norm_sum_div_basisScale_smul_frameVector_le [S.IsAdmissible] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) {x : Fin (𝔰.ϱ + 1) → ℂ} {B : ℝ}
    (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a : Fin (𝔰.ϱ + 1)) :
    ‖∑ k : Fin (𝔰.ϱ + 1), (x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by sorry

lemma IsNear.norm_adjugate_paddedLeading_le [S.IsAdmissible] {γ : S.G E} (h_near : S.IsNear γ)
    (j : Fin (𝔰.ϱ + 2)) (v : InfinitePlace E) (k l : Fin (𝔰.ϱ + 1)) :
    ‖Φ v ((paddedLeading j (S.frameProducts γ)).adjugate k l)‖ ≤
      S.b ^ ((2 + 134 * 𝔰.n) * 𝔰.ϱ) := by sorry

noncomputable def sharedVectors (S : Filling E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) :
    Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
  of fun (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) ↦
    if j.val ≤ k.val then
      (frameImage γ.val.val * (paddedLeading j (S.frameProducts γ)).adjugate) (.inl a) k
    else 0

lemma HasCellRank.exists_frameImage_one_mulVec_eq {S : Filling E 𝔰} [HasPrimitiveRoot5040 E]
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ w =
        frameImage γ *ᵥ (paddedLeading j (S.frameProducts γ)).adjugate.col k := by sorry

lemma frameProducts_mul_of_mem_besselU0 {S : Filling E 𝔰} {u : S.G E} (hu : u ∈ besselU0)
    (γ : S.G E) : S.frameProducts (u * γ) = S.frameProducts γ := by sorry

lemma HasCellRank.sharedVectors_mul_of_mem_besselU0 {S : Filling E 𝔰} [HasPrimitiveRoot5040 E]
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {u : S.G E} (hu : u ∈ besselU0) :
    S.sharedVectors j (u * γ) = S.sharedVectors j γ := by sorry

lemma HasCellRank.norm_sharedVectors_le [S.IsAdmissible] [HasPrimitiveRoot5040 E]
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) (h_near : S.IsNear γ)
    (v : InfinitePlace E) (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    ‖Φ v (S.sharedVectors j γ a k)‖ ≤ S.b ^ (182 * 𝔰.n ^ 2) := by sorry

end New.Filling

section FrameCount

open Matrix Finset Fin Pointwise

namespace New.Filling

section Skew

variable {R m n : Type} [CommRing R] [StarRing R] [Fintype m] [Fintype n]

def skewSolution (P μ : Matrix m n R) (α : Matrix n m R) (δ : R) : Matrix m m R :=
  star δ • (μ * α) - δ • (μ * α)ᴴ - αᴴ * (Pᴴ * μ) * α

variable {P μ : Matrix m n R} {α : Matrix n m R} {δ : R}

lemma conjTranspose_skewSolution (h_gram : μᴴ * P = -(Pᴴ * μ)) :
    (skewSolution P μ α δ)ᴴ = -skewSolution P μ α δ := by sorry

lemma skewSolution_mul (h_gram : μᴴ * P = -(Pᴴ * μ)) (h_solve : μ * α * P = δ • μ) :
    skewSolution P μ α δ * P = (δ * star δ) • μ := by sorry

lemma isIntMatrix_skewSolution {O : Subring R} [IsStarStable O] (hP : IsIntMatrix O P)
    (hμ : IsIntMatrix O μ) (hα : IsIntMatrix O α) (hδ : δ ∈ O) :
    IsIntMatrix O (skewSolution P μ α δ) := by sorry

end Skew

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

noncomputable def frameModulus (S : Filling E 𝔰) (j : Fin (𝔰.ϱ + 2))
    (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E) : E :=
  S.M • (paddedLeading j Z * (paddedLeading j Z)ᴴ).det

variable {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}

lemma isStarStable_comap_Ô [HasPrimitiveRoot5040 E] :
    IsStarStable ((Ô E).comap (algebraMap E (𝔸f E))) := by sorry

lemma frameModulus_ne_zero (h_minor : leadingMinor Z j ≠ 0) : S.frameModulus j Z ≠ 0 := by sorry

lemma isIntMatrix_paddedLeading [HasPrimitiveRoot5040 E] {𝔰 : Shape} {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) (paddedLeading j Z) := by sorry

lemma mul_paddedLeading_eq_submatrix_mul_isotropicRows {R m : Type} [CommRing R] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R} {η : Matrix m (Fin (𝔰.ϱ + 1)) R}
    (h_zero : ∀ (i : m) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val ∨ k = 𝔰.top → η i k = 0) :
    η * paddedLeading j Z = η.submatrix id Fin.castSucc * isotropicRows Z := by sorry

lemma mul_adjugate_mul_isotropicRows {E : Type} [Field E] {𝔰 : Shape} {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (h_zero : ∀ (i : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val ∨ k = 𝔰.top →
      (X * (paddedLeading j Z).adjugate) i k = 0) :
    X * (paddedLeading j Z).adjugate.submatrix id castSucc * isotropicRows Z =
      (paddedLeading j Z).det • X := by sorry

lemma mulVec_adjugate_top_eq_zero (hj : 𝔰.ϱ < j.val) (h_minor : leadingMinor Z j ≠ 0)
    {μ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
      (h_gram : μᴴ * isotropicRows Z = -((isotropicRows Z)ᴴ * μ)) :
    μ *ᵥ (paddedLeading j Z).adjugate.col 𝔰.top = 0 := by sorry

lemma inclMatrix_conjTranspose_mul_frameImage (γ : S.G E) :
    (inclMatrix E (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ * S.ratGram * frameImage γ.val.val =
      isotropicRows (S.frameProducts γ) := by sorry

lemma conjTranspose_mul_isotropicRows_eq_neg {γ γ' : S.G E} {ξ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (h_add : frameImage γ'.val.val = frameImage γ.val.val + fromRows ξ 0) :
    ξᴴ * isotropicRows (S.frameProducts γ) = -((isotropicRows (S.frameProducts γ))ᴴ * ξ) := by sorry

lemma frameImage_sub_mul_adjugate_apply_eq_zero {γ γ' : S.G E}
    (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_shared : S.sharedVectors j γ' = S.sharedVectors j γ) (i : Fin 𝔰.ϱ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ((frameImage γ'.val.val - frameImage γ.val.val).toRows₁ *
      (paddedLeading j (S.frameProducts γ)).adjugate) i k = 0 := by sorry

lemma exists_frameImage_mul_eq_add_fromRows [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (γ : S.G E) {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E} (h_skew : σᴴ = -σ)
    (h_int : IsIntMatrix (Ô E) (finAdeleMatrix σ)) :
    ∃ r ∈ S.classUnipotent₀ c, frameImage (r * γ).val.val =
      frameImage γ.val.val + fromRows (S.M • (σ * isotropicRows (S.frameProducts γ))) 0 := by sorry

lemma exists_mem_classUnipotent₀_frameImage_mul_eq [HasPrimitiveRoot5040 E] {𝔰 : Shape}
    {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} [S.IsAdmissible] {γ γ' : S.G E} (c : S.Classes)
    (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_minor : leadingMinor (S.frameProducts γ) j ≠ 0)
    (h_shared : S.sharedVectors j γ' = S.sharedVectors j γ)
    (h_rows : ∀ (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)),
      γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a))
    {X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (hX : IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) X)
    (h_diff : (frameImage γ'.val.val - frameImage γ.val.val).toRows₁ =
      S.frameModulus j (S.frameProducts γ) • X) :
    ∃ r ∈ S.classUnipotent₀ c, frameImage (r * γ).val.val = frameImage γ'.val.val := by sorry

end New.Filling

end FrameCount
