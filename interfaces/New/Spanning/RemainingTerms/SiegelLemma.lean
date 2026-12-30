import Lib.Adelic.Adeles.LocalFactors
import Lib.General.NumberTheory.LatticeCovolumes
import New.Spanning.Unfolding.Setup

noncomputable section

namespace New.Filling

section GramLiouville

open NumberField Matrix Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

abbrev finAdeleMatrix (M : Matrix m n E) : Matrix m n (𝔸f E) := M.map ((↑) : E → 𝔸f E)

lemma finAdeleMatrix_conjTranspose (M : Matrix m n E) :
    finAdeleMatrix Mᴴ = (finAdeleMatrix M)ᴴ := by sorry

lemma map_conjTranspose (M : Matrix m n E) (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ := by sorry

omit [IsCMField E] in
@[simp]
lemma finAdeleMatrix_smul (M : Matrix m n E) (a : E) :
    finAdeleMatrix (a • M) = (a : 𝔸f E) • finAdeleMatrix M := by sorry

omit [Fintype σ] [DecidableEq σ] in

lemma mul_eq_zero_of_colSpan_le_ker [Fintype τ] {y : Matrix P τ k} {A : Matrix σ P k}
    (h_le : colSpan y ≤ A.mulVecLin.ker) : A * y = 0 := by sorry

structure IsKernelExtension (A : Matrix σ P k) (x : Matrix P σ k) (L : Submodule k (P → k)) {s : ℕ}
    (y : Matrix P (Fin s) k) : Prop where

  finrank_eq : finrank k ↥(L ⊓ A.mulVecLin.ker) = s

  hasLeftInv : HasLeftInv (fromCols x y)

  colSpan_fromCols : colSpan (fromCols x y) = L

  colSpan_le : colSpan y ≤ L

  mul_eq_zero : A * y = 0

  eq_zero_of_mulVec_mem : ∀ t : Fin s → k, y *ᵥ t ∈ colSpan x → t = 0

lemma exists_isKernelExtension {A : Matrix σ P k} {x : Matrix P σ k} (h_det : (A * x).det ≠ 0)
    {L : Submodule k (P → k)} (hL : colSpan x ≤ L) :
    ∃ᵉ (s : ℕ) (y : Matrix P (Fin s) k), IsKernelExtension A x L y := by sorry

variable [HasPrimitiveRoot5040 E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)}

lemma exists_isPrimitiveMatrix_mul_finAdeleMatrix (hLH : L * H = 1) (V : Submodule E (σ → E))
    {s : ℕ} (hs : finrank E V = s) :
    ∃ᵉ (y : Matrix σ (Fin s) E) (a : GL (Fin s) (𝔸f E)),
      HasLeftInv y ∧ colSpan y = V ∧ IsPrimitiveMatrix (Ô E) (H * (finAdeleMatrix y * a.val)) := by sorry

open scoped Classical in

@[irreducible]
def sublatticeBasis (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    {m : Matrix σ (Fin (finrank E V)) (𝔸f E) //
      IsPrimitiveMatrix (Ô E) (H * m) ∧
      ∃ᵉ (y : Matrix σ (Fin (finrank E V)) E) (a : GL (Fin (finrank E V)) (𝔸f E)),
        HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMatrix y * a.val} :=
  Nonempty.some <| by
    obtain ⟨y, a, hy_inv, hy_span, h_prim⟩ := exists_isPrimitiveMatrix_mul_finAdeleMatrix hLH V rfl
    exact ⟨finAdeleMatrix y * a.val, h_prim, y, a, hy_inv, hy_span, rfl⟩

lemma isPrimitiveMatrix_mul_sublatticeBasis (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    IsPrimitiveMatrix (Ô E) (H * (sublatticeBasis hLH V).val) := by sorry

lemma exists_sublatticeBasis_eq_finAdeleMatrix_mul (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    ∃ᵉ (y : Matrix σ (Fin (finrank E V)) E) (a : GL (Fin (finrank E V)) (𝔸f E)),
      HasLeftInv y ∧ colSpan y = V ∧ (sublatticeBasis hLH V).val = finAdeleMatrix y * a.val := by sorry

def sublatticeDiscriminant (hLH : L * H = 1) (V : Submodule E (σ → E)) : ℝ :=
  √(genIndex ((sublatticeBasis hLH V).valᴴ * (sublatticeBasis hLH V).val).det)

abbrev sublatticeIndex (hLH : L * H = 1) (V : Submodule E (σ → E)) (Y : Matrix τ P (𝔸f E))
    (K : Submodule (Ô E) (τ → 𝔸f E)) : ℕ :=
  submoduleIndex K (colLattice (Ô E) (Y * (H * (sublatticeBasis hLH V).val)))

lemma exists_finAdeleMatrix_mul_eq_sublatticeBasis_mul (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E} (hx : colSpan x ≤ V) (hx_det : (xᴴ * x).det ≠ 0)
    (w : GL (Fin (finrank E V)) (𝔸f E)) :
    ∃ A : GL (Fin (finrank E V)) (𝔸f E),
      finAdeleMatrix x * w.val = (sublatticeBasis hLH V).val * A.val := by sorry

lemma sublatticeDiscriminant_sq_mul_genIndex_sq (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E}
    {w A : Matrix (Fin (finrank E V)) (Fin (finrank E V)) (𝔸f E)}
    (hA : finAdeleMatrix x * w = (sublatticeBasis hLH V).val * A) :
    sublatticeDiscriminant hLH V ^ 2 * genIndex A.det ^ 2 =
      genIndex (finAdeleMatrix (xᴴ * x)).det * genIndex w.det ^ 2 := by sorry

lemma sublatticeDiscriminant_pos (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E} (hx : colSpan x ≤ V) (hx_det : (xᴴ * x).det ≠ 0) :
    0 < sublatticeDiscriminant hLH V := by sorry

lemma sublatticeDiscriminant_mul_index_sq_le (hLH : L * H = 1) (V : Submodule E (σ → E)) {s : ℕ}
    (hs : finrank E V = s) {x : Matrix σ (Fin s) E} (hx : colSpan x ≤ V)
    (hx_det : (xᴴ * x).det ≠ 0) (w : GL (Fin s) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) (H * (finAdeleMatrix x * w.val))) (Y : Matrix τ P (𝔸f E))
    {K : Submodule (Ô E) (τ → 𝔸f E)}
    (h_mem : ∀ j : Fin s, (Y * (H * (finAdeleMatrix x * w.val))).col j ∈ K) :
    (sublatticeDiscriminant hLH V * sublatticeIndex hLH V Y K) ^ 2 ≤
        genIndex (finAdeleMatrix (xᴴ * x)).det * genIndex w.val.det ^ 2 ∧
      0 < sublatticeDiscriminant hLH V ∧
      1 ≤ sublatticeIndex hLH V Y K := by sorry

end GramLiouville

section SiegelLemma

open NumberField Matrix Module Finset Fintype ENNReal Space AddSubgroup RingHom New.Core
  Prod

section Steps

variable {E κ : Type} [Field E] [CMType E] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in

lemma finrank_ker_conjTranspose {t s : ℕ} (hts : t + s = Fintype.card κ) {x : Matrix κ (Fin t) E}
    (hx : HasLeftInv x) : Module.finrank E xᴴ.mulVecLin.ker = s := by sorry

lemma ker_conjTranspose_mul_transpose {t s : ℕ} {x : Matrix κ (Fin t) E} {y : Matrix κ (Fin s) E}
    (hy : colSpan y = xᴴ.mulVecLin.ker) {B : Matrix (Fin s) (Fin s) E} (hB : B.det ≠ 0) :
    (y * Bᵀ)ᴴ.mulVecLin.ker = colSpan x := by sorry

lemma genIndex_sq_mul_abs_norm_eq [HasPrimitiveRoot5040 E] (u : Gf E κ) {t s : ℕ}
    (hts : t + s = Fintype.card κ)
    {x : Matrix κ (Fin t) E} {y : Matrix κ (Fin s) E} (hxy : xᴴ * y = 0)
    {b : GL (Fin t) (𝔸f E)} {a : GL (Fin s) (𝔸f E)}
    (hx_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * (finAdeleMatrix x * b.val)))
    (hy_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * a.val))) :
    genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| =
      genIndex ((finAdeleMatrix x * b.val)ᴴ * (finAdeleMatrix x * b.val)).det := by sorry

omit [DecidableEq κ] in

lemma one_le_ideleAbs_det_mul_sqrt {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (a : GL (Fin s) (𝔸f E)) :
    1 ≤ ideleAbs (mkAdelicGL (r, a)).det *
      √(genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)|) := by sorry

lemma norm_archCoords_mulVec (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (c : Fin s → E) :
    ‖((stdSpace E κ).move (1, u)).archCoords (y *ᵥ c)‖ =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by sorry

lemma frameLength_mkAdelicGL {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ) (a : GL (Fin s) (𝔸f E))
    (c : Fin s → E) :
    frameLength (mkAdelicGL (r, a)) c =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by sorry

lemma mulVec_mem_baseLattice (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {B : Matrix (Fin s) (Fin s) E}
    (h_int : IsIntMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * finAdeleMatrix Bᵀ))) (i : Fin s) :
    y *ᵥ B i ∈ ((stdSpace E κ).move (1, u)).baseLattice := by sorry

lemma one_le_norm_archCoords (u : Gf E κ) {x : κ → E}
    (hx_mem : x ∈ ((stdSpace E κ).move (1, u)).baseLattice) (hx_ne : x ≠ 0) :
    1 ≤ ‖((stdSpace E κ).move (1, u)).archCoords x‖ := by sorry

lemma exists_det_ne_zero_prod_frameLength_le {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ)
    (a : GL (Fin s) (𝔸f E)) :
    ∃ B : Matrix (Fin s) (Fin s) E, B.det ≠ 0 ∧
      IsIntMatrix (Ô E) (a.inv * finAdeleMatrix Bᵀ) ∧
      ideleAbs (mkAdelicGL (r, a)).det *
          ∏ i : Fin s, frameLength (mkAdelicGL (r, a)) (B i) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) := by sorry

end Steps

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {κ : Type} [Fintype κ]
  [DecidableEq κ]

lemma siegel_lemma (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,

      Xᵀᴴ.mulVecLin.ker = T ∧

      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧

      (∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
        (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
          sublatticeDiscriminant u.val.val_inv T := by sorry

seal Finset.univ in

lemma exists_inv_sublatticeDiscriminant_pow_le_prod (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,
      Xᵀᴴ.mulVecLin.ker = T ∧
      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
      (sublatticeDiscriminant u.val.val_inv T ^ (Fintype.card κ + 1))⁻¹ ≤
        ∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖⁻¹ ^
            (2 * (numInfPlaces E * (Fintype.card κ + 1))) *
          (8 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
            (numInfPlaces E * (Fintype.card κ + 1)) := by sorry

lemma tsum_sublatticeDiscriminant_inv_le (u : Gf E κ) (s : ℕ) :
    ∑' T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ},
        ENNReal.ofReal (sublatticeDiscriminant u.val.val_inv T.val ^ (Fintype.card κ + 1))⁻¹ ≤
      ENNReal.ofReal
        ((200 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
          (numInfPlaces E * (Fintype.card κ + 1) * s)) := by sorry

end SiegelLemma

end New.Filling

end
