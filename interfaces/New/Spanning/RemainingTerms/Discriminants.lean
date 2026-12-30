import Lib.SiegelWeil.Mass
import New.Spanning.RemainingTerms.SiegelLemma

noncomputable section

namespace New.Filling

open NumberField Matrix Module ENNReal

section SubmoduleZeta

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

variable (R N) in

def submoduleZeta (s : ℕ) : ℝ≥0∞ :=
  ∑' M : {M : Submodule R N // M.cardQuot ≠ 0}, (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

lemma cardQuot_comap (f : N →ₗ[R] N') (M : Submodule R N') :
    (M.comap f).cardQuot = M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup := by sorry

lemma cardQuot_comap_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f)
    (M : Submodule R N') : (M.comap f).cardQuot = M.cardQuot := by sorry

lemma submoduleZeta_anti {s t : ℕ} (hst : s ≤ t) : submoduleZeta R N t ≤ submoduleZeta R N s := by sorry

lemma tsum_relIndex_range_le_submoduleZeta (f : N →ₗ[R] N') (s : ℕ) :
    ∑' M : {M : Submodule R N' // M ≤ LinearMap.range f ∧
        M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup ≠ 0},
      (M.1.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup : ℝ≥0∞)⁻¹ ^ s ≤
      submoduleZeta R N s := by sorry

lemma submoduleZeta_le_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f) (s : ℕ) :
    submoduleZeta R N' s ≤ submoduleZeta R N s := by sorry

lemma cardQuot_eq_cardQuot_map_fst_mul_comap_inr (M : Submodule R (N × N')) :
    M.cardQuot = (M.map (.fst R N N')).cardQuot * (M.comap (.inr R N N')).cardQuot := by sorry

lemma eq_span_sup_of_map_fst_eq_span {M : Submodule R (R × N)} {g : R} {n : N} (hn : (g, n) ∈ M)
    (hg : M.map (.fst R R N) = R ∙ g) :
    M = R ∙ (g, n) ⊔ (M.comap (.inr R R N)).map (.inr R R N) := by sorry

lemma tsum_quotient_cardQuot_inv_pow {M : Submodule R N} (hM : M.cardQuot ≠ 0) (s : ℕ) :
    ∑' _ : N ⧸ M, (M.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) = (M.cardQuot : ℝ≥0∞)⁻¹ ^ s := by sorry

lemma submoduleZeta_prod_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal) (s : ℕ) :
    submoduleZeta R (R × N) (s + 1) ≤ submoduleZeta R R (s + 1) * submoduleZeta R N s := by sorry

lemma submoduleZeta_pi_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal)
    (r μ : ℕ) : submoduleZeta R (Fin r → R) (r + μ) ≤ submoduleZeta R R μ ^ r := by sorry

end SubmoduleZeta

section Columns

variable {A l m n : Type} [CommRing A] {R : Subring A} [Fintype m] [Fintype n]

lemma colLattice_mul (B : Matrix l m A) (C : Matrix m n A) :
    colLattice R (B * C) = (colLattice R C).map (B.mulVecLin.restrictScalars R) := by sorry

lemma exists_isIntMatrix_mul_eq {B : Matrix l m A} {C : Matrix l n A}
    (h_le : colLattice R C ≤ colLattice R B) :
    ∃ U : Matrix m n A, IsIntMatrix R U ∧ B * U = C := by sorry

lemma colLattice_mul_le (B : Matrix l m A) {U : Matrix m n A} (hU : IsIntMatrix R U) :
    colLattice R (B * U) ≤ colLattice R B := by sorry

omit [Fintype m] in

lemma exists_range_eq_colLattice (B : Matrix m n A) :
    ∃ f : (n → R) →ₗ[R] (m → A), LinearMap.range f = colLattice R B := by sorry

lemma _root_.New.IsValuationPair.exists_square_colLattice_eq (hR : IsValuationPair R)
    (Y : Matrix m n A) : ∃ D : Matrix m m A, colLattice R D = colLattice R Y := by sorry

lemma _root_.New.IsValuationPair.isBezout (hR : IsValuationPair R) : IsBezout R := by sorry

end Columns

variable {E κ P : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] [Fintype κ]
  [Fintype P] {r : ℕ}

def IsLatticeOfRank (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : Prop :=
  ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
    HasLeftInv x ∧ colLattice (Ô E) (finAdeleMatrix x * a.1) = L

open scoped Classical in

def discriminant (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : ℝ :=
  if h : IsLatticeOfRank r L then
    √(genIndex ((finAdeleMatrix h.choose * h.choose_spec.choose.1)ᴴ *
      (finAdeleMatrix h.choose * h.choose_spec.choose.1)).det)
  else 0

omit [IsCMField E] [HasPrimitiveRoot5040 E] in

lemma hasLeftInv_finAdeleMatrix_mul {x : Matrix κ (Fin r) E} (hx : HasLeftInv x)
    (a : GL (Fin r) (𝔸f E)) : HasLeftInv (finAdeleMatrix x * a.1) := by sorry

lemma genIndex_det_gram_eq_of_colLattice_eq {B C : Matrix κ (Fin r) (𝔸f E)} (hB : HasLeftInv B)
    (h_eq : colLattice (Ô E) B = colLattice (Ô E) C) :
    genIndex (Bᴴ * B).det = genIndex (Cᴴ * C).det := by sorry

lemma discriminant_colLattice {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) (a : GL (Fin r) (𝔸f E)) :
    discriminant r (colLattice (Ô E) (finAdeleMatrix x * a.1)) =
      √(genIndex ((finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1)).det) := by sorry

open ComplexOrder in
omit [HasPrimitiveRoot5040 E] in

lemma det_gram_ne_zero {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) : (xᴴ * x).det ≠ 0 := by sorry

lemma IsLatticeOfRank.discriminant_pos {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) : 0 < discriminant r L := by sorry

omit [IsCMField E] [HasPrimitiveRoot5040 E] in

lemma exists_colLattice_fromCols_eq {n : Type} [Fintype n] {M : Submodule (Ô E) (n → 𝔸f E)}
    (C : Matrix n n (𝔸f E)) (h_le : colLattice (Ô E) C ≤ M)
    (h_index : submoduleIndex (colLattice (Ô E) C) M ≠ 0) :
    ∃ (Q : Type) (_ : Fintype Q) (reps : Matrix n Q (𝔸f E)),
      colLattice (Ô E) (fromCols C reps) = M := by sorry

lemma exists_colLattice_eq_of_submoduleIndex_ne_zero {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    ∃ A : GL n (𝔸f E), colLattice (Ô E) A.val = M := by sorry

lemma sqrt_genIndex_det_gram_mul (B : Matrix κ (Fin r) (𝔸f E)) (A : GL (Fin r) (𝔸f E)) :
    √(genIndex ((B * A.val)ᴴ * (B * A.val)).det) =
      √(genIndex (Bᴴ * B).det) * genIndex A.val.det := by sorry

lemma exists_colLattice_mul_eq_of_le {B : Matrix κ (Fin r) (𝔸f E)} (hB : HasLeftInv B)
    {M : Submodule (Ô E) (κ → 𝔸f E)} (h_le : M ≤ colLattice (Ô E) B)
    (h_index : submoduleIndex M (colLattice (Ô E) B) ≠ 0) :
    ∃ A : GL (Fin r) (𝔸f E), colLattice (Ô E) (B * A.val) = M ∧
      (submoduleIndex M (colLattice (Ô E) B) : ℝ) = genIndex A.val.det := by sorry

lemma IsLatticeOfRank.of_submoduleIndex_ne_zero {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    IsLatticeOfRank r M := by sorry

lemma IsLatticeOfRank.discriminant_eq_mul_submoduleIndex {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    discriminant r M = discriminant r L * submoduleIndex M L := by sorry

lemma IsLatticeOfRank.of_le_and_discriminant_eq_mul_index {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    IsLatticeOfRank r M ∧ discriminant r M = discriminant r L * submoduleIndex M L := by sorry

omit [IsCMField E] [HasPrimitiveRoot5040 E] in

lemma colLattice_le_preimageLattice_iff {σ τ : Type} [Fintype τ] {H : Matrix σ κ (𝔸f E)}
    {B : Matrix κ τ (𝔸f E)} :
    colLattice (Ô E) B ≤ preimageLattice (Ô E) H ↔ IsIntMatrix (Ô E) (H * B) := by sorry

variable [DecidableEq κ]

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in

lemma map_colLattice_finAdeleMatrix_mul (η : Matrix κ κ E) (x : Matrix κ (Fin r) E)
    (a : Matrix (Fin r) (Fin r) (𝔸f E)) :
    (colLattice (Ô E) (finAdeleMatrix x * a)).map
        ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E)) =
      colLattice (Ô E) (finAdeleMatrix (η * x) * a) := by sorry

omit [IsCMField E] [HasPrimitiveRoot5040 E] in

lemma IsLatticeOfRank.map_of_hasLeftInv {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : HasLeftInv η) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) := by sorry

lemma IsLatticeOfRank.discriminant_map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L := by sorry

lemma IsLatticeOfRank.map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) ∧
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L := by sorry

section Saturated

variable {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)}

def saturatedLattice (u : H' * H = 1) (V : Submodule E (κ → E)) : Submodule (Ô E) (κ → 𝔸f E) :=
  colLattice (Ô E) (sublatticeBasis u V).val

lemma saturatedLattice_le (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    saturatedLattice h_left_inv V ≤ preimageLattice (Ô E) H := by sorry

lemma isLatticeOfRank_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    IsLatticeOfRank (finrank E V) (saturatedLattice h_left_inv V) := by sorry

lemma discriminant_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    discriminant (finrank E V) (saturatedLattice h_left_inv V) =
      sublatticeDiscriminant h_left_inv V := by sorry

lemma one_le_sublatticeDiscriminant (h_left_inv : H' * H = 1) (V : Submodule E (κ → E))
    (h_int : ∀ m : Matrix κ (Fin (finrank E V)) (𝔸f E),
      IsIntMatrix (Ô E) (H * m) → IsIntMatrix (Ô E) (mᴴ * m)) :
    1 ≤ sublatticeDiscriminant h_left_inv V := by sorry

lemma IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul {L : Submodule (Ô E) (κ → 𝔸f E)}
    {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)} (h_left_inv : H' * H = 1)
    (hL : IsLatticeOfRank r L) (h_le : L ≤ preimageLattice (Ô E) H) :
    ∃ (W : Submodule E (κ → E)) (A : GL (Fin (finrank E W)) (𝔸f E)),
      finrank E W = r ∧
      IsIntMatrix (Ô E) A.val ∧
      colLattice (Ô E) ((sublatticeBasis h_left_inv W).val * A.val) = L ∧
      discriminant r L = sublatticeDiscriminant h_left_inv W * genIndex A.val.det := by sorry

end Saturated

lemma isPrincipal_of_cardQuot_ne_zero (I : Ideal (Ô E)) (hI : I.cardQuot ≠ 0) : I.IsPrincipal := by sorry

omit [Fintype κ] [DecidableEq κ] in

lemma tsum_submoduleIndex_colLattice_inv_pow_le (B : Matrix κ (Fin r) (𝔸f E)) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ colLattice (Ô E) B ∧
        submoduleIndex M (colLattice (Ô E) B) ≠ 0},
      (submoduleIndex M.1 (colLattice (Ô E) B) : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by sorry

omit [DecidableEq κ] in

theorem IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
      (submoduleIndex M.1 L : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by sorry

end New.Filling

end
