import Lib.GLn.SchurModule.LeadingRows

noncomputable section

section BranchingVector

open Finset Matrix

namespace New.GL

variable {Φ : Type} (R : Type) [CommRing R] [Fintype Φ] {n N : Φ → Type}
  [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ}

open scoped Classical in

def newRowOrder (i : ∀ τ : Φ, Fin (rankAt n τ + 1)) (τ : Φ) : N τ ≃ Fin (rankAt N τ) :=

  finCongr (rankAt_eq_succ ι τ)
    |>.trans (finSuccEquiv' (i τ))
    |>.trans (rowEquivFin n τ).symm.optionCongr
    |>.trans (Equiv.optionEquivSumPUnit (n τ))
    |>.trans (ι τ)
    |>.symm

def branchVector (γ κ : Φ → ℕ → ℕ) : MatrixPoly ((τ : Φ) × N τ) R :=
  weylKernel N γ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι 0 τ i : ℕ)) *
    weylKernel (R := R) N κ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι ⊤ τ i : ℕ))

lemma rowSubst_branchVector (s : Φ → R) :
    rowSubst (blockScalar ι 1 s) (branchVector R ι γ κ') =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) • branchVector R ι γ κ' := by sorry

variable {R} {κ : Φ → ℕ → ℕ}

lemma weylKernel_permArray_eq_prod_minor (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ),
        minor R (Sigma.mk τ ∘ (e τ).symm ∘ Fin.castLE h.is_le') ^ κ τ h := by sorry

omit [Fintype Φ] in

lemma rowSubst_permMatrix_minor (σ : ∀ τ : Φ, Equiv.Perm (n τ)) {τ : Φ} {h : ℕ}
    (rows : Fin h → n τ) :
    rowSubst (fun τ : Φ ↦ (σ τ).permMatrix R) (minor R (Sigma.mk τ ∘ rows)) =
      minor R (Sigma.mk τ ∘ σ τ ∘ rows) := by sorry

def frontPermutation (N p : ℕ) : Equiv.Perm (Fin N) :=
  if hp : p < N then Fin.cycleRange ⟨p, hp⟩ else 1

lemma frontPermutation_val {N p : ℕ} (hp : p < N) (i : Fin N) :
    (frontPermutation N p i : ℕ) =
      if (i : ℕ) < p then (i : ℕ) + 1 else if (i : ℕ) = p then 0 else (i : ℕ) := by sorry

lemma finRotate_val {N : ℕ} (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    (finRotate N i : ℕ) = i + 1 := by sorry

variable (n) in

def frontRenaming (p : Φ → ℕ) (τ : Φ) : Equiv.Perm (n τ) :=
  (rowEquivFin n τ).symm.permCongr (frontPermutation (rankAt n τ) (p τ))

def extremalRows {τ : Φ} (k : ℕ) (h : Fin (rankAt n τ)) (j : ℕ) : Fin h → n τ :=
  if j < k then (rowEquivFin n τ).symm ∘ Fin.castLE h.is_le'
  else (rowEquivFin n τ).symm ∘ finRotate (rankAt n τ) ∘ Fin.castLE h.is_le'

lemma weylKernel_mul_weylKernel_eq_prod_minor
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h),
        minor R (Sigma.mk τ ∘ extremalRows (κ' τ h) h j) := by sorry

def extremalFilling (p : Φ → ℕ) (κ₀ κ' : Φ → ℕ → ℕ) :
    ColumnFilling (fun τ : Φ ↦ Fin (rankAt n τ - p τ)) (flatColumns p κ₀) :=
  fun (τ : Φ) (k : Fin (rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ)) (j : Fin (κ₀ τ (p τ + k))) ↦
    if (j : ℕ) < κ' τ (p τ + k) then ⟨Fin.castLE k.is_le', Fin.strictMono_castLE _⟩
    else ⟨fun s : Fin k ↦ ⟨s + 1, by omega⟩, fun _ _ hst ↦ Nat.add_lt_add_right hst 1⟩

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in

lemma leadingWedge_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ₀ τ h)) (s : Fin h) :
    ((leadingWedge h_rank (extremalFilling p κ₀ κ') τ h j).val s : ℕ) =
      if (s : ℕ) < p τ ∨ (j : ℕ) < κ' τ h then (s : ℕ) else (s : ℕ) + 1 := by sorry

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in

lemma exists_minor_extremalRows_eq_smul {τ : Φ} {p : Φ → ℕ} {h : Fin (rankAt n τ)}
    (hp : p τ < rankAt n τ) {j k : ℕ} {f : Fin h → Fin (rankAt n τ)}
    (hf : ∀ s : Fin h, (f s : ℕ) = if (s : ℕ) < p τ ∨ j < k then (s : ℕ) else (s : ℕ) + 1)
    (h_low : 0 < (h : ℕ) → (h : ℕ) ≤ p τ → k ≤ j) :
    ∃ ε : ℤˣ, minor ℤ (Sigma.mk τ ∘ extremalRows k h j) =
      (ε : ℤ) • minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f) := by sorry

lemma exists_smul_rowSubst_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ)
    (hp : ∀ τ : Φ, 0 < rankAt n τ → p τ < rankAt n τ)
    (h_low : ∀ (τ : Φ) (h : ℕ), 0 < h → h ≤ p τ → κ' τ h = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ ε : ℤˣ, (ε : ℤ) • rowSubst (fun τ : Φ ↦ (frontRenaming n p τ).permMatrix ℤ)
        (fillingPoly ℤ (leadingWedge h_rank (extremalFilling p κ₀ κ'))) =
      weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) := by sorry

lemma exists_smul_weylKernel_mul_eq_toPoly [DecidableEq Φ] {q : ℕ}
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ c : ℤ, 0 < c ∧
      (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → c ≤ (L ^ L) ^ 3) ∧
      ∃ η : WeylIndexFamily n κ₀ → ℤ,
        c • (weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
              ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
            weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) :
              MatrixPoly (Σ τ : Φ, n τ) ℤ) =
          toPoly n κ₀ η := by sorry

end New.GL

end BranchingVector

section Contraction

open MvPolynomial Finset Matrix ComplexOrder

namespace New.GL

variable {Φ : Type} [Fintype Φ] {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)] [∀ τ : Φ, DecidableEq (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ} {R : Type} [CommRing R]

def leadingMinorAlong {m : Type} {k : ℕ} (e : m ≃ Fin k) (z : Matrix m m R) {h : ℕ}
    (h_le : h ≤ k) : R :=
  (z.submatrix (e.symm ∘ Fin.castLE h_le) (e.symm ∘ Fin.castLE h_le)).det

def branchRows (γ κ' : Φ → ℕ → ℕ) (τ : Φ) : Tableau (N τ) (rankAt N τ) ((γ + κ') τ) :=
  fun h : Fin (rankAt N τ) ↦ Fin.addCases
    (fun _ : Fin (γ τ h) ↦ (newRowOrder ι 0 τ).symm ∘ Fin.castLE h.is_le')
    (fun _ : Fin (κ' τ h) ↦ (newRowOrder ι ⊤ τ).symm ∘ Fin.castLE h.is_le')

omit [∀ τ : Φ, DecidableEq (n τ)] in

lemma branchVector_eq_prod_tableauPoly :
    branchVector R ι γ κ' = ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (branchRows ι γ κ' τ) := by sorry

def extendedTensor (γ κ' : Φ → ℕ → ℕ) (a : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (T : ColumnFilling N (γ + κ')) : R :=
  ∏ τ : Φ, ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
    ((blockScalar ι a 1 τ).submatrix (branchRows ι γ κ' τ h j) (fillingRows T τ h j)).det

section

omit [Fintype Φ]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in

lemma newRowOrder_symm_of_val_eq_succAbove {i : ∀ τ : Φ, Fin (rankAt n τ + 1)} {τ : Φ}
    (s : Fin (rankAt n τ)) {t : Fin (rankAt N τ)} (h_val : (t : ℕ) = (i τ).succAbove s) :
    (newRowOrder ι i τ).symm t = ι τ (.inl ((rowEquivFin n τ).symm s)) := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in

lemma leadingMinorAlong_newRowOrder_zero (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h + 1 ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι 0 τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in

lemma leadingMinorAlong_newRowOrder_top (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι ⊤ τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by sorry

omit [∀ τ : Φ, DecidableEq (N τ)] in

lemma prod_det_blockScalar_branchRows
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
        ((blockScalar ι p 1 τ).submatrix (branchRows ι γ κ' τ h j) (branchRows ι γ κ' τ h j)).det =
      (p τ).det ^ κ' τ (rankAt n τ) *
        ∏ h : Fin (rankAt n τ), leadingMinorAlong (rowEquivFin n τ) (p τ) h.is_le' ^ κ₀ τ h := by sorry

end

variable [DecidableEq Φ]

omit [∀ τ : Φ, DecidableEq (N τ)] in

lemma extendedTensor_dotProduct
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (a b : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    extendedTensor ι γ κ' a ⬝ᵥ extendedTensor ι γ κ' b =
      ∏ τ : Φ, (a τ * (b τ)ᵀ).det ^ κ' τ (rankAt n τ) * ∏ h : Fin (rankAt n τ),
        leadingMinorAlong (rowEquivFin n τ) (a τ * (b τ)ᵀ) h.is_le' ^ κ₀ τ h := by sorry

lemma weylEval_dotProduct_weylGram_mulVec_weylEval (y z : (Σ τ : Φ, n τ) × ℕ → R) :
    weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ weylEval n κ₀ z =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), leadingMinorAlong (rowEquivFin n τ)
        ((squarePart (rowEquivFin n) y τ)ᵀ * squarePart (rowEquivFin n) z τ) h.is_le' ^ κ₀ τ h := by sorry

lemma det_mul_dotProduct_mulVec_eq_extendedTensor {c : ℤ}
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)))
    (ξ : WeylIndexFamily N (γ + κ') → ℂ) (y : (Σ τ : Φ, n τ) × ℕ → ℂ) :
    (∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ κ' τ (rankAt n τ)) *
        (weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) =
      c * (extendedTensor ι γ κ' (fun τ : Φ ↦ (squarePart (rowEquivFin n) y τ)ᵀ) ⬝ᵥ
        fillingMatrixOver ℂ N (γ + κ') *ᵥ ξ) := by sorry

lemma span_weylEval_eq_top (d : Φ → ℕ) :
    Submodule.span ℂ (Set.range fun y : {y : (Σ τ : Φ, n τ) × ℕ → ℂ //
      ∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ d τ ≠ 0} ↦ weylEval n κ₀ y.val) = ⊤ := by sorry

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in

lemma star_extendedTensor (a : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
    star (extendedTensor ι γ κ' a) =
      extendedTensor ι γ κ' fun τ : Φ ↦ (a τ).map (starRingEnd ℂ) := by sorry

lemma re_dotProduct_mulVec_le_of_forall_dotProduct_eq {I J Y : Type} [Fintype I] [Fintype J]
    {G : Matrix I I ℂ} {v : Y → I → ℂ} {m : Y → J → ℂ} {η : I → ℂ} {u : J → ℂ}
    (h_isometry : ∀ y z : Y, star (v y) ⬝ᵥ G *ᵥ v z = star (m y) ⬝ᵥ m z)
    (h_span : η ∈ Submodule.span ℂ (Set.range v))
    (h_pairing : ∀ y : Y, star (v y) ⬝ᵥ G *ᵥ η = star (m y) ⬝ᵥ u) :
    (star η ⬝ᵥ G *ᵥ η).re ≤ (star u ⬝ᵥ u).re := by sorry

lemma weylNormSq_mulVec_le_of_equivariant {c : ℤ}
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)))
    (ξ : WeylIndexFamily N (γ + κ') → ℂ) :
    weylNormSq (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ (c : ℝ) ^ 2 * weylNormSq ξ := by sorry

end New.GL

end Contraction

end
