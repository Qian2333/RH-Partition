import Lib.GLn.SchurModule.GramMatrix

noncomputable section

open MvPolynomial Matrix New «GL»

namespace New

lemma strictMono_append_natAdd {p M k : ℕ} (f : IncreasingMap M k) :
    StrictMono (Fin.append (Fin.castAdd M) (Fin.natAdd p ∘ f.1)) := by sorry

lemma le_val_of_increasingMap {N h : ℕ} (f : IncreasingMap N h) (a : ℕ) (ha : a < h) :
    a ≤ (f.1 ⟨a, ha⟩ : ℕ) := by sorry

lemma val_eq_of_forall_exists_val_eq {N h p : ℕ} (f : IncreasingMap N h)
    (h_onto : ∀ s : Fin h, (s : ℕ) < p → ∃ t : Fin h, (f.1 t : ℕ) = s)
    (a : ℕ) (ha : a < h) (hap : a < p) : (f.1 ⟨a, ha⟩ : ℕ) = a := by sorry

section LeadingRows

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ}

abbrev flatColumns (q : Φ → ℕ) (κ : Φ → ℕ → ℕ) : Φ → ℕ → ℕ :=
  fun (τ : Φ) (h : ℕ) ↦ κ τ (q τ + h)

def leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) : ColumnFilling n κ :=
  fun (τ : Φ) (h : Fin (rankAt n τ)) ↦
    Fin.addCases (motive := fun h : Fin (q τ + rankAt m τ) ↦
        Fin (κ τ h) → IncreasingMap (rankAt n τ) h)
      (fun (h : Fin (q τ)) (_ : Fin (κ τ h)) ↦
        ⟨Fin.castLE ((Fin.castAdd (rankAt m τ) h).cast (h_rank τ)).isLt.le,
          Fin.strictMono_castLE _⟩)
      (fun (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) ↦
        ⟨Fin.cast (h_rank τ) ∘
            Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1),
          (Fin.cast_strictMono (h_rank τ)).comp (strictMono_append_natAdd (T τ k j))⟩)
      (Fin.cast (h_rank τ).symm h)

lemma leadingWedge_castAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (h : Fin (q τ)) (j : Fin (κ τ h)) (s : Fin h) :
    ((leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j).1 s : ℕ) =
      s := by sorry

lemma leadingWedge_natAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (k : Fin (rankAt m τ))
    (j : Fin (κ τ (q τ + k))) :
    (leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j).1 =
      Fin.cast (h_rank τ) ∘
        Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1) := by sorry

lemma leadingWedge_injective (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Function.Injective (leadingWedge (κ := κ) h_rank) := by sorry

lemma mem_range_leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {U : ColumnFilling n κ}
    (h_fixed : ∀ (τ : Φ) (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (a : ℕ) (ha : a < h),
      a < q τ → ((U τ h j).1 ⟨a, ha⟩ : ℕ) = a) :
    U ∈ Set.range (leadingWedge h_rank) := by sorry

variable {S : Type} [CommRing S]

abbrev positionEntry (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (τ : Φ) (p : Fin (q τ + rankAt m τ)) (t : ℕ) : S :=
  y (⟨τ, (rowEquivFin n τ).symm (Fin.cast (h_rank τ) p)⟩, t)

def topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, n τ) × ℕ → S)
    (τ : Φ) : Matrix (Fin (q τ)) (Fin (q τ)) S :=
  of fun a b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) a) b

lemma eq_of_aeval_eq_of_isUnit_topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {P P' : MatrixPoly (Σ τ : Φ, n τ) ℤ}
    (h_agree : ∀ (S : Type) [CommRing S] (y : (Σ τ : Φ, n τ) × ℕ → S),
      (∀ τ : Φ, IsUnit (topBlock h_rank y τ).det) → aeval y P = aeval y P') : P = P' := by sorry

def schurComplementArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) : (Σ τ : Φ, m τ) × ℕ → S :=
  fun (⟨τ, i⟩, t) ↦
    let row : Fin (q τ + rankAt m τ) := Fin.natAdd (q τ) (rowEquivFin m τ i)
    positionEntry h_rank y τ row (q τ + t) -
      (fun a : Fin (q τ) ↦ positionEntry h_rank y τ row a) ⬝ᵥ (topBlock h_rank y τ)⁻¹ *ᵥ
        fun b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) b) (q τ + t)

lemma det_positionEntry_append (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) {τ : Φ} (hy : IsUnit (topBlock h_rank y τ).det) {k : ℕ}
    (I : Fin k → Fin (rankAt m τ)) :
    (of fun s t : Fin (q τ + k) ↦ positionEntry h_rank y τ
        (Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ I) s) t).det =
      (topBlock h_rank y τ).det * (of fun s t : Fin k ↦
        schurComplementArray h_rank y (⟨τ, (rowEquivFin m τ).symm (I s)⟩, t)).det := by sorry

def blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, m τ) × ℕ → S) :
    (Σ τ : Φ, n τ) × ℕ → S :=
  fun (⟨τ, x⟩, t) ↦
    Fin.addCases (fun a : Fin (q τ) ↦ if t = a then 1 else 0)
      (fun i : Fin (rankAt m τ) ↦
        if q τ ≤ t then y (⟨τ, (rowEquivFin m τ).symm i⟩, t - q τ) else 0)
      (Fin.cast (h_rank τ).symm (rowEquivFin n τ x))

def leadingFactor [Fintype Φ] (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (κ : Φ → ℕ → ℕ) : S :=
  ∏ τ : Φ, (∏ h : Fin (q τ), (of fun s t : Fin h ↦ positionEntry h_rank y τ
      (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t).det ^ κ τ h) *
    ∏ k : Fin (rankAt m τ), (topBlock h_rank y τ).det ^ κ τ (q τ + k)

lemma aeval_fillingPoly_leadingWedge [Fintype Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (hy : ∀ τ : Φ, IsUnit (topBlock h_rank y τ).det)
    (T : ColumnFilling m (flatColumns q κ)) :
    aeval y (fillingPoly ℤ (leadingWedge h_rank T)) =
      leadingFactor h_rank y κ * aeval (schurComplementArray h_rank y) (fillingPoly ℤ T) := by sorry

end LeadingRows

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ} [Fintype Φ]

lemma aeval_fillingPoly_blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) (T : ColumnFilling m (flatColumns q κ)) :
    aeval (blockArray h_rank y) (fillingPoly ℤ (leadingWedge h_rank T)) =
      aeval y (fillingPoly ℤ T) := by sorry

lemma exists_row_eq_of_aeval_blockArray_ne_zero (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {y : (Σ τ : Φ, m τ) × ℕ → ℤ} {U : ColumnFilling n κ}
    (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) (hs : (s : ℕ) < q τ) :
    ∃ t : Fin h, ((U τ h j).1 t : ℕ) = s := by sorry

lemma mem_range_leadingWedge_of_aeval_blockArray_ne_zero
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) {y : (Σ τ : Φ, m τ) × ℕ → ℤ}
    {U : ColumnFilling n κ} (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) :
    U ∈ Set.range (leadingWedge h_rank) := by sorry

variable (κ) in

def leadingWedgeMatrix (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Matrix (ColumnFilling n κ) (ColumnFilling m (flatColumns q κ)) ℤ :=
  of fun (U : ColumnFilling n κ) (T : ColumnFilling m (flatColumns q κ)) ↦
    if leadingWedge h_rank T = U then 1 else 0

lemma sum_leadingWedgeMatrix_mulVec_smul [DecidableEq Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (x : ColumnFilling m (flatColumns q κ) → ℤ) :
    ∑ U : ColumnFilling n κ, (leadingWedgeMatrix κ h_rank *ᵥ x) U • fillingPoly ℤ U =
      ∑ T : ColumnFilling m (flatColumns q κ), x T • fillingPoly ℤ (leadingWedge h_rank T) := by sorry

variable [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (m τ)]

lemma fillingMatrix_mulVec_weylEval_int (y : (Σ τ : Φ, n τ) × ℕ → ℤ) :
    fillingMatrix n κ *ᵥ weylEval n κ y =
      fun T : ColumnFilling n κ ↦ aeval y (fillingPoly ℤ T) := by sorry

lemma leadingWedgeMatrix_mulVec_weylEval (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) :
    leadingWedgeMatrix κ h_rank *ᵥ
        fillingMatrix m (flatColumns q κ) *ᵥ weylEval m (flatColumns q κ) y =
      fillingMatrix n κ *ᵥ weylEval n κ (blockArray h_rank y) := by sorry

lemma exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
      (ζ : WeylIndexFamily m (flatColumns q κ) → ℤ) :
    ∃ η : WeylIndexFamily n κ → ℤ, fillingMatrix n κ *ᵥ η =
      leadingWedgeMatrix κ h_rank *ᵥ fillingMatrix m (flatColumns q κ) *ᵥ ζ := by sorry

theorem exists_toPoly_eq_hookNumber_smul_leadingWedge
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (T₀ : ColumnFilling m (flatColumns q κ)) :
    ∃ η : WeylIndexFamily n κ → ℤ, toPoly n κ η =
      hookNumber (flatColumns q κ) (rankAt m) • fillingPoly ℤ (leadingWedge h_rank T₀) := by sorry

end New

end
