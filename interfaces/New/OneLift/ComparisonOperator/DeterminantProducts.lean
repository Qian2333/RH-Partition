import New.OneLift.ComparisonOperator.ExchangeData

noncomputable section

section StackedDeterminants

open Matrix MvPolynomial Finset Fintype

variable {Φ a L N : Type} [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N] [Fintype L]
  [DecidableEq L]

lemma New.exists_det_fromCols_eq_mul_det (e : L ≃ a ⊕ N) (Z : Matrix L N ℂ) :
    ∃ (Y : Matrix a L ℂ) (γ : ℂ), ∀ X : Matrix L a ℂ,
      ((fromCols X Z).submatrix id e).det = γ * (Y * X)ᵀ.det := by sorry

namespace New.Rows

abbrev twoSidedSubst (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) :
    MvPolynomial (Φ × N × L) ℂ →ₐ[ℂ] MvPolynomial (Φ × N × L) ℂ :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × L) ↦
    ∑ i : N, ∑ j : L, (c τ i a * g τ b j) • X (R := ℂ) (τ, i, j)

def inFirstCols {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ →ₐ[ℂ]
      MatrixPoly ((_ : Φ) × N) (MvPolynomial (Φ × N × L) ℂ) :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × (Fin p ⊕ L)) ↦
    Sum.elim (fun i : Fin p ↦ X ⟨⟨τ, a⟩, i.val⟩) (fun l : L ↦ C (X (τ, a, l))) b

def stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
    (M : (τ : Φ) → ι τ → Matrix a L ℂ) : MvPolynomial (Φ × N × L) ℂ :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDet τ (M τ k) e

lemma twoSidedSubst_stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type}
    [∀ τ : Φ, Fintype (ι τ)] (M : (τ : Φ) → ι τ → Matrix a L ℂ) (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) :
    twoSidedSubst c g (stackedDetProd e fun (τ : Φ) (k : ι τ) ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by sorry

def firstColsCoord {p : ℕ} [Fintype Φ] (κ : Φ → ℕ → ℕ) (F : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ)
    (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) : MvPolynomial (Φ × N × L) ℂ :=
  (hookNumber κ (rankAt fun _ : Φ ↦ N) : ℂ)⁻¹ •
    fockPairing (MvPolynomial (Φ × N × L) ℂ) (inFirstCols F)
      (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l)

omit [DecidableEq L] in

lemma twoSidedSubst_firstColsCoord {p : ℕ} [Fintype Φ] (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) [DecidableEq Φ] {F F' : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ}
    {s : ℂ} (h_subst : twoSidedSubst c (fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) F' = s • F)
    (κ : Φ → ℕ → ℕ) (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    twoSidedSubst c g
        (∑ l' : WeylIndexFamily (fun _ : Φ ↦ N) κ, schur κ c l l' • firstColsCoord κ F' l') =
      s • firstColsCoord κ F l := by sorry

end New.Rows

end StackedDeterminants

end
