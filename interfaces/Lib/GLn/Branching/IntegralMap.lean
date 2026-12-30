import Lib.GLn.Branching.NormBound

noncomputable section

section Branching

open MvPolynomial Finset Fintype Matrix ComplexOrder Norms.L2Operator RingHom

namespace New.GL

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  [∀ τ : Φ, DecidableEq (N τ)] (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ κ₀ γ κ' : Φ → ℕ → ℕ}

def _root_.New.SpansBranchingMaps (e₀ e : Φ → ℤ)
    (A : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ) : Prop :=
  ∀ T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ,
    (∀ g : ∀ τ : Φ, GL (n τ) ℂ, (∀ τ : Φ, (g τ).valᴴ * (g τ).val = 1) →
      ∃ x : (τ : Φ) → GL (N τ) ℂ,
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) 1 τ) ∧
        T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
    ∃ a : ℂ, T = a • A

lemma exists_cyclic_lower_triangular (κ : Φ → ℕ → ℕ) :
    ∃ v : WeylIndexFamily N κ → ℂ, ∀ r : WeylIndexFamily N κ → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur κ (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 := by sorry

private def branchKernel (γ κ' : Φ → ℕ → ℕ) {S : Type} [CommRing S] (x : Sigma n × ℕ → S)
    (y : Sigma N × ℕ → S) : S :=
  eval y (rowSubst (blockScalar ι (fun τ : Φ ↦ (squarePart (rowEquivFin n) x τ)ᵀ) 1)
    (branchVector S ι γ κ'))

variable (n) in

private def detPowToPoly (κ₀ κ' : Φ → ℕ → ℕ) (S : Type) [CommRing S] :
    (WeylIndexFamily n κ₀ → S) →ₗ[S] MatrixPoly (Sigma n) S :=
  .mulRight S (detPow S n fun τ : Φ ↦ κ' τ (rankAt n τ)) ∘ₗ toPoly n κ₀

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in

private lemma map_branchKernel {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    φ (branchKernel ι γ κ' x y) =
      branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ φ (x p)) fun p : Sigma N × ℕ ↦ φ (y p) := by sorry

omit [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in

private lemma branchKernel_borelMul {S : Type} [CommRing S] (b : Φ × ℕ × ℕ → S)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (borelMul Sigma.fst b y) =
      ((diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ').prod
        fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) * branchKernel ι γ κ' x y := by sorry

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] in

private lemma branchKernel_blockScalar {S : Type} [CommRing S] (g : ∀ τ : Φ, Matrix (n τ) (n τ) S)
    (s : Φ → S) (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (fun p : Sigma N × ℕ ↦
        ∑ a : N p.1.fst, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)) =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
        branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦
          ∑ a : n p.1.fst, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)) y := by sorry

private lemma detPowToPoly_smul_schur_mulVec {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) S) (θ : WeylIndexFamily n κ₀ → S) :
    detPowToPoly n κ₀ κ' S ((∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ θ) =
      rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (detPowToPoly n κ₀ κ' S θ) := by sorry

omit [∀ τ : Φ, DecidableEq (N τ)] in

private lemma exists_eval_detPowToPoly_eq_mul_branchKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η)
    (y : Sigma N × ℕ → MatrixPoly (Sigma N) ℤ)
    (hy : ∀ (τ : Φ) (j : ℕ), y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0) :
    ∃ θ : WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ, ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
      eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) = c * branchKernel ι γ κ' x y := by sorry

lemma exists_int_branching_of_weylKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η) :
    ∃ B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ,

      nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
          (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
            B.map (Int.cast : ℤ → ℂ)) =
        (c : ℂ) • branchVector ℂ ι γ κ' ∧

      ∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) (s : Φ → R),
        B.map (Int.cast : ℤ → R) * schur (γ + κ') (blockScalar ι g s) =
          (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0) * (g τ).det ^ κ' τ (rankAt n τ)) •
            (schur κ₀ g * B.map (Int.cast : ℤ → R)) := by sorry

lemma spansBranchingMaps_of_equivariant {c : ℤ} (hc : c ≠ 0) {e e₀ : Φ → ℤ}
    (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ))) :
    SpansBranchingMaps ι e₀ e (B.map (Int.cast : ℤ → ℂ)) := by sorry

lemma _root_.New.exists_branching_matrix (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (hκ : γ + κ' = κ)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0) (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ)) :
    ∃ br : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℤ,

      (∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → GL (n τ) R) (s : Φ → Rˣ)
        (x : (τ : Φ) → GL (N τ) R),
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) (fun τ : Φ ↦ (s τ).val) τ) →
        br.map (Int.cast : ℤ → R) * weylRep κ e x =
          (∏ τ : Φ, s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) •
            (weylRep κ₀ e₀ g * br.map (Int.cast : ℤ → R))) ∧

      (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L →
        ∀ ξ : WeylIndexFamily N κ → ℂ,
          weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧

      SpansBranchingMaps ι e₀ e (br.map (Int.cast : ℤ → ℂ)) := by sorry

end New.GL

end Branching

end
