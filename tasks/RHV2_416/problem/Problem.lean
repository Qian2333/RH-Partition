import Lib.GLn.SchurModule.SchurOrthogonality

noncomputable section

section Polarisation

open Matrix MvPolynomial Submodule Fintype ComplexOrder New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] {κ : Φ → ℕ → ℕ}

lemma span_conjWeylRep_eq_top (e : Φ → ℤ) {v : WeylIndex n κ → ℂ} (hv : v ≠ 0) :
    span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦ conjWeylRep κ e x v) = ⊤ := by sorry

lemma mem_span_rowSubst_unitary {f g : MatrixPoly (Σ _ : Φ, n) ℂ}
    (hf : f ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) (hf_ne : f ≠ 0)
    (hg : g ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) :
    g ∈ span ℂ (Set.range fun u : Φ → USign (1 : n → ℤˣ) ↦
      rowSubst (fun τ : Φ ↦ (u τ).val.valᵀ) f) := by sorry

variable {p : Type} [Fintype p] [DecidableEq p] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]

omit [DecidableEq Φ] [DecidableEq n] in

lemma map_pairedDetProd {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (φ : S →ₐ[ℂ] S') (Y : Φ → n → p → S) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    φ (pairedDetProd Y η) = pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ φ (Y τ i k)) η := by sorry

omit [DecidableEq Φ] [DecidableEq n] in

lemma pairedDetProd_mem_nablaFamily (hp : card p < card n) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η ∈
      nablaFamily ℂ (fun _ : Φ ↦ n) fun τ : Φ ↦ Pi.single (card p) (card (ι τ)) := by sorry

omit [DecidableEq Φ] [DecidableEq n] in

lemma rowSubst_pairedDetProd_X (z : Φ → Matrix n n ℂ) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    rowSubst z (pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η) =
      pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ)))
        fun (τ : Φ) (k : ι τ) ↦ η τ k * z τ := by sorry

theorem exists_pairedDetProd_eq_sum_unitary (hp : card p < card n) {r : p → n}
    (hr : r.Injective) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    ∃ c : (Φ → USign (1 : n → ℤˣ)) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : Φ → n → p → S),
        pairedDetProd Y η =
          c.sum fun (u : Φ → USign (1 : n → ℤˣ)) (z : ℂ) ↦ z • pairedDetProd Y
            fun (τ : Φ) (_ : ι τ) ↦ (1 : Matrix n n ℂ).submatrix r id * (u τ).val.valᵀ := by sorry

end New

end Polarisation

section Averaging

open Matrix MvPolynomial MeasureTheory New.GL New.Rows

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n] [DecidableEq n]

lemma exists_forall_map_eq_integral_translate (q : MvPolynomial (Φ × n × n) ℂ)
    {w : (Φ → USign (1 : n → ℤˣ)) → ℂ} (hw : Continuous w) :
    ∃ mean : MvPolynomial (Φ × n × n) ℂ, ∀ M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ,
      M mean = ∫ u : Φ → USign (1 : n → ℤˣ), w u *
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) := by sorry

lemma eq_smul_det_pow_of_unitary (c : Φ → ℕ) {f : MvPolynomial (Φ × n × n) ℂ} {a : ℂ}
    (hf : ∀ x : Φ → USign (1 : n → ℤˣ),
      f.eval (fun ((τ, i, j) : Φ × n × n) ↦ (x τ).val.val j i) =
        a * ∏ τ : Φ, (x τ).val.val.det ^ c τ) :
    f = a • ∏ τ : Φ, variableMinor τ id id ^ c τ := by sorry

lemma exists_forall_eq_mul_map_det_pow (c : Φ → ℕ) (q : MvPolynomial (Φ × n × n) ℂ) :
    ∃ a : ℂ, ∀ (M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ) (t : ℂ),
      (∀ u : Φ → USign (1 : n → ℤˣ),
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) =
          t * ∏ τ : Φ, (u τ).val.val.det ^ c τ) →
      t = a * M (∏ τ : Φ, variableMinor τ id id ^ c τ) := by sorry

end New

end Averaging

end
