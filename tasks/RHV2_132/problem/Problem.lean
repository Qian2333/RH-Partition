import Lib.Adelic.Unitary.Defs
import Lib.GLn.SchurModule.TensorModel
import Lib.Shimura.ComplexTheta.AppellHumbertData

section Hook

open MvPolynomial Finset Matrix Finsupp Nat RingHom

namespace New

variable {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}

@[simp]
lemma hookNumber_pos : 0 < hookNumber κ N := by sorry

@[simp]
lemma hookNumber_ne_zero : hookNumber κ N ≠ 0 := by sorry

lemma prod_factorial_le_factorial_sum {ι : Type} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i)! ≤ (∑ i ∈ s, a i)! := by sorry

lemma fockPairing_monomial_monomial_le {σ : Type} (α β : σ →₀ ℕ) (ε ε' : ℤˣ) :
    fockPairing ℤ (monomial α (ε : ℤ)) (monomial β (ε' : ℤ)) ≤ (α.degree)! := by sorry

lemma fockPairing_tableauPoly_le {n : Φ → Type} (T : ∀ τ : Φ, Tableau (n τ) (N τ) (κ τ))
    (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    fockPairing ℤ (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ))
      (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ)) ≤ (L : ℤ) ^ (3 * L) := by sorry

lemma hookNumber_le (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    hookNumber κ N ≤ ((L : ℤ) ^ L) ^ 3 := by sorry

end New

end Hook

section Gram

open MvPolynomial Module New «GL» ComplexOrder Sigma Function Fintype Equiv Finset Matrix

variable {Φ : Type}
  {R S : Type _} [CommRing R] [CommRing S] [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S)
  (N : Φ → ℕ) (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
  (ξ η : WeylIndexFamily n κ → R) (s : Φ → R) (y : (Σ τ : Φ, n τ) × ℕ → R)

namespace New.GL

def squarePart (τ : Φ) : Matrix (n τ) (n τ) R := of fun a b : n τ ↦ y (⟨τ, a⟩, e τ b)

lemma schur_squarePart_mulVec :
    schur κ (squarePart e y) *ᵥ weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)) =
      weylEval n κ y := by sorry

lemma ext_weylEval [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {L L' : (WeylIndexFamily n κ → R) →ₗ[R] M} {s : Set R} (d : Φ → ℕ)
    (h_agree : ∀ y : (Σ τ : Φ, n τ) × ℕ → R, (∀ p : (Σ τ : Φ, n τ) × ℕ, y p ∈ s) →
      eval y (detPow R n d) ≠ 0 → L (weylEval n κ y) = L' (weylEval n κ y))
    (hs_infinite : s.Infinite) : L = L' := by sorry

section

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

lemma map_weylKernel : MvPolynomial.map φ (weylKernel n κ y) = weylKernel n κ (φ ∘ y) := by sorry

lemma rowSubst_highestPoly :
    rowSubst (fun τ : Φ ↦ of fun (i : Fin (N τ)) (a : n τ) ↦ y (⟨τ, a⟩, i)) (highestPoly R κ N) =
      ∏ τ : Φ, ∏ h ∈ range (N τ),
        (of fun s t : Fin h ↦ ∑ a : n τ, y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det ^ κ τ h := by sorry

lemma weylKernel_symm :
    weylKernel n κ y = MvPolynomial.eval (C ∘ y)
      (weylKernel n κ (X : (Σ τ : Φ, n τ) × ℕ → MatrixPoly (Σ τ : Φ, n τ) R)) := by sorry

end

omit [∀ τ : Φ, DecidableEq (n τ)] in

lemma weylKernel_borelMul (b : Φ × ℕ × ℕ → R) :
    weylKernel n κ (borelMul fst b y) =
      ((diagramWeight (rankAt n) κ).prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) •
        weylKernel n κ y := by sorry

@[simp ←]
lemma eval_toPoly : MvPolynomial.eval y (toPoly n κ ξ) = weylEval n κ y ⬝ᵥ weylGramOver *ᵥ ξ := by sorry

lemma nablaCombination_weylGramOver_mulVec :
    nablaCombination κ (weylGramOver *ᵥ ξ) = toPoly n κ ξ := by sorry

noncomputable def blockScalar (τ : Φ) : Matrix (n' τ) (n' τ) R :=
  ((g τ).fromBlocks 0 0 (diagonal fun _ ↦ s τ)).reindex (ι τ) (ι τ)

omit [DecidableEq Φ] in

@[grind]
lemma diagramWeight_eq_succ_add (τ : Φ) (i : ℕ) :
    diagramWeight N κ (τ, i) =
      diagramWeight N κ (τ, i + 1) + if i + 1 < N τ then κ τ (i + 1) else 0 := by sorry

lemma rowSubst_weylKernel_permArray (hg_tri : ∀ τ : Φ, (g τ)ᵀ.BlockTriangular (e τ)) :
    rowSubst g (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ))) =
      (∏ τ : Φ, ∏ a : n τ, g τ a a ^ diagramWeight (rankAt n) κ (τ, e τ a)) •
        weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)) := by sorry

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
lemma rankAt_eq_succ (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (τ : Φ) : rankAt n' τ = rankAt n τ + 1 := by sorry

end «GL»

@[simp]
lemma toPoly_weylEval : toPoly n κ (weylEval n κ y) = weylKernel n κ y := by sorry

lemma GL.weylGram_eq_submatrix {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (κ : Φ → ℕ → ℕ) (p : Φ ≃ Ψ) :
    weylGram n κ =
      (weylGram (fun σ : Ψ ↦ n (p.symm σ)) fun σ : Ψ ↦ κ (p.symm σ)).submatrix
        (p.piCongrLeft' fun τ : Φ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ))
        (p.piCongrLeft' fun τ : Φ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ)) := by sorry

@[simp]
lemma map_toPoly : MvPolynomial.map φ (toPoly n κ ξ) = toPoly n κ (φ ∘ ξ) := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] in

lemma weylKernel_eq_sum_fillingPoly (y : (Σ τ : Φ, n τ) × ℕ → R) :
    weylKernel n κ y = ∑ T : ColumnFilling n κ, eval y (fillingPoly R T) • fillingPoly R T := by sorry

lemma fillingMatrix_transpose_mul_self :
    (fillingMatrix n κ)ᵀ * fillingMatrix n κ = weylGram n κ := by sorry

lemma weylGramOver_eq_transpose_mul :
    (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R) =
      (fillingMatrixOver R n κ)ᵀ * fillingMatrixOver R n κ := by sorry

lemma toPoly_eq_sum_fillingPoly (ξ : WeylIndexFamily n κ → R) :
    toPoly n κ ξ = ∑ T : ColumnFilling n κ, (fillingMatrixOver R n κ *ᵥ ξ) T • fillingPoly R T := by sorry

lemma weylGram_isSymm : (weylGram n κ).IsSymm := by sorry

lemma weylGramOver_posDef :
    (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ).PosDef := by sorry

lemma weylGramOver_mul_schur :
    weylGramOver * schur κ g = (schur κ fun τ : Φ ↦ (g τ)ᵀ)ᵀ * weylGramOver := by sorry

lemma GL.vecMul_schur_eq_iff (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    {c : WeylIndexFamily n' κ → R} {x : WeylIndexFamily n κ → R} :
    c ᵥ* schur κ z = x ↔
      rowSubst z (nablaCombination κ c) =
        nablaCombination κ x * detPow R n (schurDetExp n n' κ) := by sorry

@[simp]
lemma toPoly_schur (h_fits : FitsRanks n n' κ) [IsDomain R] [CharZero R]
    (z : (τ : Φ) → Matrix (n' τ) (n τ) R) (ξ : WeylIndexFamily n κ → R) :
    toPoly n' κ (schur κ z *ᵥ ξ) =
      rowSubst (fun τ : Φ ↦ (z τ)ᵀ) (toPoly n κ ξ * detPow R n (schurDetExp n n' κ)) := by sorry

variable [IsDomain R] [CharZero R]

lemma toPoly_injective : Function.Injective (toPoly (R := R) n κ) := by sorry

lemma range_toPoly : (toPoly n κ).range = nablaFamily ℂ n κ := by sorry

end New

end Gram

section SchurLemma

namespace New

open MvPolynomial Matrix «GL» RingHom Function

variable {Φ : Type} {K : Type _} [Field K] [CharZero K] [Fintype Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}

section Density

open Complex Norms.L2Operator NormedSpace ComplexStarModule

lemma GL.analyticOnNhd_evalMatrix {P : MvPolynomial ((τ : Φ) × n τ × n τ) ℂ} :
    AnalyticOnNhd ℂ (fun g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ ↦ evalMatrix g P) ⊤ := by sorry

lemma GL.zariski_dense_unitary (x : (τ : Φ) → Matrix (n τ) (n τ) ℂ)
    (P : MvPolynomial ((τ : Φ) × n τ × n τ) ℂ)
    (hP : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᴴ * g τ = 1) → evalMatrix g P = 0) :
    evalMatrix x P = 0 := by sorry

end Density

variable [DecidableEq Φ]

lemma GL.ext_schur_weylEval (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    {M : Type*} [AddCommGroup M] [Module K M] {L L' : (WeylIndexFamily n κ → K) →ₗ[K] M}
    (h_agree : ∀ g : ∀ τ : Φ, GL (n τ) K,
      L (schur κ (fun τ : Φ ↦ (g τ).val) *ᵥ
          weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ))) =
        L' (schur κ (fun τ : Φ ↦ (g τ).val) *ᵥ
          weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)))) : L = L' := by sorry

lemma mem_range_scalar_of_commute_schur {T : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ}
    (hT : ∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ,
      (∀ τ : Φ, (g τ)ᴴ * g τ = 1) → Commute T (schur κ g)) :
    T ∈ Set.range (scalar (WeylIndexFamily n κ)) := by sorry

end New

end SchurLemma
