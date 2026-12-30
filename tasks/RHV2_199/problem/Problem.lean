import Lib.Adelic.Witt.WittTheorem
import Lib.GLn.SchurModule.WeylKernel

section FockForm

namespace New

open MvPolynomial «GL» Fintype Finset Matrix

variable {Φ : Type} {R : Type _} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
  (ξ η : WeylIndexFamily n κ → R)

lemma fockPairing_toPoly_nablaBasis_eq_mulVec (k : WeylIndexFamily n κ) :
    fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) =
      (((of fun i j : WeylIndexFamily n κ ↦
          fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j))ᵀ * weylGram n κ).map
        (Int.cast : ℤ → R) *ᵥ ξ) k := by sorry

omit [DecidableEq Φ] in

lemma fockPairing_weylKernel_permArray_self :
    fockPairing R (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ)))
        (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      hookNumber κ (rankAt n) := by sorry

lemma weylGram_mul_fockPairing :
    (weylGram n κ * of fun i j : WeylIndexFamily n κ ↦
        fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j)) =
      hookNumber κ (rankAt n) • 1 := by sorry

@[simp]
lemma fockPairing_toPoly_nablaBasis (k : WeylIndexFamily n κ) :
    fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) = hookNumber κ (rankAt n) * ξ k := by sorry

@[simp]
lemma fockPairing_toPoly_toPoly :
    fockPairing R (toPoly n κ ξ) (toPoly n κ η) =
      hookNumber κ (rankAt n) * ξ ⬝ᵥ weylGramOver *ᵥ η := by sorry

lemma exists_weylGram_mulVec_eq_hookNumber_smul (v : ColumnFilling n κ → ℤ) :
    ∃ η : WeylIndexFamily n κ → ℤ,
      weylGram n κ *ᵥ η = hookNumber κ (rankAt n) • ((fillingMatrix n κ)ᵀ *ᵥ v) := by sorry

end New

end FockForm

section OneRow

namespace New

open MvPolynomial Finset Matrix Nat

variable {Φ R : Type} [Fintype Φ] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

noncomputable def firstColumnExponent (α : ∀ τ : Φ, n τ → ℕ) : ((τ : Φ) × n τ) × ℕ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm fun x : (τ : Φ) × n τ ↦ α x.1 x.2).embDomain
    (Function.Embedding.sectL ((τ : Φ) × n τ) 0)

lemma firstColumnExponent_injective : Function.Injective (firstColumnExponent (n := n)) := by sorry

lemma prod_firstColumnExponent {M : Type} [CommMonoid M] (α : ∀ τ : Φ, n τ → ℕ)
    (f : ((τ : Φ) × n τ) × ℕ → ℕ → M) (hf : ∀ x : ((τ : Φ) × n τ) × ℕ, f x 0 = 1) :
    (firstColumnExponent α).prod f = ∏ τ : Φ, ∏ b : n τ, f (⟨τ, b⟩, 0) (α τ b) := by sorry

noncomputable def multinomialMonomial (R : Type) [CommRing R] (α : ∀ τ : Φ, n τ → ℕ) :
    MatrixPoly ((τ : Φ) × n τ) R :=
  monomial (firstColumnExponent α) (∏ τ : Φ, multinomial univ (α τ) : ℕ)

variable [∀ τ : Φ, DecidableEq (n τ)]

lemma prod_tableauPoly_one_row [CommRing R] {N : Φ → ℕ} (hN : ∀ τ : Φ, 1 < N τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < N τ → κ τ h = 0)
    (T : ∀ τ : Φ, Tableau (n τ) (N τ) (κ τ)) :
    ∏ τ : Φ, tableauPoly (m := (τ : Φ) × n τ) R (Sigma.mk τ) (T τ) =
      monomial (firstColumnExponent fun τ b ↦ #{j | T τ ⟨1, hN τ⟩ j (0 : Fin 1) = b}) 1 := by sorry

lemma hookNumber_one_row [DecidableEq Φ] {N : Φ → ℕ} (hN : ∀ τ : Φ, 1 < N τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < N τ → κ τ h = 0) :
    hookNumber κ N = (∏ τ : Φ, (κ τ 1)! : ℕ) := by sorry

variable [DecidableEq Φ] [Field R] [CharZero R]

lemma exists_toPoly_eq_sum_multinomialMonomial (h_card : ∀ τ : Φ, 1 < rankAt n τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < rankAt n τ → κ τ h = 0) :
    ∃ α : WeylIndexFamily n κ → ∀ τ : Φ, n τ → ℕ,
      Function.Injective α ∧
      (∀ (i : WeylIndexFamily n κ) (τ : Φ), ∑ b : n τ, α i τ b = κ τ 1) ∧
      ∀ ξ : WeylIndexFamily n κ → R,
        toPoly n κ ξ = ∑ i : WeylIndexFamily n κ, ξ i • multinomialMonomial R (α i) := by sorry

lemma toPoly_mem_span_multinomialMonomial_iff (h_card : ∀ τ : Φ, 1 < rankAt n τ)
    (hκ : ∀ (τ : Φ) (h : ℕ), 1 < h → h < rankAt n τ → κ τ h = 0) (A : Subring R)
    (ξ : WeylIndexFamily n κ → R) :
    toPoly n κ ξ ∈ Submodule.span A
        (multinomialMonomial R '' {α | ∀ τ : Φ, ∑ b : n τ, α τ b = κ τ 1}) ↔
      ∀ i : WeylIndexFamily n κ, ξ i ∈ A := by sorry

end New

end OneRow

namespace New

open MvPolynomial Matrix Complex ComplexOrder

variable {Φ : Type} {R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  {κ : Φ → ℕ → ℕ} (ξ : WeylIndexFamily n κ → ℂ)

noncomputable def weylNormSq : ℝ :=
  re (star ξ ⬝ᵥ (weylGram n κ).map (Int.cast : ℤ → ℂ) *ᵥ ξ)

@[simp]
lemma weylNormSq_nonneg : 0 ≤ weylNormSq ξ := by sorry

lemma weylNormSq_smul (t : ℂ) : weylNormSq (t • ξ) = ‖t‖ ^ 2 * weylNormSq ξ := by sorry

@[simp]
lemma weylNormSq_comp_smul {F : Type*} [FunLike F ℂ ℂ] [MulHomClass F ℂ ℂ] (σ : F) (t : ℂ) :
    weylNormSq (σ ∘ (t • ξ)) = ‖σ t‖ ^ 2 * weylNormSq (σ ∘ ξ) := by sorry

namespace «GL»

lemma posDef_cauchy_schwarz {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (h_posDef : PosDef M)
    (x y : ι → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤ (star y ⬝ᵥ M *ᵥ y).re * (star x ⬝ᵥ M *ᵥ x).re := by sorry

lemma coe_weylNormSq : weylNormSq ξ = star ξ ⬝ᵥ weylGramOver *ᵥ ξ := by sorry

omit [DecidableEq Φ] in

lemma star_weylEval (y : ((τ : Φ) × n τ) × ℕ → ℂ) :
    star (weylEval n κ y) = weylEval n κ (star y) := by sorry

lemma weylNormSq_weylEval_permArray (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    weylNormSq (weylEval n κ (permArray e)) = 1 := by sorry

lemma exists_tightFrame : ∃ η : ColumnFilling n κ → WeylIndexFamily n κ → ℤ,
    (∀ ξ : WeylIndexFamily n κ → ℂ,
      ∑ T : ColumnFilling n κ, (star (Int.cast ∘ η T) ⬝ᵥ weylGramOver *ᵥ ξ) • (Int.cast ∘ η T) =
        (hookNumber κ (rankAt n) : ℂ) ^ 2 • ξ) ∧
    ∀ T : ColumnFilling n κ,
      weylNormSq (Int.cast ∘ η T) ≤ (hookNumber κ (rankAt n) : ℝ) ^ 2 := by sorry

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in

lemma card_columnFilling_le {t L : ℕ} (ht : 1 ≤ t) (h_rank : ∀ τ : Φ, rankAt n τ ≤ t)
    (h_degree : ∑ τ : Φ, ∑ h ∈ Finset.range (rankAt n τ), h * κ τ h ≤ L) :
    Nat.card (ColumnFilling n κ) ≤ t ^ L := by sorry

lemma exists_toPoly_eq_hookNumber_smul {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ (rankAt n) • f := by sorry

end «GL»

end New

section Cartan

open Matrix Kronecker SetLike

namespace New.GL

variable {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

variable (R n κ κ') in

noncomputable def comulMatrix :
    Matrix (WeylIndexFamily n κ × WeylIndexFamily n κ') (WeylIndexFamily n (κ + κ')) R :=
  of fun (p, q) k ↦
    (Function.invFun (nablaCombination (κ + κ')) (nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q) k : ℤ)

lemma comulMatrix_mulVec_weylEval (y : (Σ τ : Φ, n τ) × ℕ → R) :
    comulMatrix R n κ κ' *ᵥ weylEval n (κ + κ') y =
      (vecMulVec (weylEval n κ' y) (weylEval n κ y)).vec := by sorry

variable [IsDomain R] [Infinite R]

lemma vecMul_comulMatrix_eq_iff {a : WeylIndexFamily n κ → R} {b : WeylIndexFamily n κ' → R}
    {x : WeylIndexFamily n (κ + κ') → R} :
    (vecMulVec b a).vec ᵥ* comulMatrix R n κ κ' = x ↔
      nablaCombination κ a * nablaCombination κ' b = nablaCombination (κ + κ') x := by sorry

lemma comulMatrix_isometry :
    (comulMatrix R n κ κ')ᵀ * ((weylGram n κ).map (Int.cast : ℤ → R) ⊗ₖ
        (weylGram n κ').map (Int.cast : ℤ → R) * comulMatrix R n κ κ') = weylGramOver := by sorry

lemma comulMatrix_equivariant (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ g ⊗ₖ schur κ' g * comulMatrix R n κ κ' =
      comulMatrix R n κ κ' * schur (κ + κ') g := by sorry

lemma comulMatrix_isometry_and_equivariant (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    let C := comulMatrix R n κ κ'

    Cᵀ * ((weylGram n κ).map (↑) ⊗ₖ (weylGram n κ').map (Int.cast : ℤ → R) * C) = weylGramOver ∧

    schur κ g ⊗ₖ schur κ' g * C = C * schur (κ + κ') g := by sorry

lemma hasLeftInv_comulMatrix : HasLeftInv (comulMatrix ℤ n κ κ') := by sorry

lemma _root_.New.weylNormSq_le_mul_of_toPoly_eq {ξ : WeylIndexFamily n κ → ℂ}
    {η : WeylIndexFamily n κ' → ℂ} {ζ : WeylIndexFamily n (κ + κ') → ℂ}
    (h_toPoly_eq : toPoly n (κ + κ') ζ = toPoly n κ ξ * toPoly n κ' η) :
    weylNormSq ζ ≤ weylNormSq ξ * weylNormSq η := by sorry

end New.GL

end Cartan

namespace New

open Matrix

variable {Φ n a S : Type} [Fintype Φ] [Fintype n] [CommRing S] [Algebra ℂ S] [Fintype a]
  [DecidableEq a] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
  (Y : Φ → n → a → S) (η : ∀ τ : Φ, ι τ → Matrix a n ℂ)

noncomputable def pairedDetProd : S :=
  ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map (algebraMap ℂ S) * of (Y τ)).det

end New
