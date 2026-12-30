import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
import New.Appendix.DiscreteSeries.SteepParameters

noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int New.HCParam

namespace New.DiscreteSeries

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {l : HCParam ε} {η : m → ℤˣ} {k : HCParam η}
  {j : S →* USign ε × USign η} {τ : X → m} {B : ℝ} {M : ℕ}

variable (ε) in

def noncompactPart (A : Matrix n n ℂ) : Matrix n n ℂ := A - blockDiagPart ε A

lemma two_mul_re_sub_one_apply (g : USign ε) (i : n) :
    2 * (((g : Matrix n n ℂ) - 1) i i).re =
      2 * ∑ j : n, ‖noncompactPart ε g i j‖ ^ 2 - ∑ j : n, ‖((g : Matrix n n ℂ) - 1) i j‖ ^ 2 := by sorry

lemma norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ)
    (h_lower : ∀ i : n, a * v i ^ 2 ≤ w i) (h_upper : ∀ i j : n, ε i ≠ ε j → w i ≤ C) :
    a * ‖intDiagonal v * ((g : Matrix n n ℂ) - 1)‖ ^ 2 +
        2 * (intDiagonal w * ((g : Matrix n n ℂ) - 1)).trace.re ≤
      2 * C * ‖noncompactPart ε g‖ ^ 2 := by sorry

lemma norm_sub_one_sq (g : USign ε) :
    ‖(g : Matrix n n ℂ) - 1‖ ^ 2 =
      2 * ‖noncompactPart ε g‖ ^ 2 - 2 * ((g : Matrix n n ℂ) - 1).trace.re := by sorry

omit [Fintype n] in
lemma conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by sorry

lemma norm_signMatrix_mul (A : Matrix n n ℂ) : ‖signMatrix ε * A‖ = ‖A‖ := by sorry

lemma norm_signMatrix_mul_conjTranspose_mul_signMatrix (A : Matrix n n ℂ) :
    ‖signMatrix ε * Aᴴ * signMatrix ε‖ = ‖A‖ := by sorry

lemma norm_noncompactPart_inv (g : USign ε) :
    ‖noncompactPart ε (g⁻¹ : USign ε)‖ = ‖noncompactPart ε g‖ := by sorry

lemma norm_sub_one_le_norm_mul_self_sub_one {z : Matrix X X ℂ} (hz : z.PosSemidef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by sorry

def offBlockIndicator (e : X ⊕ Fin M ≃ n) (i : n) : ℤ := (e.symm i).elim 0 1

abbrev onBlock (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) : Matrix X X ℂ :=
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

lemma norm_onBlock_le (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) : ‖onBlock e A‖ ≤ ‖A‖ := by sorry

lemma norm_sq_le_rows_add_columns_add_block (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤
      ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 + ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 +
        ‖onBlock e A‖ ^ 2 := by sorry

lemma norm_onBlock_gram_sub_one_le (e : X ⊕ Fin M ≃ n) (hε : ∀ x : X, ε (e (.inl x)) = 1)
    (g : USign ε) :
    ‖(onBlock e g)ᴴ * onBlock e g - 1‖ ≤
      ‖intDiagonal (offBlockIndicator e) * ((g : Matrix n n ℂ) - 1)‖ ^ 2 := by sorry

lemma exists_unitary_sub_one_eq_inclMatrix {u : Matrix X X ℂ} {Y : Type} [Fintype Y]
    (f : X ⊕ Y ≃ n) (hε : ∀ x : X, ε (f (.inl x)) = 1) (hu : uᴴ * u = 1) :
    ∃ s : USign ε, (s : Matrix n n ℂ) - 1 =
      inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ := by sorry

variable {e : X ⊕ Fin M ≃ n} {φ : S → ℂ}

lemma hasSum_trace_geom {A : Matrix n n ℂ} (hA : ‖A‖ ≤ 2⁻¹) (D : Matrix n n ℂ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    HasSum (fun i : ℕ ↦ trace (D * ((-(r • A)) ^ i * A))) (trace (D * ((1 + r • A)⁻¹ * A))) := by sorry

lemma phase_sub (y z : Matrix n n ℂ × Matrix m m ℂ) :
    l.phase k (y - z) = l.phase k y - l.phase k z := by sorry

lemma IsLaplaceDatum.phase_pow_mul (hj : IsLaplaceDatum l k j τ B e φ) (s : S) (i : ℕ) :
    l.phase k (subOnePair j s ^ i * subOnePair j s) = 0 ^ i * φ s := by sorry

lemma IsLaplaceDatum.phase_logOneAdd (hj : IsLaplaceDatum l k j τ B e φ) (s : S)
    (h_fst : ‖(subOnePair j s).1‖ ≤ 2⁻¹) (h_snd : ‖(subOnePair j s).2‖ ≤ 2⁻¹) :
    l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s := by sorry

lemma principalMinor_eq_ite_det {w : n → ℤ} {x : Matrix n n ℂ}
    (hx : ∀ i j : n, w i ≠ 0 → (x - 1) i j = 0) (c : ℤ) :
    principalMinor x (fun i : n ↦ c ≤ w i) = if c ≤ 0 then x.det else 1 := by sorry

lemma weightMinors_mul_eq_of_zero_weight_block {w : n → ℤ} {x : Matrix n n ℂ} (hx_det : x.det ≠ 0)
    (hx_block : ∀ i j : n, w i ≠ w j → x i j = 0) (hx_row : ∀ i j : n, w i ≠ 0 → (x - 1) i j = 0)
    (y : Matrix n n ℂ) : weightMinors w (x * y) = weightMinors w y := by sorry

omit [Fintype n] [DecidableEq X] in

lemma inclMatrix_mul_mul_conjTranspose_apply_eq_zero {σ : X → n} (u : Matrix X X ℂ) {i j : n}
    (hij : i ∉ range σ ∨ j ∉ range σ) : (inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) i j = 0 := by sorry

omit [Fintype n] [DecidableEq X] in

lemma apply_eq_zero_of_sub_one_eq_inclMatrix {α : Type*} {f : n → α} {c : α} {σ : X → n}
    (hσ : ∀ x : X, f (σ x) = c) {u : Matrix X X ℂ} {A : Matrix n n ℂ}
    (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) {i j : n} (hij : f i ≠ f j) :
    A i j = 0 := by sorry

omit [DecidableEq X] in

lemma mem_blockDiagAlg_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ x : X, ε (σ x) = 1)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    A ∈ blockDiagAlg ε := by sorry

omit [Fintype n] [DecidableEq X] in

lemma sub_one_apply_eq_zero_of_weight_ne_zero {w : n → ℤ} {σ : X → n}
    (hσ_weight : ∀ x : X, w (σ x) = 0) {u : Matrix X X ℂ} {A : Matrix n n ℂ}
    (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (i j : n) (hi : w i ≠ 0) :
    (A - 1) i j = 0 := by sorry

omit [DecidableEq X] in

lemma intDiagonal_mul_sub_one_eq_zero {w : n → ℤ} {σ : X → n} (hσ_weight : ∀ x : X, w (σ x) = 0)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    intDiagonal w * (A - 1) = 0 := by sorry

omit [DecidableEq X] in

lemma dsCoeff_mul_eq_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ i : X, ε (σ i) = 1)
    (hσ_weight : ∀ i : X, l.lowestKType (σ i) = 0) {x : Matrix X X ℂ} {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) - 1 = inclMatrix ℂ σ * (x * (inclMatrix ℂ σ)ᴴ)) (g : USign ε) :
    l.dsCoeff (g₀ * g : USign ε) = l.dsCoeff g := by sorry

lemma norm_noncompactPart_mul_of_mem_blockDiagAlg {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) ∈ blockDiagAlg ε) (g : USign ε) :
    ‖noncompactPart ε (g₀ * g : USign ε)‖ = ‖noncompactPart ε g‖ := by sorry

lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (hμ : ∀ i : ι, 0 ≤ μ i) :
    1 + ∑ i ∈ s, μ i ≤ ∏ i ∈ s, (1 + μ i) := by sorry

lemma one_add_norm_sq_le_norm_det_one_add (A : Matrix n n ℂ) :
    1 + ‖A‖ ^ 2 ≤ ‖(1 + Aᴴ * A).det‖ := by sorry

lemma conjTranspose_blockDiagPart_mul_blockDiagPart (g : USign ε) :
    (blockDiagPart ε g)ᴴ * blockDiagPart ε g =
      1 + (noncompactPart ε g)ᴴ * noncompactPart ε g := by sorry

lemma norm_dsCoeff_pow_four_le {h : ℕ} [hg : l.HasLargeGap h] (g : USign ε) :
    ‖l.dsCoeff g‖ ^ 4 ≤ (1 + ‖noncompactPart ε g‖ ^ 2)⁻¹ ^ h := by sorry

lemma IsLaplaceDatum.norm_intDiagonal_mul_subOnePair_sq_le (hj : IsLaplaceDatum l k j τ B e φ)
    (hB : 1 ≤ B) (s : S) :
    ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by sorry

lemma IsLaplaceDatum.norm_subOnePair_mul_intDiagonal_sq_le (hj : IsLaplaceDatum l k j τ B e φ)
    (hB : 1 ≤ B) (s : S) :
    ‖(subOnePair j s).1 * intDiagonal (offBlockIndicator e)‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by sorry

lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_onBlock_eq (hj : IsLaplaceDatum l k j τ B e φ)
    {u : Matrix X X ℂ} (hu : u ∈ unitaryGroup X ℂ) (s : S) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      onBlock e (j t).1 = u * onBlock e (j s).1 ∧
      ‖noncompactPart ε (j t).1‖ = ‖noncompactPart ε (j s).1‖ ∧
      ‖noncompactPart η (j t).2‖ = ‖noncompactPart η (j s).2‖ := by sorry

lemma IsLaplaceDatum.norm_snd_sq (hj : IsLaplaceDatum l k j τ B e φ) (s : S) :
    ‖(subOnePair j s).2‖ ^ 2 =
      ‖(subOnePair j s).1‖ ^ 2 - 2 * ‖noncompactPart ε (j s).1‖ ^ 2 +
        2 * ‖noncompactPart η (j s).2‖ ^ 2 := by sorry

lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le
    (hj : IsLaplaceDatum l k j τ B e φ) (r : ℝ) (hB : 1 ≤ B)
    (hr_pos : 0 < r) (hr_small : r ≤ 6⁻¹) (s : S)
    (hs : ‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      ‖(subOnePair j t).1‖ ≤ 4 * r ∧
      ‖(subOnePair j t).2‖ ≤ 4 * r := by sorry

end New.DiscreteSeries

end Localization

end
