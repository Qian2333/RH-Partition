import Lib.DiscreteSeries.FlenstedJensen.Defs
import Lib.General.Analysis.HolomorphicIntegrals

namespace New

open Matrix Finset Complex ComplexConjugate Norms.L2Operator DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

omit [DecidableEq n] in

theorem DiscreteSeries.neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) (i : n) :
    -∑ j : n, |w j| ≤ w i ∧ w i ≤ ∑ j : n, |w j| := by sorry

theorem weightMinors_transpose : weightMinors w xᵀ = weightMinors w x := by sorry

lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ := by sorry

theorem weightMinors_neg (hx : x.det ≠ 0) (w : n → ℤ) :
    weightMinors (-w) x = weightMinors w x⁻¹ := by sorry

theorem weightMinors_eq_det_zpow_mul_prod (hx : x.det ≠ 0) (a b : ℤ)
    (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) :
    weightMinors w x = x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by sorry

lemma analyticAt_weightMinors (hx : x.det ≠ 0) : AnalyticAt ℂ (weightMinors w) x := by sorry

@[simp]
theorem weightMinors_const (hx : x.det ≠ 0) (c : ℤ) :
    weightMinors (fun _ : n ↦ c) x = x.det ^ c := by sorry

theorem weightMinors_add_ite (hx : x.det ≠ 0) (hc : 0 ≤ c)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i : n ↦ w i + (if p i then c else 0)) x =
      weightMinors w x * principalMinor x p ^ c := by sorry

theorem DiscreteSeries.weightMinors_ite_eq_zpow (hx : x.det ≠ 0) (hc : 0 ≤ c) :
    weightMinors (fun i : n ↦ if p i then c else 0) x = principalMinor x p ^ c := by sorry

@[simp]
lemma weightMinors_diagonal_mul (hx : x.det ≠ 0) (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d * x) = (∏ i : n, d i ^ w i) * weightMinors w x := by sorry

@[simp]
theorem weightMinors_one : weightMinors w 1 = 1 := by sorry

@[simp]
theorem weightMinors_diagonal (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d) = ∏ i : n, d i ^ w i := by sorry

theorem DiscreteSeries.det_eq_prod_diag_of_blockTriangular (ho : o.Injective)
    (h_tri : b.BlockTriangular o) : b.det = ∏ i : n, b i i := by sorry

theorem IsBorelMatrix.mul (hb : IsBorelMatrix o b) (hb' : IsBorelMatrix o b') :
    IsBorelMatrix o (b * b') := by sorry

theorem IsBorelMatrix.inv (hb : IsBorelMatrix o b) : IsBorelMatrix o b⁻¹ := by sorry

theorem IsBorelMatrix.diag_ne_zero (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b i i ≠ 0 := by sorry

theorem IsBorelMatrix.mul_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (i : n) : (b * b') i i = b i i * b' i i := by sorry

theorem IsBorelMatrix.inv_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b⁻¹ i i = (b i i)⁻¹ := by sorry

end New

section FischerInequality

open Matrix ComplexOrder Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem New.fischer_det_inequality {m : Type*} [Fintype m] [DecidableEq m]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by sorry

theorem New.fischer_inequality {z : Matrix n n ℂ} (hz : z.PosSemidef) (p q : n → Prop)
    {r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h_disj : ∀ i : n, p i → ¬q i) (h_union : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖ := by sorry

lemma New.hadamard_det_inequality {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by sorry

end FischerInequality

section MinorExpansions

open Matrix Finset Set.powersetCard ComplexOrder

namespace New

variable {R I L N c : Type} [CommRing R] {k : ℕ}

abbrev enumSubset [LinearOrder I] (S : Set.powersetCard I k) : Fin k → I := ofFinEmbEquiv.symm S

lemma alternatingMap_eq_sum_minors [Fintype I] [LinearOrder I]
    (f : (I → R) [⋀^Fin k]→ₗ[R] R) (X : Matrix I (Fin k) R) :
    f (fun a : Fin k ↦ X.col a) = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * f fun a : Fin k ↦ Pi.single (enumSubset S a) 1 := by sorry

theorem det_mul_eq_sum_minors [Fintype I] [LinearOrder I] (A : Matrix (Fin k) I R)
    (X : Matrix I (Fin k) R) :
    (A * X).det = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * (A.submatrix id (enumSubset S)).det := by sorry

lemma exists_alternatingMap_det_fromCols [Fintype L] [DecidableEq L] (e : L ≃ Fin k ⊕ c)
    (Z : Matrix L c R) :
    ∃ f : (L → R) [⋀^Fin k]→ₗ[R] R, ∀ Y : Matrix L (Fin k) R,
      ((fromCols Y Z).submatrix id e).det = f fun a : Fin k ↦ Y.col a := by sorry

theorem det_fromCols_eq_sum_minors [Fintype L] [DecidableEq L] [Fintype N] [LinearOrder N]
    (e : L ≃ Fin k ⊕ c) (r : N → L) (X : Matrix N (Fin k) R) (Z : Matrix L c R) :
    ((fromCols ((1 : Matrix L L R).submatrix id r * X) Z).submatrix id e).det =
      ∑ S : Set.powersetCard N k, (X.submatrix (enumSubset S) id).det *
        ((fromCols ((1 : Matrix L L R).submatrix id (r ∘ enumSubset S)) Z).submatrix id e).det := by sorry

lemma norm_det_fromCols_one_submatrix [Fintype L] [DecidableEq L] [Fintype c] [DecidableEq c]
    (e : L ≃ Fin k ⊕ c) {ι : Fin k → L} {t : c → L} (h_bij : Function.Bijective (Sum.elim ι t))
    (Z : Matrix L c ℂ) :
    ‖((fromCols ((1 : Matrix L L ℂ).submatrix id ι) Z).submatrix id e).det‖ =
      ‖(Z.submatrix t id).det‖ := by sorry

theorem sum_norm_det_fromCols_sq_le [Fintype L] [DecidableEq L] [Fintype c] [Fintype N]
    [LinearOrder N] (e : L ≃ Fin k ⊕ c) (r : N ↪ L) (Z : Matrix L c ℂ) :
    ∑ S : Set.powersetCard N k,
        ‖((fromCols ((1 : Matrix L L ℂ).submatrix id (r ∘ enumSubset S)) Z).submatrix
          id e).det‖ ^ 2 ≤
      ∏ b : c, ∑ x : L, ‖Z x b‖ ^ 2 := by sorry

end New

end MinorExpansions
