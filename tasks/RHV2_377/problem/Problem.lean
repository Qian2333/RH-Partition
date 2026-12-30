import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import New.Appendix.DiscreteSeries.MinorSecondOrder

open Matrix Finset Norms.Frobenius Complex ComplexConjugate ComplexOrder

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
  {A B P Q X Y Z k u : Matrix n n ℂ} {δ ζ : ℝ} {p : n → Prop} [DecidablePred p]

lemma norm_det_sq_le_exp (Y : Matrix n n ℂ) :
    ‖Y.det‖ ^ 2 ≤ Real.exp (Yᴴ * Y - 1).trace.re := by sorry

lemma principalMinor_eq_det_coordProj (X : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] :
    principalMinor X p = (1 + coordProj p * (X - 1)).det := by sorry

lemma conjTranspose_mul_self_one_sub_mul_mul (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ((1 - P) * k * P)ᴴ * ((1 - P) * k * P) = P - P * kᴴ * P * k * P := by sorry

lemma norm_lie_sq_of_unitary (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖⁅P, k⁆‖ ^ 2 = 2 * ‖(1 - P) * k * P‖ ^ 2 := by sorry

theorem norm_principalMinor_sq_le_exp (p : n → Prop) [DecidablePred p] (hk : kᴴ * k = 1) :
    ‖principalMinor k p‖ ^ 2 ≤ Real.exp (-(‖⁅coordProj p, k⁆‖ ^ 2 / 2)) := by sorry

lemma exp_apply_eq_one_apply_of_le (hu : ∀ i j : n, o i ≤ o j → u i j = 0) {i j : n}
    (hij : o i ≤ o j) :
    NormedSpace.exp u i j = (1 : Matrix n n ℂ) i j := by sorry

lemma exp_neg_lowerMask_apply_of_le (ε : n → ℤˣ) (Z : Matrix n n ℂ) {i j : n} (hij : o i ≤ o j) :
    NormedSpace.exp (-lowerMask ε o Z) i j = (1 : Matrix n n ℂ) i j := by sorry

lemma exp_neg_lowerMask_mem_blockDiagAlg (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    NormedSpace.exp (-lowerMask ε o Z) ∈ blockDiagAlg ε := by sorry

lemma isBorelMatrix_exp_neg_lowerMask (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (NormedSpace.exp (-lowerMask ε o Z)) := by sorry

lemma diagChar_exp_neg_lowerMask (ε : n → ℤˣ) (o w : n → ℤ) (Z : Matrix n n ℂ) :
    diagChar w (NormedSpace.exp (-lowerMask ε o Z)) = 1 := by sorry

noncomputable def reducedExp (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (-lowerMask ε (-o) Z) * NormedSpace.exp Z * NormedSpace.exp (-lowerMask ε o Z)

lemma det_reducedExp : (reducedExp ε o Z).det = cexp Z.trace := by sorry

lemma norm_mul_sub_one_le {ρ σ : ℝ} (hX : ‖X - 1‖ ≤ ρ) (hY : ‖Y - 1‖ ≤ σ) :
    ‖X * Y - 1‖ ≤ ρ * σ + ρ + σ := by sorry

lemma flenstedJensen_reducedExp {ε : n → ℤˣ} {Z : Matrix n n ℂ} {h : ℕ} {l : HCParam ε}
    (hl : l.HasGap h) (hZ : ‖Z‖ ≤ 1 / 20) :
    l.flenstedJensen 1 (reducedExp ε l Z) = l.flenstedJensen 1 (NormedSpace.exp Z) := by sorry

lemma norm_apply_le (X : Matrix n n ℂ) (i j : n) : ‖X i j‖ ≤ ‖X‖ := by sorry

lemma norm_lie_coordProj_apply (X : Matrix n n ℂ) (i j : n) :
    ‖⁅coordProj p, X⁆ i j‖ = if p i ↔ p j then 0 else ‖X i j‖ := by sorry

lemma lie_coordProj_entryMask (r : n → n → Prop) [DecidableRel r] :
    ⁅coordProj p, entryMask r X⁆ = entryMask r ⁅coordProj p, X⁆ := by sorry

lemma norm_conj_sub_eq (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖k * P * kᴴ - P‖ = ‖⁅P, k⁆‖ := by sorry

lemma norm_lie_le_add {A P Q : Matrix n n ℂ} {δ : ℝ} (hA : ‖A‖ ≤ δ) :
    ‖⁅Q, A⁆‖ ≤ ‖⁅P, A⁆‖ + 2 * δ * ‖Q - P‖ := by sorry

lemma sum_norm_conj_coordProj_sub_le {k : Matrix n n ℂ} {p : n → Prop} [DecidablePred p]
    (hk : kᴴ * k = 1) :
    ∑ a : n, ‖(k * coordProj p * kᴴ - coordProj p) a a‖ ≤ ‖⁅coordProj p, k⁆‖ ^ 2 := by sorry

lemma norm_trace_conj_coordProj_mul_sub_le (ho : o.Injective) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ‖(k * coordProj p * kᴴ * (-lowerMask ε (-o) Z + Z + -lowerMask ε o Z)).trace -
        (coordProj p * Z).trace‖ ≤
      δ * ‖⁅coordProj p, k⁆‖ ^ 2 := by sorry

lemma norm_mul_proj_le {ρ : ℝ} (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖X * P‖ ≤ ρ := by sorry

lemma norm_cross_le (hP : IsStarProjection P) : ‖P * A * (1 - P)‖ ≤ ‖⁅P, A⁆‖ := by sorry

lemma norm_cross_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) :
    ‖Q * A * (1 - Q) - P * A * (1 - P)‖ ≤ 2 * δ * ‖Q - P‖ := by sorry

lemma norm_crossTrace_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ)
    (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ) (hQB : ‖⁅Q, B⁆‖ ≤ ζ) :
    ‖crossTrace Q A B - crossTrace P A B‖ ≤ 4 * δ * ‖Q - P‖ * ζ := by sorry

lemma norm_crossTraceSum_sub_le {A₁ A₂ A₃ : Matrix n n ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hA₁ : ‖A₁‖ ≤ δ) (hA₂ : ‖A₂‖ ≤ δ) (hA₃ : ‖A₃‖ ≤ δ)
    (hP₁ : ‖⁅P, A₁⁆‖ ≤ ζ) (hP₂ : ‖⁅P, A₂⁆‖ ≤ ζ) (hP₃ : ‖⁅P, A₃⁆‖ ≤ ζ)
    (hQ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hQ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hQ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖crossTraceSum Q A₁ A₂ A₃ - crossTraceSum P A₁ A₂ A₃‖ ≤ 18 * δ * ‖Q - P‖ * ζ := by sorry

lemma crossTrace_coordProj :
    crossTrace (coordProj p) A B =
      ∑ i : n, ∑ j : n, if p i ∧ ¬p j then A i j * B j i else 0 := by sorry

lemma norm_lie_coordProj_neg_lowerMask_le :
    ‖⁅coordProj p, -lowerMask ε o Z⁆‖ ≤ ‖⁅coordProj p, Z⁆‖ := by sorry

lemma apply_of_mem_unitaryLie (hZ : Z ∈ unitaryLie (signMatrix ε)) (i j : n) :
    Z i j = if ε i = ε j then -conj (Z j i) else conj (Z j i) := by sorry

lemma norm_lie_coordProj_sq_of_mem_unitaryLie {ε : n → ℤˣ} {Z : Matrix n n ℂ} {p : n → Prop}
    [DecidablePred p] (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    ‖⁅coordProj p, Z⁆‖ ^ 2 = 2 * ∑ i : n, ∑ j : n, if p i ∧ ¬p j then ‖Z j i‖ ^ 2 else 0 := by sorry

lemma crossTraceSum_coordProj_eq (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    crossTraceSum (coordProj p) (-lowerMask ε (-o) Z) Z (-lowerMask ε o Z) =
      (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) := by sorry

lemma principalMinor_conj_eq_det (hk : kᴴ * k = 1) :
    principalMinor (kᴴ * X * k) p = (1 + k * coordProj p * kᴴ * (X - 1)).det := by sorry

private lemma mul_sq_add_add_le_mul_sq_add_sq {x κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hζ_le : ζ ≤ x + κ) :
    δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2 ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) := by sorry

seal Finset.sum in

theorem exists_principalMinor_conj_reducedExp_eq_cexp (ho : o.Injective)
    (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) (hδ : δ ≤ 1 / 20) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ∃ r : ℂ, principalMinor (kᴴ * reducedExp ε o Z * k) p =
        cexp ((coordProj p * Z).trace + (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) + r) ∧
      ‖r‖ ≤ 10 ^ 5 * δ * (‖⁅coordProj p, Z⁆‖ ^ 2 + ‖⁅coordProj p, k⁆‖ ^ 2) := by sorry

end New.DiscreteSeries
