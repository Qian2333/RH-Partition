import Lib.CM.FormalGroup.IntegralParameter

open PowerSeries

namespace New

lemma norm_coeff_le_one_of_norm_eval_le_one {p : ℕ} [Fact p.Prime] {x : ℕ → ℂ_[p]}
    (hx : ∀ i : ℕ, ‖x i‖ ≤ 1) (h_sub : ∀ i j : ℕ, i ≠ j → ‖x i - x j‖ = 1) {P : Polynomial ℂ_[p]}
    (hP : ∀ i : ℕ, ‖P.eval (x i)‖ ≤ 1) (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by sorry

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {f : ℂ → ℂ} {m : ℕ}

lemma translatedY_sub_translatedY_neg (z : ℂ) :
    C.translatedY z - C.translatedY (-z) = deriv C.translatedX z := by sorry

lemma exists_eq_theta_pow_mul_eval (hf : f ∈ C.sections m) :
    ∃ P₀ P₁ : Polynomial ℂ, (∀ i : ℕ, P₀.coeff i ≠ 0 → 2 * i ≤ m) ∧
      (∀ i : ℕ, P₁.coeff i ≠ 0 → 2 * i + 3 ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
        (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z)) := by sorry

lemma exists_translatedX_eq (c : ℂ) : ∃ z : ℂ, z + C.t ∉ C.Λ ∧ C.translatedX z = c := by sorry

lemma eq_zero_of_even_of_eq_theta_pow_mul_eval {P₀ P₁ : Polynomial ℂ} (hf_even : f.Even)
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
      (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z))) : P₁ = 0 := by sorry

lemma exists_eq_theta_pow_mul_eval_of_even (hf : f ∈ C.sections m) (hf_even : f.Even) :
    ∃ P : Polynomial ℂ, (∀ i : ℕ, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * P.eval (C.translatedX z) := by sorry

lemma monomialDeg_sub_sub {i e : ℕ} (h_le : 2 * i + 3 * e ≤ m) :
    monomialDeg (m - 2 * i - 3 * e, i, e) = m := by sorry

lemma eq_of_mem_sections_of_eq_off_translate (hf : f ∈ C.sections m) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = g z) : f = g := by sorry

lemma theta_pow_mul_eval_eq_sum {P : Polynomial ℂ} {e : ℕ}
    (hP : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.θ z ^ m * (C.translatedY z ^ e * P.eval (C.translatedX z)) =
      ∑ i ∈ P.support, P.coeff i * C.monomialSection (m - 2 * i - 3 * e, i, e) z := by sorry

lemma theta_pow_mul_eval_eq_sum_range {P : Polynomial ℂ} (hP : 2 * P.natDegree ≤ m) {z : ℂ}
    (hz : z + C.t ∉ C.Λ) :
    C.θ z ^ m * P.eval (C.translatedX z) =
      ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i * C.monomialSection (m - 2 * i, i, 0) z := by sorry

lemma exists_mem_span_monomialSection_eq_theta_pow_mul_eval {P : Polynomial ℂ} {e : ℕ} (he : e ≤ 1)
    (h_deg : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) (h_int : ∀ i : ℕ, ‖ιₚ (P.coeff i)‖ ≤ 1) :
    ∃ g ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' spanningExponents m),
      Differentiable ℂ g ∧ ∀ z : ℂ, z + C.t ∉ C.Λ →
        g z = C.θ z ^ m * (C.translatedY z ^ e * P.eval (C.translatedX z)) := by sorry

lemma taylorVia_eq_of_eq_theta_pow_mul_eval {P : Polynomial ℂ}
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * P.eval (C.translatedX z)) :
    taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * (P.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by sorry

lemma torsionValue_theta_neg (u : ℂ) : C.torsionValue 1 C.θ (-u) = C.torsionValue 1 C.θ u := by sorry

variable {C} in

lemma HasIntegralValues.norm_le_one_of_eq_theta_pow_mul (h_int : C.HasIntegralValues m f)
    {u c : ℂ} (hu : C.IsTorsion u) (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1)
    (h_eq : f u = C.θ u ^ m * c) : ‖ιₚ c‖ ≤ 1 := by sorry

lemma squarePair_snd {u : ℂ} (hu : u + C.t ∉ C.Λ) :
    (C.squarePair u).2 = (C.squarePair u).1 * ιₚ (C.translatedX u) := by sorry

noncomputable def halvingPoint (i : ℕ) : ℂ := C.t / 2 ^ i

lemma two_pow_mul_halvingPoint (i : ℕ) : 2 ^ i * C.halvingPoint i = C.t := by sorry

lemma two_mul_halvingPoint_succ (i : ℕ) : 2 * C.halvingPoint (i + 1) = C.halvingPoint i := by sorry

lemma two_pow_mul_two_t_mem (i : ℕ) : 2 ^ i * (C.t + C.t) ∈ C.Λ := by sorry

lemma two_pow_mul_halvingPoint_mem {i j : ℕ} (hij : i < j) : 2 ^ j * C.halvingPoint i ∈ C.Λ := by sorry

lemma isTorsion_halvingPoint (i : ℕ) : C.IsTorsion (C.halvingPoint i) := by sorry

variable [PrimeSevenModEight d]

lemma eq_one_of_sq_mul_eq_one {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hb : b ≤ 1)
    (h_eq : a ^ 2 * b = 1) : a = 1 := by sorry

lemma norm_det_squarePair_halvingPoint {j : ℕ} {v : ℂ} (hv : 2 ^ j * v ∈ C.Λ) :
    ‖(C.squarePair (C.halvingPoint j)).1 * (C.squarePair v).2 -
      (C.squarePair (C.halvingPoint j)).2 * (C.squarePair v).1‖ = 1 := by sorry

lemma norm_torsionValue_theta_halvingPoint (i : ℕ) :
    ‖ιₚ (C.torsionValue 1 C.θ (C.halvingPoint (i + 1)))‖ = 1 := by sorry

lemma norm_torsionValue_sigma_halvingPoint (i : ℕ) :
    ‖ιₚ (C.torsionValue 1 C.σ (C.halvingPoint i))‖ = 1 := by sorry

omit [PrimeSevenModEight d] in

lemma add_t_notMem_of_norm_eq_one {u : ℂ} (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) :
    u + C.t ∉ C.Λ := by sorry

lemma norm_translatedX_le_one {u : ℂ} (hu : C.IsTorsion u)
    (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) : ‖ιₚ (C.translatedX u)‖ ≤ 1 := by sorry

lemma norm_translatedY_le_one {u : ℂ} (hu : C.IsTorsion u)
    (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) : ‖ιₚ (C.translatedY u)‖ ≤ 1 := by sorry

lemma norm_translatedX_halvingPoint_sub {i j : ℕ} (hij : i ≠ j) :
    ‖ιₚ (C.translatedX (C.halvingPoint (i + 1))) -
      ιₚ (C.translatedX (C.halvingPoint (j + 1)))‖ = 1 := by sorry

lemma norm_deriv_translatedX_halvingPoint (i : ℕ) :
    ‖ιₚ (deriv C.translatedX (C.halvingPoint (i + 1)))‖ = 1 := by sorry

lemma norm_coeff_le_one_of_norm_eval_halvingPoint_le_one {P : Polynomial ℂ}
    (hP : ∀ i : ℕ, ‖ιₚ (P.eval (C.translatedX (C.halvingPoint (i + 1))))‖ ≤ 1) (n : ℕ) :
    ‖ιₚ (P.coeff n)‖ ≤ 1 := by sorry

lemma norm_coeff_le_one_of_hasIntegralValues {P₀ P₁ : Polynomial ℂ}
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
      (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z)))
    (h_int : C.HasIntegralValues m f) :
    (∀ n : ℕ, ‖ιₚ (P₀.coeff n)‖ ≤ 1) ∧ ∀ n : ℕ, ‖ιₚ (P₁.coeff n)‖ ≤ 1 := by sorry

lemma mem_span_monomialSection {f : ℂ → ℂ} {m : ℕ} (hf : f ∈ C.sections m)
    (h_int : C.HasIntegralValues m f) :
    f ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' spanningExponents m) := by sorry

structure IsIntegralEvenExpansion (m : ℕ) (f : ℂ → ℂ) (R : Polynomial ℂ) : Prop where

  norm_coeff_le_one : ∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1

  two_mul_natDegree_le : 2 * R.natDegree ≤ m

  eq_sum : ∀ z : ℂ, f z = ∑ i ∈ Finset.range (m / 2 + 1),
    R.coeff i * C.monomialSection (m - 2 * i, i, 0) z

  taylorVia_eq :
    taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)

lemma exists_polynomial_of_even {f : ℂ → ℂ} {m : ℕ} (hf : f ∈ C.sections m)
    (h_int : C.HasIntegralValues m f) (hf_even : f.Even) :
    ∃ R : Polynomial ℂ, C.IsIntegralEvenExpansion m f R := by sorry

lemma exists_taylorVia_eq_theta_pow_mul_of_mem_span {s : Set (ℕ × ℕ × ℕ)}
    (h_deg : ∀ x ∈ s, monomialDeg x = m)
    (hf : f ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' s)) :
    AnalyticAt ℂ f 0 ∧ ∃ u ∈ C.integralSeriesRing, taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * u := by sorry

lemma exists_taylorVia_eq_theta_pow_mul (hf : f ∈ C.sections m) (h_int : C.HasIntegralValues m f) :
    ∃ u ∈ C.integralSeriesRing, taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * u := by sorry

end CMLattice

end New
