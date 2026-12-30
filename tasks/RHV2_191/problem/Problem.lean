import Lib.CM.GoodReduction

namespace New

open PowerSeries CMLattice PeriodPair Submodule

variable {d d' : ℕ}

noncomputable def thetaQuotient (C : CMLattice d) (σ : ℂ ≃+* ℂ) (C' : CMLattice d') : ℂ⟦X⟧ :=
  taylorAtZero C'.θ * (taylorVia σ C.θ)⁻¹

variable {C : CMLattice d} (σ : ℂ ≃+* ℂ) {C' : CMLattice d'}

lemma map_taylorAtZero_translatedX_and_translatedY (ha₁ : C'.a₁ = σ C.a₁) :
    (taylorAtZero C.translatedX).map ↑σ = taylorAtZero C'.translatedX ∧
    (taylorAtZero C.translatedY).map ↑σ = taylorAtZero C'.translatedY := by sorry

lemma taylorAtZero_monomialSection (ha₁ : C'.a₁ = σ C.a₁) (j : ℕ × ℕ × ℕ) :
    taylorAtZero (C'.monomialSection j) =
      thetaQuotient C σ C' ^ monomialDeg j * taylorVia σ (C.monomialSection j) := by sorry

lemma exists_conjugate_factor_of_mem {z : ℂ} (hz : z + C'.t ∈ C'.Λ) :
    ∃ μ ≠ (0 : ℂ),
      C'.θ z = μ * σ (C.θ C.t) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ C.t ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube C.t) := by sorry

lemma exists_conjugate_point_of_notMem (ha₁ : C'.a₁ = σ C.a₁) {z : ℂ} (hz : z + C'.t ∉ C'.Λ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      C'.θ z = μ * σ (C.θ u) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ u ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube u) := by sorry

lemma exists_conjugate_point (ha₁ : C'.a₁ = σ C.a₁) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      (C'.θ z = 0 → u = C.t) ∧
      C'.θ z = μ * σ (C.θ u) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ u ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube u) := by sorry

lemma exists_conjugate_section (ha₁ : C'.a₁ = σ C.a₁) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      (C'.θ z = 0 → u = C.t) ∧
      ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ C.sections m → ∃ g ∈ C'.sections m,
        taylorAtZero g = thetaQuotient C σ C' ^ m * taylorVia σ f ∧ g z = μ ^ m * σ (f u) := by sorry

end New

section ConjugateCurve

namespace New

open CMLattice PowerSeries

variable {d d' : ℕ} {C D : CMLattice d} {a : ℂ} [PrimeSevenModEight d] (σ : Gal(ℂ/QuadField d))

lemma exists_conj_isogeny_sections {C' D' : CMLattice d'} {N : ℕ} (hC : C'.a₁ = σ C.a₁)
    (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) :
    ∃ A ∈ C'.sections (2 * N), ∃ B ∈ C'.sections N,
      A 0 = 0 ∧
      B 0 = 1 ∧
      (A C'.t = 0 → a * C.t ∈ D.Λ) ∧
      taylorAtZero B = thetaQuotient C σ C' ^ N * taylorVia σ (fun z : ℂ ↦ D.θ (a * z)) ∧
      ∀ z : ℂ, A z * D'.θ (σ a * z) ^ 2 = D'.σ (σ a * z) ^ 2 * B z ^ 2 := by sorry

lemma conj_isogeny_mul_mem_lattice {C' D' : CMLattice d'} {N : ℕ} (hC : C'.a₁ = σ C.a₁)
    (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) {l : ℂ} (hl : l ∈ C'.Λ) :
    σ a * l ∈ D'.Λ := by sorry

lemma mul_t_mem_of_conj_isogeny_mul_t_mem {C' D' : CMLattice d'} {N : ℕ}
    (hC : C'.a₁ = σ C.a₁) (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N)
    (ht : σ a * C'.t ∈ D'.Λ) :
    a * C.t ∈ D.Λ := by sorry

omit [PrimeSevenModEight d] in

@[simp, grind]
lemma map_eq_self_of_mem_quadInt (ha : a ∈ quadInt d) : σ a = a := by sorry

namespace CMLattice

variable (C)

lemma exists_galConjugate_of_g₂_g₃ (L : PeriodPair) (hg₂ : L.g₂ = σ C.g₂) (hg₃ : L.g₃ = σ C.g₃) :
    ∃ C' : CMLattice d, C'.periodPair = L ∧ C'.a₁ = σ C.a₁ := by sorry

lemma exists_galConjugate : ∃ C' : CMLattice d, C'.a₁ = σ C.a₁ := by sorry

noncomputable def galConjugate : CMLattice d := (C.exists_galConjugate σ).choose

lemma galConjugate_a₁ : (C.galConjugate σ).a₁ = σ C.a₁ := by sorry

end CMLattice

omit [PrimeSevenModEight d] in

lemma CMLattice.exists_eq_const_mul_twistedTranslate_theta (C : CMLattice d) {e m : ℕ}
    (E : CMLattice e) {f : ℂ → ℂ} {u a : ℂ} (ha : a ≠ 0)
    (hg : (fun z : ℂ ↦ E.twistedTranslate 1 u E.θ (a * z)) ∈ C.sections m) (hf : f ∈ C.sections m)
    (h_zero : ∀ z : ℂ, E.twistedTranslate 1 u E.θ (a * z) = 0 → f z = 0) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c * E.twistedTranslate 1 u E.θ (a * z) := by sorry

lemma rescale_thetaQuotient_of_conj_isogeny [PrimeSevenModEight d'] {C' D' : CMLattice d'} {N : ℕ}
    (hC : C'.a₁ = σ C.a₁) (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) (ha₀ : a ≠ 0)
    (h_isog : C'.IsIsogeny D'.periodPair (σ a) N) :
    rescale (σ a) (thetaQuotient D σ D') = thetaQuotient C σ C' ^ N := by sorry

lemma one_lt_norm_quadGen : 1 < ‖quadGen d‖ := by sorry

namespace CMLattice

lemma thetaQuotient_eq_one (hD : D.a₁ = σ C.a₁) : thetaQuotient C σ D = 1 := by sorry

lemma taylorAtZero_monomialSection_eq_taylorVia {C D : CMLattice d} (hD : D.a₁ = σ C.a₁)
    (j : ℕ × ℕ × ℕ) : taylorAtZero (D.monomialSection j) = taylorVia σ (C.monomialSection j) := by sorry

lemma taylorAtZero_theta_eq_taylorVia (hD : D.a₁ = σ C.a₁) :
    taylorAtZero D.θ = taylorVia σ C.θ := by sorry

variable (C D)

section

omit [PrimeSevenModEight d]

lemma twistedTranslate_add_self_apply_neg (u : ℂ) :
    C.twistedTranslate 1 (u + u) C.θ (-u) = C.θ u := by sorry

lemma twistedTranslate_add_self_apply_zero {u : ℂ} (hu : C.θ u = 0) :
    C.twistedTranslate 1 (u + u) C.θ 0 = -1 := by sorry

lemma twistedTranslate_theta_add_two_mul (C : CMLattice d) {u l : ℂ} {N : ℕ}
    (hu : (N : ℂ) * u ∈ C.Λ) (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 (u + 2 * N * l) C.θ = C.twistedTranslate 1 u C.θ := by sorry

end

lemma twistedTranslate_theta_eq_of_isIntegral (C : CMLattice d) {Ω : ℂ} {e m : ℕ}
    {s s' : QuadField d} (he : e ≠ 0) (hm : m ≠ 0) (hΩ : Ω * e ∈ C.Λ) (hs : (m : ℂ) * (s * Ω) ∈ C.Λ)
    (h_int : IsIntegral ℤ ((s' - s) / ((2 * m * e : ℕ) : QuadField d))) :
    C.twistedTranslate 1 (s' * Ω) C.θ = C.twistedTranslate 1 (s * Ω) C.θ := by sorry

lemma twistedTranslate_theta_comp_intCast_mul_mem (C : CMLattice d) {n : ℤ} {s v : ℂ}
    (hs : n * s ∈ quadInt d) (hv : v ∈ C.Λ) :
    (fun z : ℂ ↦ C.twistedTranslate 1 (s * v) C.θ (n * z)) ∈ C.sections (1 * (n * n).natAbs) := by sorry

lemma exists_forall_apply_mul_eq_pow_mul {C D : CMLattice d} {a u u' μ : ℂ} (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u')) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ D.sections m → taylorAtZero g = taylorVia σ f →
      Differentiable ℂ g → g (a * u) = μ ^ (m * N) * σ (f (a * u')) := by sorry

lemma apply_mul_eq_zero_iff_of_transport {C D : CMLattice d} {a u u' μ : ℂ} {m : ℕ} {f g : ℂ → ℂ}
    (hμ : μ ≠ 0) (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u'))
    (hf : f ∈ D.sections m) (hfg : taylorAtZero g = taylorVia σ f) (hg : Differentiable ℂ g) :
    g (a * u) = 0 ↔ f (a * u') = 0 := by sorry

lemma exists_quadInt_of_twistedTranslate_theta_eq_zero (C : CMLattice d) {n : ℤ} {s w z : ℂ}
    (hn : n ≠ 0) (hΛ : ∀ {l : ℂ}, l ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, 2 * n ^ 2 * w * a = l)
    (hz : C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z) = 0) :
    ∃ b ∈ quadInt d, z = (b - (n * s + n * s)) * w := by sorry

lemma eq_one_of_taylorVia_twistedTranslate_theta {C D : CMLattice d} {n : ℤ} {s w w' c μ : ℂ}
    (hμ : μ ≠ 0) (hs : n * s ∈ quadInt d) (hv : 2 * n ^ 2 * w' ∈ D.Λ)
    (hθ : taylorAtZero C.θ = taylorVia σ D.θ)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g w = μ ^ m * σ (f w'))
    (hg : (fun z : ℂ ↦ c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) ∈
      C.sections (1 * (n * n).natAbs))
    (hg_ser : taylorAtZero (fun z : ℂ ↦
        c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) =
      taylorVia σ (fun z : ℂ ↦ D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (n * z))) :
    c = 1 := by sorry

lemma exists_taylorVia_twistedTranslate_theta (hD : D.a₁ = σ C.a₁) (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z) (S : Finset (QuadField d)) :
    ∃ v ∈ D.latticeModule, ∀ s ∈ S, taylorVia σ (C.twistedTranslate 1 (s * Ω) C.θ) =
      taylorAtZero (D.twistedTranslate 1 (s * v) D.θ) := by sorry

end CMLattice

end New

end ConjugateCurve
