import Lib.Cohomology.Etale.Basic

lemma New.pderiv_comm {σ A : Type*} [CommRing A] (a b : σ) (p : MvPolynomial σ A) :
    (p.pderiv b).pderiv a = (p.pderiv a).pderiv b := by sorry

section PolynomialSpan

open MvPolynomial Set

lemma New.mem_rename_range_mul {ι κ κ' : Type*} (p : κ → ι) (q : κ' → ι)
    (h_cover : ∀ i : ι, i ∈ range p ∪ range q) (P : MvPolynomial ι ℂ) :
    P ∈ (rename p).range.toSubmodule * (rename (R := ℂ) q).range.toSubmodule := by sorry

end PolynomialSpan

section ZerosCostDegree

open MvPolynomial Finset Finsupp Submodule Ideal

lemma New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι]
    {w : ι → K} {d : ℕ} {p : MvPolynomial ι K} (hp : p ∈ vanishingIdeal K {w} ^ d) {γ : ι →₀ ℕ}
    (hγ : γ.degree < d) : (bind₁ (X + C ∘ w) p).coeff γ = 0 := by sorry

lemma New.bind₁_monomial_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι] {w : ι → K}
    {φ : ι → MvPolynomial ι K} (hφ : ∀ u : ι, eval w (φ u) = 0) {d : ℕ} {γ : ι →₀ ℕ}
    (hγ : d ≤ γ.degree) : bind₁ φ (monomial γ 1) ∈ vanishingIdeal K {w} ^ d := by sorry

lemma New.exists_forall_coeff_translate_eq {K ι S : Type} [Field K] [Fintype ι] [Fintype S]
    {z : S → ι → K} (hz_inj : z.Injective) {d : ℕ} {Γ : Finset (ι →₀ ℕ)}
    (hΓ : ∀ γ ∈ Γ, γ.degree < d) (y : S × Γ → K) :
    ∃ p : MvPolynomial ι K, ∀ (t : S) (γ : Γ), (bind₁ (X + C ∘ z t) p).coeff γ = y (t, γ) := by sorry

lemma New.mem_of_forall_monomial_mem {K ι : Type} [Field K] {N : Submodule K (MvPolynomial ι K)}
    {p : MvPolynomial ι K} (h_monomial : ∀ α ∈ p.support, monomial α 1 ∈ N) : p ∈ N := by sorry

lemma New.wellFounded_lt_of_monotone_finsupp {ι : Type} [Fintype ι] {c : (ι →₀ ℕ) → ℝ}
    (hc : Monotone c) : WellFounded fun α β : ι →₀ ℕ ↦ c α < c β := by sorry

lemma New.monomial_mul_bind₁_mem_of_weight_le {K ι : Type} [Field K] [Fintype ι] {κ : ι → ℕ}
    (hκ : ∀ u : ι, 0 < κ u) {g : ι → MvPolynomial ι K}
    (hg : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    {N : Submodule K (MvPolynomial ι K)} {r : ℝ}
    (hN : ∀ α γ : ι →₀ ℕ, (∀ u : ι, α u < κ u) →
      γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r →
      monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N)
    (α γ : ι →₀ ℕ) (h_le : γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r) :
    monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N := by sorry

theorem New.exists_le_weight_of_mem_vanishingIdeal_pow {K ι S : Type} [Field K] [Fintype ι]
    [Fintype S] (κ : ι → ℕ) (hκ : ∀ u : ι, 0 < κ u) (z : S → ι → K) (hz_inj : z.Injective)
    (h_card : ∏ u : ι, κ u ≤ Fintype.card S) (g : ι → MvPolynomial ι K)
    (hg_cost : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ (u : ι) (t : S), eval (z t) (g u) = z t u ^ κ u)
    (d : ℕ) (f : MvPolynomial ι K) (hf_ne : f ≠ 0) (hf : ∀ t : S, f ∈ vanishingIdeal K {z t} ^ d) :
    ∃ α ∈ f.support, (d : ℝ) ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α := by sorry

end ZerosCostDegree

section Homogenization

open MvPolynomial

lemma New.exists_isHomogeneous_sub_one_dvd_sub {ι R : Type*} {N : ℕ} [CommRing R]
    {F : MvPolynomial ι R} (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R)
    (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧ F - 1 ∣ G - P := by sorry

lemma New.exists_homogenization {ι R : Type*} {N : ℕ} [CommRing R] {F : MvPolynomial ι R}
    (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R) (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] (φ : MvPolynomial ι R →ₐ[R] A),
        φ F = 1 → φ G = φ P := by sorry

end Homogenization

section Nullstellensatz

open Algebra Ideal Quotient

lemma New.nullstellensatz_exists_le_ker {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [FiniteType k A] {J : Ideal A} (hJ : J ≠ ⊤) :
    ∃ φ : A →ₐ[k] k, J ≤ RingHom.ker φ := by sorry

end Nullstellensatz

section TangentNakayama

open DualNumber Module RingHom Algebra FinitePresentation Ideal Quotient TrivSqZeroExt

lemma New.exists_mem_colon_of_tangent {V S k : Type*} [CommRing V] [CommRing S] [Algebra V S]
    [FiniteType V S] [Field k] [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}
    (ho : (ofId V k).comp x = o) {I : Ideal S} (hI : I ≤ ker x)
    (h_tan : ∀ w : S →ₐ[V] k[ε], (∀ s : S, (w s).fst = o s) → I ≤ ker w → ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (ker x), o b ≠ 0 := by sorry

end TangentNakayama

section MultivariateHensel

open IsLocalization.Away IsLocalRing MvPolynomial Algebra Localization PreSubmersivePresentation

lemma New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel {A : Type*} [CommRing A]
    [IsAbsIntegrallyClosedLocal A] {ι : Type} [Fintype ι] {p : ι → MvPolynomial ι A}
    (hp : ∀ (i : ι) (m : ι →₀ ℕ), (p i).coeff m ∈ maximalIdeal A) :
    ∃ x : ι → A, ∀ i : ι, x i = aeval x (p i) := by sorry

end MultivariateHensel
