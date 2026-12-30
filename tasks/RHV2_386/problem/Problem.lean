import Lib.CM.FormalGroup.InseparableDegree
import Lib.CM.Integrality.LogTheta

open PowerSeries IsLocalRing

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]

lemma mem_normPairClosure_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by sorry

lemma not_isUnit_piPrimeInt : ¬IsUnit (piPrimeInt d : valRingCp p) := by sorry

lemma norm_eq_rpow_neg_varpiValuation_of_pow_eq {ϖ : ℂ_[p]} {u : valRingCp p} (hu : IsUnit u)
    (hϖ : ϖ ^ (primeNorm d p - 1) = (piPrimeInt d * u : valRingCp p)) :
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) := by sorry

namespace CMLattice
variable (C : CMLattice d)

lemma rescale_translatedY_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    rescale ζ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by sorry

lemma expSubst_rescale_sub_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    expSubst (ζ⁻¹ ^ (p + 1) • rescale ζ C.negLogTheta - C.negLogTheta) ∈ C.integralSeriesRing := by sorry

noncomputable def formalParam : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) 1 (taylorVia ιₚ C.translatedY)

lemma isSeriesGenerator_formalParam :
    IsSeriesGenerator C.integralSeriesRing (C.formalParam : ℂ_[p]⟦X⟧) := by sorry

lemma constantCoeff_formalParam : constantCoeff (C.formalParam : ℂ_[p]⟦X⟧) = 0 := by sorry

lemma coeff_one_formalParam : coeff 1 (C.formalParam : ℂ_[p]⟦X⟧) = 1 := by sorry

lemma mem_integralSeriesRing_iff_exists_subst_formalParam {f : ℂ_[p]⟦X⟧} :
    f ∈ C.integralSeriesRing ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst C.formalParam (seriesToCp g) := by sorry

lemma congruencePart_subst_formalParam (r : ℕ) (f : ℂ_[p]⟦X⟧) :
    congruencePart (primeNorm d p - 1) r (f.subst C.formalParam) =
      (congruencePart (primeNorm d p - 1) r f).subst C.formalParam := by sorry

lemma isUnit_coeff_primeNorm_of_rescale_formalParam_eq {g : (valRingCp p)⟦X⟧}
    (hg : rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g))
    (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1))
    (hg₁ : coeff 1 g = piPrimeInt d) : IsUnit (coeff (primeNorm d p) g) := by sorry

lemma exists_rescale_piPrime_formalParam_eq : ∃ g : (valRingCp p)⟦X⟧,
    rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g) ∧
    (∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1)) ∧
    coeff 1 g = piPrimeInt d ∧
    IsUnit (coeff (primeNorm d p) g) := by sorry

open scoped Classical in

lemma exists_scaled_formalParam : ∃ (ϖ : ℂ_[p]) (Y : (valRingCp p)⟦X⟧),
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) ∧
    rescale ϖ C.formalParam = ϖ • seriesToCp Y ∧
    PowerSeries.C (piPrimeInt d) ∣ Y - Y ^ primeNorm d p - X ∧
    ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0 := by sorry

lemma rescale_mem_range_seriesToCp {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ (p : ℝ) ^ (-varpiValuation d p))
    {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) : rescale ϖ g ∈ seriesToCp.range := by sorry

lemma norm_coeff_le_one_of_lt {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) {n : ℕ}
    (hn : n < primeNorm d p) : ‖coeff n g‖ ≤ 1 := by sorry

end CMLattice

end New
