import Lib.CM.GoodReduction

open NumberField PeriodPair ComplexConjugate nonZeroDivisors

namespace New

lemma sumInvPow_four_of_mul_mem_iff {L L' : PeriodPair} {c y z : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) (hz : c * y - z ∈ L'.lattice) :
    L'.sumInvPow z 4 = L.sumInvPow y 4 / c ^ 4 := by sorry

namespace CMLattice

variable {d : ℕ} {C D : CMLattice d}

lemma six_mul_sumInvPow_t (C : CMLattice d) : 6 * C.sumInvPow C.t 4 = 2 := by sorry

variable [PrimeSevenModEight d]

lemma mul_t_sub_t_mem {c : ℂ} (h_mem : ∀ x : ℂ, c * x ∈ D.Λ ↔ x ∈ C.Λ) :
    c * C.t - D.t ∈ D.Λ := by sorry

lemma pow_four_eq_one_of_mul_mem_iff {c : ℂ} (hc : c ≠ 0)
    (h_mem : ∀ x : ℂ, c * x ∈ D.Λ ↔ x ∈ C.Λ) : c ^ 4 = 1 := by sorry

lemma IsInClass.exists_pow_four_eq_one_and_eq_scaledIdeal_mul {𝒞 : ClassGroup (𝓞 (QuadField d))}
    (hC : C.IsInClass 𝒞) (hD : D.IsInClass 𝒞) :
    ∃ c : ℂˣ, c ^ 4 = 1 ∧ C.latticeModule = QuadField.scaledIdeal d (c, 1) * D.latticeModule := by sorry

lemma finite_range_latticeModule :
    (Set.range fun C : CMLattice d ↦ C.latticeModule).Finite := by sorry

lemma area_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.area = D.area := by sorry

lemma theta_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.θ = D.θ := by sorry

variable (d) in

lemma exists_norm_twistedTranslate_theta_le :
    ∃ M : ℝ, ∀ (C : CMLattice d) (u : ℂ), ‖C.twistedTranslate 1 u C.θ 0‖ ≤ M := by sorry

end CMLattice

end New
