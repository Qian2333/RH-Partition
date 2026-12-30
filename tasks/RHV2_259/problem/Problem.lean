import Lib.CM.Integrality.IntegralSections

open PowerSeries ComplexConjugate

namespace New.CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]

lemma exists_rescale_eq_theta_pow_mul {C' : CMLattice d} {a : ℂ} {N n : ℕ} {G : ℂ → ℂ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (hG_mem : G ∈ C'.sections n)
    (hG_int : C'.HasIntegralValues (p := p) n G) :
    ∃ u ∈ C.integralSeriesRing, (taylorVia ιₚ G).rescale (ιₚ a) = (taylorVia ιₚ C.θ ^ N) ^ n *
      u := by sorry

lemma exists_rescale_theta_eq_theta_pow_mul {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) :
    ∃ v ∈ C.integralSeriesRing, (taylorVia ιₚ C'.θ).rescale (ιₚ a) = taylorVia ιₚ C.θ ^ N * v := by sorry

lemma rescale_translatedY_mem_integralSeriesRing {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) :
    (taylorVia ιₚ C'.translatedY).rescale (ιₚ a) ∈ C.integralSeriesRing := by sorry

lemma rescale_translatedY_mem_and_rescale_theta_eq {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) :
    (taylorVia ιₚ C'.translatedY).rescale (ιₚ a) ∈ C.integralSeriesRing ∧
      ∃ v ∈ C.integralSeriesRing, (taylorVia ιₚ C'.θ).rescale (ιₚ a) = taylorVia ιₚ C.θ ^ N * v := by sorry

lemma norm_le_one_of_mapsTo_lattice {C' : CMLattice d} {a : ℂ} (h_maps : ∀ x ∈ C.Λ, a * x ∈ C'.Λ) :
    ‖ιₚ a‖ ≤ 1 := by sorry

lemma exists_rescale_twistedTranslate_eq_theta_pow_mul {δ v : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C.periodPair (conj δ) N) (hδ₀ : δ ≠ 0) (hv : δ * v ∈ C.Λ) :
    ∃ R ∈ C.integralSeriesRing, (taylorVia ιₚ (C.twistedTranslate 1 v C.θ)).rescale (ιₚ (conj δ)) =
      taylorVia ιₚ C.θ ^ N * R := by sorry

end New.CMLattice
