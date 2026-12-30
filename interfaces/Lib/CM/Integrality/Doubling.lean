import Lib.CM.Sigma.ThetaSections
import Lib.General.Algebra.IntegralPowerSeries

section Doubling

open Complex ComplexConjugate PeriodPair

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

lemma isIsogeny_two : C.IsIsogeny C.periodPair 2 4 := by sorry

lemma twistedTranslate_t_sigma_zero_ne_zero : C.twistedTranslate 1 C.t C.σ 0 ≠ 0 := by sorry

lemma sigma_add_t (z : ℂ) :
    C.σ (z + C.t) = exp (C.hermitianForm C.t z + C.hermitianForm C.t C.t / 2) *
      (C.twistedTranslate 1 C.t C.σ 0 * C.θ z) := by sorry

lemma theta_add_t (z : ℂ) :
    C.twistedTranslate 1 C.t C.σ 0 * C.θ (z + C.t) =
      -exp (C.hermitianForm C.t z + C.hermitianForm C.t C.t / 2) * C.σ z := by sorry

lemma twistedTranslate_t_sigma_zero_pow_four : C.twistedTranslate 1 C.t C.σ 0 ^ 4 = 1 := by sorry

lemma theta_two_mul (z : ℂ) : C.θ (2 * z) = C.θ z ^ 4 - C.σ z ^ 4 := by sorry

lemma sigma_two_mul_eq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ (2 * z) = deriv C.translatedX z * C.θ z ^ 4 := by sorry

lemma sigma_two_mul_sq (z : ℂ) :
    C.σ (2 * z) ^ 2 = C.θ z ^ 2 * C.σ z ^ 2 *
      (4 * C.θ z ^ 4 + C.a₁ ^ 2 * C.θ z ^ 2 * C.σ z ^ 2 + 4 * C.σ z ^ 4) := by sorry

end New.CMLattice

end Doubling

section DoublingForms

open IsLocalRing

namespace New

section Forms
variable {R S : Type*} [CommRing R] [CommRing S]

def doublingForms (c : R) (w : R × R) : R × R :=
  ((w.1 ^ 2 - w.2 ^ 2) ^ 2, w.1 * w.2 * (4 * w.1 ^ 2 + c ^ 2 * w.1 * w.2 + 4 * w.2 ^ 2))

lemma doublingForms_smul (c a : R) (w : R × R) :
    doublingForms c (a • w) = a ^ 4 • doublingForms c w := by sorry

lemma iterate_doublingForms_smul (c a : R) (w : R × R) (j : ℕ) :
    (doublingForms c)^[j] (a • w) = a ^ 4 ^ j • (doublingForms c)^[j] w := by sorry

lemma map_doublingForms (f : R →+* S) (c : R) (w : R × R) :
    Prod.map f f (doublingForms c w) = doublingForms (f c) (Prod.map f f w) := by sorry

lemma map_iterate_doublingForms (f : R →+* S) (c : R) (w : R × R) (j : ℕ) :
    Prod.map f f ((doublingForms c)^[j] w) = (doublingForms (f c))^[j] (Prod.map f f w) := by sorry

lemma eq_zero_of_doublingForms_eq_zero {k : Type*} [Field k] {c : k} (hc : c ^ 4 - 64 ≠ 0)
    {w : k × k} (h : doublingForms c w = 0) : w = 0 := by sorry

lemma exists_eq_smul_of_det_eq_zero {k : Type*} [Field k] {w w' : k × k} (hw' : w' ≠ 0)
    (h_det : w.1 * w'.2 - w.2 * w'.1 = 0) : ∃ a : k, w = a • w' := by sorry

end Forms

variable {p : ℕ} [Fact p.Prime]

lemma norm_coe_valRingCp_le_one (a : valRingCp p) : ‖(a : ℂ_[p])‖ ≤ 1 := by sorry

lemma residue_eq_zero_iff_norm_lt_one {a : valRingCp p} :
    residue (valRingCp p) a = 0 ↔ ‖(a : ℂ_[p])‖ < 1 := by sorry

lemma map_residue_eq_zero_iff {v : valRingCp p × valRingCp p} :
    Prod.map (residue (valRingCp p)) (residue (valRingCp p)) v = 0 ↔
      ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ < 1 := by sorry

lemma exists_eq_map_subtype {w : ℂ_[p] × ℂ_[p]} (hw_le : ‖w‖ ≤ 1) :
    ∃ v : valRingCp p × valRingCp p, w = Prod.map (valRingCp p).subtype (valRingCp p).subtype v := by sorry

lemma norm_map_subtype_le_one (v : valRingCp p × valRingCp p) :
    ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ ≤ 1 := by sorry

lemma norm_map_subtype_eq_one_iff_map_residue_ne_zero {v : valRingCp p × valRingCp p} :
    ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ = 1 ↔
      Prod.map (residue (valRingCp p)) (residue (valRingCp p)) v ≠ 0 := by sorry

lemma norm_doublingForms_eq_one {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (h_disc : ‖c ^ 4 - 64‖ = 1)
    {w : ℂ_[p] × ℂ_[p]} (hw : ‖w‖ = 1) : ‖doublingForms c w‖ = 1 := by sorry

lemma norm_doublingForms {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (h_disc : ‖c ^ 4 - 64‖ = 1)
    (w : ℂ_[p] × ℂ_[p]) : ‖doublingForms c w‖ = ‖w‖ ^ 4 := by sorry

lemma norm_det_eq_one_of_iterate_doublingForms {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) {w w' : ℂ_[p] × ℂ_[p]}
    (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) {j : ℕ} (h_norm : ‖(doublingForms c)^[j] w‖ = 1)
    (h_fst : ((doublingForms c)^[j] w).1 = 0) (h_snd : ((doublingForms c)^[j] w').2 = 0) :
    ‖w.1 * w'.2 - w.2 * w'.1‖ = 1 := by sorry

end New

end DoublingForms
