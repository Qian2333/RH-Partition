import Lib.CM.GoodReduction
import Lib.CM.Integrality.Doubling

namespace New.CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

lemma mem_valRingCp_iff_norm_le_one {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := by sorry

lemma norm_le_one_of_sq_add_mul_eq {g u v : ℂ_[p]} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hg : g ^ 2 + u * g = v) : ‖g‖ ≤ 1 := by sorry

lemma norm_a₁_le_one [PadicPlace p] : ‖ιₚ C.a₁‖ ≤ 1 := by sorry

end New.CMLattice

section TorsionValues

open Complex ComplexConjugate
open scoped Real

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

def IsTorsion (u : ℂ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ n * u ∈ C.Λ

noncomputable def torsionValue (n : ℕ) (G : ℂ → ℂ) (u : ℂ) : ℂ := C.twistedTranslate n u G 0

lemma IsTorsion.of_mem {C : CMLattice d} {u : ℂ} (hu : u ∈ C.Λ) : C.IsTorsion u := by sorry

lemma IsTorsion.natCast_mul {C : CMLattice d} {u : ℂ} (hu : C.IsTorsion u) (k : ℕ) :
    C.IsTorsion (k * u) := by sorry

lemma IsTorsion.neg {C : CMLattice d} {u : ℂ} (hu : C.IsTorsion u) : C.IsTorsion (-u) := by sorry

lemma IsTorsion.add {C : CMLattice d} {u v : ℂ} (hu : C.IsTorsion u) (hv : C.IsTorsion v) :
    C.IsTorsion (u + v) := by sorry

lemma IsTorsion.mul_of_isogeny {C C' : CMLattice d} {a u : ℂ} {N : ℕ}
    (h : C.IsIsogeny C'.periodPair a N) (hu : C.IsTorsion u) : C'.IsTorsion (a * u) := by sorry

lemma torsionValue_eq (n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.torsionValue n G u = G u * exp (-(π * ‖u‖ ^ 2 / (2 * C.area))) ^ n := by sorry

lemma torsionValue_mul (m n : ℕ) (F G : ℂ → ℂ) (u : ℂ) :
    C.torsionValue (m + n) (F * G) u = C.torsionValue m F u * C.torsionValue n G u := by sorry

lemma torsionValue_pow (k n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.torsionValue (k * n) (G ^ k) u = C.torsionValue n G u ^ k := by sorry

lemma torsionValue_eq_mul_theta_pow {n : ℕ} {G : ℂ → ℂ} {u c : ℂ} (h : G u = C.θ u ^ n * c) :
    C.torsionValue n G u = C.torsionValue 1 C.θ u ^ n * c := by sorry

lemma torsionValue_comp_isogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h : C.IsIsogeny C'.periodPair a N) (n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.torsionValue (n * N) (fun z : ℂ ↦ G (a * z)) u = C'.torsionValue n G (a * u) := by sorry

lemma pi_mul_I_mul_riemannForm_eq (n : ℕ) (u v : ℂ) :
    π * I * (n • C.hermitianForm).riemannForm u v = -(n * π * I * (u * conj v).im / C.area) := by sorry

lemma torsionValue_twistedTranslate (n : ℕ) (G : ℂ → ℂ) (u v : ℂ) :
    C.torsionValue n (C.twistedTranslate n v G) u =
      exp (-(n * π * I * (u * conj v).im / C.area)) * C.torsionValue n G (u + v) := by sorry

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

lemma norm_torsionValue_twistedTranslate (n : ℕ) (G : ℂ → ℂ) {u v : ℂ} (hu : C.IsTorsion u)
    (hv : C.IsTorsion v) :
    ‖ιₚ (C.torsionValue n (C.twistedTranslate n v G) u)‖ = ‖ιₚ (C.torsionValue n G (u + v))‖ := by sorry

def HasIntegralValues (n : ℕ) (G : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, C.IsTorsion u → ‖ιₚ (C.torsionValue n G u)‖ ≤ 1

section
variable {C}

lemma HasIntegralValues.mul {m n : ℕ} {F G : ℂ → ℂ} (hF : C.HasIntegralValues (p := p) m F)
    (hG : C.HasIntegralValues (p := p) n G) : C.HasIntegralValues (p := p) (m + n) (F * G) := by sorry

lemma HasIntegralValues.pow {n : ℕ} {G : ℂ → ℂ} (hG : C.HasIntegralValues (p := p) n G) (k : ℕ) :
    C.HasIntegralValues (p := p) (k * n) (G ^ k) := by sorry

lemma HasIntegralValues.comp_isogeny {C' : CMLattice d} {a : ℂ} {N n : ℕ} {G : ℂ → ℂ}
    (h : C.IsIsogeny C'.periodPair a N) (hG : C'.HasIntegralValues (p := p) n G) :
    C.HasIntegralValues (p := p) (n * N) fun z : ℂ ↦ G (a * z) := by sorry

lemma HasIntegralValues.translate {n : ℕ} {G : ℂ → ℂ} (hG : C.HasIntegralValues (p := p) n G)
    {v : ℂ} (hv : C.IsTorsion v) :
    C.HasIntegralValues (p := p) n (C.twistedTranslate n v G) := by sorry

end

noncomputable def squarePair (u : ℂ) : ℂ_[p] × ℂ_[p] :=
  (ιₚ (C.torsionValue 1 C.θ u) ^ 2, ιₚ (C.torsionValue 1 C.σ u) ^ 2)

lemma squarePair_fst_eq_zero_iff {u : ℂ} : (C.squarePair u).1 = 0 ↔ u + C.t ∈ C.Λ := by sorry

lemma squarePair_snd_eq_zero_iff {u : ℂ} : (C.squarePair u).2 = 0 ↔ u ∈ C.Λ := by sorry

lemma squarePair_ne_zero (u : ℂ) : C.squarePair u ≠ 0 := by sorry

lemma norm_squarePair_add_of_mem {u l : ℂ} (hu : C.IsTorsion u) (hl : l ∈ C.Λ) :
    ‖C.squarePair (p := p) (u + l)‖ = ‖C.squarePair (p := p) u‖ := by sorry

lemma torsionValue_two_mul (G : ℂ → ℂ) (u : ℂ) :
    C.torsionValue 1 G (2 * u) = C.torsionValue 4 (fun z : ℂ ↦ G (2 * z)) u := by sorry

lemma torsionValue_theta_two_mul [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 1 C.θ (2 * u) = C.torsionValue 1 C.θ u ^ 4 - C.torsionValue 1 C.σ u ^ 4 := by sorry

lemma torsionValue_sigma_two_mul_sq [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 1 C.σ (2 * u) ^ 2 =
      C.torsionValue 1 C.θ u ^ 2 * C.torsionValue 1 C.σ u ^ 2 *
        (4 * C.torsionValue 1 C.θ u ^ 4 +
          C.a₁ ^ 2 * C.torsionValue 1 C.θ u ^ 2 * C.torsionValue 1 C.σ u ^ 2 +
          4 * C.torsionValue 1 C.σ u ^ 4) := by sorry

lemma squarePair_two_mul [PrimeSevenModEight d] (u : ℂ) :
    C.squarePair (2 * u) = doublingForms (ιₚ C.a₁) (C.squarePair u) := by sorry

lemma squarePair_two_pow_mul [PrimeSevenModEight d] (u : ℂ) (j : ℕ) :
    C.squarePair (2 ^ j * u) = (doublingForms (ιₚ C.a₁))^[j] (C.squarePair u) := by sorry

lemma norm_squarePair_two_pow_mul [PrimeSevenModEight d] (u : ℂ) (j : ℕ) :
    ‖C.squarePair (2 ^ j * u)‖ = ‖C.squarePair u‖ ^ 4 ^ j := by sorry

lemma exists_ne_two_pow_modEq {n : ℕ} (hn : n ≠ 0) :
    ∃ i j : ℕ, i ≠ j ∧ (2 ^ i : ℤ) ≡ 2 ^ j [ZMOD n] := by sorry

lemma norm_squarePair [PrimeSevenModEight d] {u : ℂ} (hu : C.IsTorsion u) :
    ‖C.squarePair (p := p) u‖ = 1 := by sorry

lemma max_norm_torsionValue [PrimeSevenModEight d] {u : ℂ} (hu : C.IsTorsion u) :
    max ‖ιₚ (C.torsionValue 1 C.σ u)‖ ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1 := by sorry

lemma hasIntegralValues_sigma [PrimeSevenModEight d] : C.HasIntegralValues (p := p) 1 C.σ := by sorry

lemma hasIntegralValues_theta [PrimeSevenModEight d] : C.HasIntegralValues (p := p) 1 C.θ := by sorry

lemma torsionValue_translatedYThetaCube_sq_add [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 3 C.translatedYThetaCube u ^ 2 +
      C.a₁ * C.torsionValue 1 C.θ u * C.torsionValue 1 C.σ u ^ 2 *
        C.torsionValue 3 C.translatedYThetaCube u =
      C.torsionValue 1 C.σ u ^ 6 + C.torsionValue 1 C.θ u ^ 4 * C.torsionValue 1 C.σ u ^ 2 := by sorry

lemma hasIntegralValues_translatedYThetaCube [PrimeSevenModEight d] :
    C.HasIntegralValues (p := p) 3 C.translatedYThetaCube := by sorry

lemma hasIntegralValues_monomialSection [PrimeSevenModEight d] (x : ℕ × ℕ × ℕ) :
    C.HasIntegralValues (p := p) (monomialDeg x) (C.monomialSection x) := by sorry

end New.CMLattice

end TorsionValues
