import Lib.PadicHodge.Kisin.Bicommutant
import Lib.PadicHodge.Kisin.KummerChartExistence

namespace New.Period

open Algebra IsScalarTower IsLocalization.Away algebraMap Function

variable {p : ℕ} [ThePrime p]

lemma pow_smul_mem_range_BPlus (y : Bmax) (a : ℕ) {ν : Ainf} (hν : mu ∣ ν)
    (hy : ∀ n : ℕ, ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-a)) :
    ∃ c : BPlus, c = ν ^ a • y := by sorry

lemma Bmax.exists_padic_eq_of_frobEnd_fixed {y : Bmax} (hy : frobEnd y = y) {x : BdRPlus}
    (hx : (y : BdR) = x) :
    ∃ a : ℚ_[p], a = y := by sorry

end New.Period

namespace New

open Period BPlus BdRPlus Lift Polynomial IsLocalization IsScalarTower Algebra IsSeparable
  algebraMap

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] {c : Chart}

lemma exists_pow_dvd_sub_of_separable {K T R : Type*} [Field K] [CommRing T] [CommRing R]
    [Algebra K T] [Algebra K R] [Algebra T R] [IsScalarTower K T R] {P : K[X]} (hP : P.Separable)
    {x π : R} (hx : aeval x P = 0) {t : T} (ht : π ∣ algebraMap T R t - x) (m : ℕ) :
    ∃ s : T, π ^ m ∣ algebraMap T R s - x := by sorry

lemma Lift.Chart.IsChartOf.dvd_extendToBPlus (hc : c.IsChartOf 𝒥.toGp) {ι : Type*} [Fintype ι]
    (a : ι → PadicAlgCl p) (ha : ∀ l : ι, a l ∈ localFieldOf Γ) (f : Ainf →ₗ[c.S] Ainf)
    (y : ι → BPlus) :
    ∑ l : ι, a l * algebraMap BPlus BdRPlus (y l) ∣
      ∑ l : ι, (a l : BdRPlus) * c.extendToBPlus f (y l) := by sorry

lemma isUnit_of_isIntegral_eq_mul {K R L : Type*} [Field K] [CommRing R] [Field L] [Algebra K R]
    [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L] {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v) (hx_eq : x = algebraMap R L z * v) :
    IsUnit z := by sorry

lemma Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul (hc : c.IsChartOf 𝒥.toGp)
    {a : PadicAlgCl p} (ha : a ∈ localFieldOf Γ) {B C : BPlus}
    (hBC : algebraMap BPlus BdR B = algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR C)
    (i : c.adicBasis.Index) :
    algebraMap BPlus BdR (c.extendedCoord i B) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (c.extendedCoord i C) := by sorry

lemma Period.exists_pow_mul_eq_wittFq_mul_of_mul_eq {f : ℕ+} {b b' : Bmax} {α : BdR}
    (hab : algebraMap Bmax BdR b = α * algebraMap Bmax BdR b') {w₀ w₁ : WittFq f} (hw₁ : w₁ ≠ 0)
    (h_mul : α * algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₁) =
      algebraMap Ainf BdR (algebraMap (WittFq f) Ainf w₀)) :
    ∃ r : ℕ, ∃ w : WittFq f, p ^ r * b = (w : Ainf) * b' := by sorry

lemma Lift.Chart.exists_wittFq_mul_eq_of_eq_mul {a : PadicAlgCl p} {γ : Fin 2 → BPlus}
    (hγ_mem : ∀ l : Fin 2, γ l ∈ c.bicommutant)
    (h_not_dvd : ¬(fun _ : Fin 2 ↦ Chart.ainfToBPlus c.z : Fin 2 → BPlus) ∣ γ)
    (hγa : algebraMap BPlus BdR (γ 0) =
      algebraMap (PadicAlgCl p) BdR a * algebraMap BPlus BdR (γ 1)) :
    ∃ w₀ w₁ : WittFq c.f, w₁ ≠ 0 ∧
      (a : BdR) * algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₁) =
        algebraMap Ainf BdR (algebraMap (WittFq c.f) Ainf w₀) := by sorry

lemma Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf (hc : c.IsChartOf 𝒥.toGp) {b b' : Bmax}
    (hb' : b' ≠ 0) (h_ratio : ∀ g : Γ, b' * 𝒥.toGp g • b = toGp g • b' * b) :
    ∃ m : ℕ, ∃ w : WittFq c.f, p ^ m * b = (w : Ainf) * b' := by sorry

lemma Period.Bmax.exists_witt_ratio {a b : Bmax} (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Gp p in nhds 1, b * g • a = g • b * a) :
    ∃ (f : ℕ+) (n : ℕ), ∃ w : WittFq f, p ^ n * a = (w : Ainf) * b := by sorry

end New
