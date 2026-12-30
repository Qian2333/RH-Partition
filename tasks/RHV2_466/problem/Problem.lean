import Lib.SiegelWeil.OneVector.ClassGaussSums

namespace New.Floors.IntegralPlace

open Matrix MeasureTheory ENNReal Fintype FloorGroups Place Set Function SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {μ : ℕ}

lemma skewMeasure_setOf_mul_mem_sq_le (u : Aˣ) :
    P.skewMeasure {b : skewAdjoint A | u.val * b.val ∈ P.integers} ^ 2 ≤ (P.modulus u)⁻¹ := by sorry

lemma exists_unit_sub_mem (ν : A) :
    ∃ η : Aˣ, η.val - ν ∈ P.integers ∧ ∀ c : A,
      η.val * c ∈ P.integers ↔ c ∈ P.integers ∧ ν * c ∈ P.integers := by sorry

variable [Fintype κ] [DecidableEq κ] {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

lemma lintegral_enorm_classGaussSum_le_idealZeta (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (α : A) :
    ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure ≤
      idealZeta P.integers μ * ((P.modulus g)⁻¹ * P.modulus g ^ card κ) := by sorry

theorem measure_residueClass_le_idealZeta (h : P.IsDisintegration volume J l)
    (hJ : IsUnimodular P.integers J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
      (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤ idealZeta P.integers μ * (P.modulus g)⁻¹ * volume
      (residueClass g x₀) := by sorry

lemma classGaussSum_one_zero_eq_one (hJ : IsUnimodular P.integers J) {α b : A} (hα : α ∈ P.integers)
    (hb : b ∈ P.integers) : classGaussSum J 1 0 α b = 1 := by sorry

theorem one_add_enorm_measure_intVectors_sub_one_le (h : P.IsDisintegration volume J l)
    (hJ : IsUnimodular P.integers J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
      (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) {t : skewAdjoint A} (ht : t.val ∈ P.integers) :
    1 + ‖(l t (intVectors P.integers κ : Set (κ → A))).toReal - 1‖ₑ ≤ idealZeta P.integers μ := by sorry

end New.Floors.IntegralPlace
