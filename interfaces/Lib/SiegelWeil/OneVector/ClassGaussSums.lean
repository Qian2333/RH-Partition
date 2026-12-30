import Lib.SiegelWeil.OneVector.ResidueClasses

namespace New.Floors.IntegralPlace

open Matrix MeasureTheory ENNReal Fintype Place Set Function SemilocalField ComplexConjugate
open scoped NNReal

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

noncomputable def classGaussSum (J : Matrix κ κ A) (g : Aˣ) (x₀ : κ → A) (α b : A) : ℂ :=
  ∫ y : κ → A in latticeMultiple κ g, P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))

lemma psi_mul_trace (hψ : ∀ x : A, P.ψ (x + star x) = 1) {b : A} (hb : star b = -b) (s : A) :
    P.ψ (P.element * b * (s + star s)) = P.ψ (b * s) := by sorry

lemma conj_psi_mul_psi_add {J : Matrix κ κ A} (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {b : A} (hb : star b = -b) (α : A) (x d : κ → A) :
    conj (P.ψ (P.element * b * (star x ⬝ᵥ J *ᵥ x - α))) *
        P.ψ (P.element * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) =
      P.ψ (P.element * b * (star d ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star x ⬝ᵥ J *ᵥ d)) := by sorry

section Weyl

variable [DecidableEq κ] {J : Matrix κ κ A}

lemma smul_mem_intVectors_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g : Aˣ} {b : A}
    {d : κ → A} (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    (b * star g.val) • d ∈ intVectors P.integers κ := by sorry

lemma mem_latticeMultiple_mul_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g w : Aˣ} {b : A}
    {d : κ → A} (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈
      P.integers)
    (hd : d ∈ latticeMultiple κ g)
    (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    d ∈ latticeMultiple κ (g * w) := by sorry

lemma enorm_classGaussSum_sq_le (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    (g : Aˣ) (x₀ : κ → A) (α : A) {b : A} (hb : star b = -b) {w : Aˣ}
    (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈ P.integers) :
    ‖classGaussSum J g x₀ α b‖ₑ ^ 2 ≤
      P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ := by sorry

end Weyl

variable {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

lemma integrable_classGaussSum {g : Aˣ} {x₀ : κ → A} {α : A}
    (h_lt : ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure < ∞) :
    Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b) P.skewMeasure := by sorry

lemma integral_classGaussSum (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b)
      P.skewMeasure) :
    ∫ b : skewAdjoint A, classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b ∂P.skewMeasure =
      (l t (residueClass g x₀)).toReal := by sorry

lemma measure_residueClass_le_lintegral (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤
      ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b‖ₑ ∂P.skewMeasure := by sorry

end New.Floors.IntegralPlace
