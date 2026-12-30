import Lib.Adelic.Witt.WittTheorem
import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.LinearAlgebra.HermitianMatrices

namespace New.Exchange

open Matrix ContDiff Norms.Elementwise Filter

variable {m : Type} [Fintype m] [DecidableEq m]

lemma exists_contDiff_mem_eventually_eq_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x₀ : X} {N : Set X} (hN : N ∈ nhds x₀) :
    ∃ ρ : X → X, ContDiff ℝ ∞ ρ ∧ (∀ x : X, ρ x ∈ N) ∧ ∀ᶠ x : X in nhds x₀, ρ x = x := by sorry

lemma exists_contDiff_carrying_isotropic {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {x₀ y₀ : m → ℂ} (hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ = 0) (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0)
    (h_pair : star x₀ ⬝ᵥ J *ᵥ y₀ ≠ 0) :
    ∃ k : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ y₀ = x := by sorry

lemma exists_contDiff_eventually_mulVec_eq {ε : m → ℤˣ} {x₀ : m → ℂ} (h_ne : x₀ ≠ 0)
    (h_iso : star x₀ ⬝ᵥ signMatrix ε *ᵥ x₀ = 0) :
    ∃ k : (m → ℂ) → USign ε, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀,
        star x ⬝ᵥ signMatrix ε *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ x₀ = x := by sorry

end New.Exchange
