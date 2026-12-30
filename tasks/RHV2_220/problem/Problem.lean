import Lib.GLn.SchurModule.GramMatrix

section Auerbach

open Module Basis

lemma New.exists_auerbach {K U A L ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [Fintype ι] {topA : TopologicalSpace A} [CompactSpace A] [NormedField L]
    (b : Basis ι K U) (ℓ : A → Dual K U) (h_sep : ∀ v : U, (∀ a : A, ℓ a v = 0) → v = 0)
    (φ : K →+* L) (hℓ_cont : ∀ v : U, Continuous fun a : A ↦ φ (ℓ a v)) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ℓ (S k)) ∧ ∀ (a : A) (k : ι), ‖φ (ℓ a (z k))‖ ≤ 1 := by sorry

end Auerbach

lemma New.norm_mulVec_le_of_nonneg {K l m : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype l] [Fintype m] {M : Matrix l m K} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by sorry

lemma New.norm_mulVec_le {K l m : Type*} [NormedField K] [IsUltrametricDist K] [Fintype l]
    [Fintype m] {M : Matrix l m K} {c : ℝ} (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K)
    (hc : 0 ≤ c := by simp) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by sorry

namespace New

open Matrix «GL»

variable {T n : Type} [Fintype T] [DecidableEq T] [Fintype n] [DecidableEq n] {κ : T → ℕ → ℕ}
  (σ : ℂ ≃+* ℂ)

lemma sqrt_weylNormSq_le_of_dual {v : WeylIndex n κ → ℂ} {C : ℝ}
    (h_dual : ∀ c : WeylIndex n κ → ℂ,
      (∀ w : WeylIndex n κ → ℂ, ‖σ (c ⬝ᵥ w)‖ ≤ √(weylNormSq (σ ∘ w))) → ‖σ (c ⬝ᵥ v)‖ ≤ C) :
    √(weylNormSq (σ ∘ v)) ≤ C := by sorry

lemma sqrt_weylNormSq_sum_le {α : Type*} (s : Finset α) (f : α → WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ ∑ a ∈ s, f a)) ≤ ∑ a ∈ s, √(weylNormSq (σ ∘ f a)) := by sorry

end New
