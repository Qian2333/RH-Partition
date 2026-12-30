import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Lib.General.LinearAlgebra.Eigenvalues

namespace New

section HighestVectors

open Finset Pi Submodule Module GlModule LinearMap End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : n → ℤˣ} {l : HCParam ε} {ρ : GlModule n H} {ν : n → ℤ} {x : H} {s g : ℕ}

noncomputable def wordWeight (ν : n → ℤ) (w : List (n × n)) : n → ℤ :=
  w.foldr (fun (a, b) μ ↦ μ + (Pi.single a 1 - Pi.single b 1)) ν

theorem GlModule.E_self_E_apply_eq_smul {c : n} {m : ℂ} {v : H} (hv : ρ.E c c v = m • v) (a b : n) :
    ρ.E c c (ρ.E a b v) = (m + (Pi.single a 1 - Pi.single b 1 : n → ℂ) c) • ρ.E a b v := by sorry

theorem HCParam.exists_highest_vector (W : Submodule ℂ H) [Module.Finite ℂ W] (hW_ne : W ≠ ⊥)
    (hW_stable : ∀ a b : n, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule) :
    ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧

      (∀ a : n, ρ.E a a v = μ a • v) ∧ ρ.IsCompactPrimitive l v := by sorry

omit [Fintype n] in

theorem abs_wordWeight_sub_le (ν : n → ℤ) (w : List (n × n)) (a : n) :
    |wordWeight ν w a - ν a| ≤ w.length := by sorry

theorem HCParam.IsKHighest.E_self_word_eq_smul (hx : l.IsKHighest ρ ν x) (w : List (n × n))
    (a : n) :
    ρ.E a a (ρ.word w x) = (wordWeight ν w a : ℂ) • ρ.word w x := by sorry

theorem HCParam.IsKHighest.filtration_le_of_word_mem (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]
    (T : Submodule ℂ H) (hT : ∀ a b : n, ε a = ε b → l a < l b → T ∈ (ρ.E a b).invtSubmodule)
    (h_words : ∀ w : List (n × n), w.length ≤ s → ρ.word w x ∈ T) :
    ρ.filtration ε x s ≤ T := by sorry

theorem HCParam.IsKHighest.finite_filtration (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]
    (hρ : IsUnitaryCasimirGe l ρ) (s : ℕ) : Module.Finite ℂ (ρ.filtration ε x s) := by sorry

end HighestVectors

section FiltrationNormBound

open Finset InnerProductSpace Complex Module ComplexOrder Fintype Submodule Int GlModule
  Matrix.Norms.L2Operator End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
  {ε : n → ℤˣ} {ν : n → ℤ} {l : HCParam ε} {ρ : GlModule n H} {x y : H} {s A L : ℕ}
  {J : I → End ℂ H}

variable (ε ρ J) in

def IsKInvariantForm : Prop :=
  ∃ D : End ℂ H, (∀ c d : n, ε c = ε d → Commute (ρ.E c d) D) ∧
    ∀ u v : H, ∑ i : I, ⟪J i u, J i v⟫_ℂ = ⟪u, D v⟫_ℂ

theorem IsKInvariantForm.mul_E (hρ : IsUnitaryCasimirGe l ρ) (hJ : IsKInvariantForm ε ρ J) :
    IsKInvariantForm ε ρ fun ((p, q, i) : n × n × I) ↦ J i * ρ.E q p := by sorry

theorem IsKInvariantForm.sum_inner_casimirK (hρ : IsUnitaryCasimirGe l ρ)
    (hJ : IsKInvariantForm ε ρ J) (u v : H) :
    ∑ i : I, ⟪J i u, J i (ρ.casimirK ε v)⟫_ℂ =
      ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d, ⟪J i (ρ.E d c u), J i (ρ.E d c v)⟫_ℂ := by sorry

theorem HCParam.IsKHighest.casimirK_bound_of_highest (hx : l.IsKHighest ρ ν x)
    (hρ : IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (α β : ℝ) {U : Submodule ℂ H}
    (hU_le : U ≤ ρ.filtration ε x s) [Module.Finite ℂ U]
    (hU_stable : ∀ a b : n, ε a = ε b → U ∈ (ρ.E a b).invtSubmodule) (hJ : IsKInvariantForm ε ρ J)
    (hy : y ∈ U) (h_bound : ∀ w : List (n × n),
      (∃ z ∈ U, l.IsKHighest ρ (wordWeight ν w) z ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0) →
      w.length ≤ s → β ≤ α * l.casimirKValue (wordWeight ν w)) :
    β * ∑ i : I, ‖J i y‖ ^ 2 ≤ α * re (∑ i : I, ⟪J i y, J i (ρ.casimirK ε y)⟫_ℂ) := by sorry

theorem GlModule.apply_mem_filtration_succ (hy : y ∈ ρ.filtration ε x s) (X : Matrix n n ℂ) :
    ρ X y ∈ ρ.filtration ε x (s + 1) := by sorry

theorem HCParam.IsKHighest.norm_apply_le_mul_norm (hx : l.IsKHighest ρ ν x)
    (hρ : IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hL : ∀ a : n, |ν a| ≤ L)
    (hy : y ∈ ρ.filtration ε x s) (X : Matrix n n ℂ) :
    ‖ρ X y‖ ≤ (Fintype.card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖ := by sorry

theorem HCParam.IsKHighest.norm_apply_le_of_mem_filtration (hx : l.IsKHighest ρ ν x)
    (h : IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hL : ∀ a : n, |ν a| ≤ L)
    (hy : y ∈ ρ.filtration ε x s) (X : Matrix n n ℂ) :
    ρ X y ∈ ρ.filtration ε x (s + 1) ∧
    ‖ρ X y‖ ≤ (Fintype.card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖ := by sorry

end FiltrationNormBound

end New

section CasimirGrowth

open Finset InnerProductSpace Submodule Fintype Complex New.GlModule Ring

theorem New.casimirKValue_lowestKType_add_le {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x z : H} [hl : l.HasLargeGap A] (hρ : IsUnitaryCasimirGe l ρ)
    (hz_perp : z ∈ (ρ.filtration ε x 0)ᗮ) {w : List (n × n)} (hw : w.length ≤ 1)
    (hz_high : l.IsKHighest ρ (wordWeight l.lowestKType w) z) (h_inner : ⟪ρ.word w x, z⟫_ℂ ≠ 0) :
    l.casimirKValue l.lowestKType + 4 * Fintype.card n + 2 ≤
      l.casimirKValue (wordWeight l.lowestKType w) := by sorry

theorem New.map_mem_orthogonal_filtration {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {l : HCParam ε} {ρ : GlModule n H}
    {x : H} (h : IsUnitaryCasimirGe l ρ) {k : ℕ} {a : H} {X : Matrix n n ℂ}
    (ha : a ∈ (ρ.filtration ε x (k + 1))ᗮ) : ρ X a ∈ (ρ.filtration ε x k)ᗮ := by sorry

theorem New.sum_norm_sq_le_sum_re_inner_lie {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) {P : Module.End ℂ H}
    (P_comm : ∀ c d : n, ε c = ε d → ∀ v : H, P (ρ.E c d v) = ρ.E c d (P v))
    (P_eq_zero : ∀ {a : H}, P a = 0 ↔ a ∈ (ρ.filtration ε x 0)ᗮ) (P_adj : IsKInvariantForm ε ρ ![P])
    (casimir_zero : ∀ a : H,
      (∑ c : n, ∑ d : n, if ε c = ε d then ‖ρ.E d c (P a)‖ ^ 2 else 0) =
        l.casimirKValue l.lowestKType * ‖P a‖ ^ 2)
    (a : H) (ha : a ∈ (ρ.filtration ε x 0)ᗮ) :
    ∑ p : n, ∑ q : n, 2 * ‖P (ρ.E q p a)‖ ^ 2 ≤
      ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
        2 * re ⟪ρ.E d c (P (ρ.E q p a)), P (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ := by sorry

structure New.IsDetectingFamily {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} (l : HCParam ε)
    (ρ : GlModule n H) (x : H) (k : ℕ) {I : Type} [Fintype I] (J : I → Module.End ℂ H) :
    Prop where

  isKInvariantForm : IsKInvariantForm ε ρ J

  apply_eq_zero : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i : I, J i a = 0

  cross_term_bound : ∀ a ∈ (ρ.filtration ε x k)ᗮ, ∀ i : I,
    ∑ p : n, ∑ q : n, 2 * ‖J i (ρ.E q p a)‖ ^ 2 ≤
      ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
        2 * re ⟪ρ.E d c (J i (ρ.E q p a)), J i (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ

  mem_orthogonal : ∀ a : H, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) → (∀ i : I, J i a = 0) →
    a ∈ (ρ.filtration ε x k)ᗮ

  casimirK_bound : ∀ a : H, (∀ m < k, a ∈ (ρ.filtration ε x m)ᗮ) →
    (l.casimirKValue l.lowestKType + 2 * k) * ∑ i : I, ‖J i a‖ ^ 2 ≤
      ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d,
        (‖J i (ρ.E d c a)‖ ^ 2 - ‖⁅ρ.E d c, J i⁆ a‖ ^ 2)

theorem New.IsDetectingFamily.mul_E {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} {k : ℕ} {I : Type} [Fintype I] {J : I → Module.End ℂ H}
    (h : IsUnitaryCasimirGe l ρ) (hJ : IsDetectingFamily l ρ x k J) :
    IsDetectingFamily l ρ x (k + 1) fun ((p, q, i) : n × n × I) ↦ J i * ρ.E q p := by sorry

theorem New.exists_detecting_family {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (J : I → Module.End ℂ H), IsDetectingFamily l ρ x k J := by sorry

theorem New.mem_orthogonal_filtration_of_casimirK {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} {θ : ℝ} (s : ℕ) [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) (a : H) (ha : ρ.casimirK ε a = (θ : ℂ) • a)
    (hθ : θ ≤ l.casimirKValue l.lowestKType + s) (ha_perp : a ∈ (ρ.filtration ε x s)ᗮ) (t : ℕ) :
    a ∈ (ρ.filtration ε x t)ᗮ := by sorry

end CasimirGrowth

section AnalyticVectors

open Matrix InnerProductSpace Fintype Norms.L2Operator Real Int

namespace New

variable {n : Type} [Fintype n] [DecidableEq n]
  {M X H : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {l : HCParam (n := n) ε}
  {ρ : GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H]
  {ϖ : USign ε →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {A : ℕ}

theorem HCParam.IsKHighest.coeffMap_eq_zero [InnerProductSpace ℂ H] {ρ : GlModule n H} {ν : n → ℤ}
    {x : H} {D : ℝ} {gap : ℕ} [l.HasGap gap] (hx : l.IsKHighest ρ ν x)
    (h_inv : IsUnitaryCasimirGe l ρ)
    {c : USign ε → H →ₗ[ℂ] ℂ} (h_coef : ρ.IsCoeffMap c)
    (h_bdd : ∀ (g : USign ε) (v : H), ‖c g v‖ ≤ D * ‖v‖)
    (h_one : ∀ s : ℕ, ∀ v ∈ ρ.filtration ε x s, c 1 v = 0) (g : USign ε) :
    c g x = 0 := by sorry

theorem IsDerivedAction.isCoeffMap (hd : IsDerivedAction ϖ ι ρ) [NormedSpace ℂ H] (φ : X →L[ℂ] H) :
    ρ.IsCoeffMap fun g : U (signMatrix ε) ↦ (φ ∘L ϖ g).toLinearMap ∘ₗ ι := by sorry

theorem IsUnitaryRep.exists_innerProductSpace (hp : IsUnitaryRep A ϖ B) :
    ∃ (H : type_of% X) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H),
      (∀ x y : X, ⟪j x, j y⟫_ℂ = B x y) ∧ ∀ (g : USign ε) (x : X), ‖j (ϖ g x)‖ = ‖j x‖ := by sorry

theorem IsUnitaryRep.form_apply_eq_form_inv_apply (hp : IsUnitaryRep A ϖ B) (g : USign ε)
    (x y : X) : B x (ϖ g y) = B (ϖ g⁻¹ x) y := by sorry

theorem IsDerivedAction.form_E_eq_sign_mul (hp : IsUnitaryRep A ϖ B)
    (hd : IsDerivedAction ϖ ι ρ) (a b : n) (v w : M) :
    B (ι (ρ.E a b v)) (ι w) = (ε a * ε b).val * B (ι v) (ι (ρ.E b a w)) := by sorry

end New

end AnalyticVectors
