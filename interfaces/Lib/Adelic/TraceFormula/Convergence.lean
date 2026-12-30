import Lib.Adelic.AutomorphicForms.Cuspidality
import Lib.Adelic.TraceFormula.IsotropicStabiliser
import Lib.Adelic.TraceFormula.KernelBound

open NumberField MeasureTheory Matrix Polynomial Fintype Norms.L2Operator

noncomputable section

namespace New

lemma norm_tsum_le_of_tsum_enorm_le {I : Type*} {f : I → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∑' i : I, ‖f i‖ₑ ≤ ENNReal.ofReal T) : ‖∑' i : I, f i‖ ≤ T := by sorry

lemma add_le_of_thirteen_mul_cube_le {n B : ℕ} (hn : 0 < n) (hB : 13 * n ^ 3 ≤ B) :
    8 * n ^ 2 + 1 + 4 * n ^ 3 ≤ B := by sorry

lemma eight_mul_sq_lt_of_thirteen_mul_cube_le {n B : ℕ} (hn : 0 < n) (hB : 13 * n ^ 3 ≤ B) :
    8 * n ^ 2 < B := by sorry

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} (V : Space E n s)

def kernelTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (a : U V.J → ℂ) (g : G E s) (γ : U V.J)
    (x : G E s) : ℂ :=
  a γ * (k (g⁻¹ * V.ratEmbed γ * x).1 * φ (g⁻¹ * V.ratEmbed γ * x).2)

abbrev polyTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (S : Set E[X]) (γ : U V.J) (x : G E s) : ℂ :=
  V.kernelTerm k φ (fun γ : U V.J ↦ S.indicator 1 ((γ : GL n E) : Matrix n n E).charpoly) x γ x

abbrev irreducibleTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) (x : G E s) : ℂ :=
  V.polyTerm k φ {P : E[X] | Irreducible P} γ x

section

omit [Nonempty n]

lemma polyTerm_eq_kernelTerm_indicator (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (S : Set E[X])
    (γ : U V.J) (x : G E s) :
    V.polyTerm k φ S γ x = V.kernelTerm k φ
      ({γ : U V.J | ((γ : GL n E) : Matrix n n E).charpoly ∈ S}.indicator 1) x γ x := by sorry

def partialKernel (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (Z : Set (U V.J)) (g x : G E s) : ℂ :=
  ∑' γ : U V.J, V.kernelTerm k φ (Z.indicator 1) g γ x

@[fun_prop] lemma measurable_kernelTerm {k : GInf E s → ℂ} (φ : TestFunction (Gf E n))
    (a : U V.J → ℂ) (γ : U V.J) (hk : Measurable k) :
    Measurable fun ((g, x) : G E s × G E s) ↦ V.kernelTerm k φ a g γ x := by sorry

lemma partialKernel_ratEmbed_mul {k : GInf E s → ℂ} (φ : Gf E n → ℂ) {Z : Set (U V.J)} {ν : U V.J}
    (hν : ∀ γ : U V.J, ν * γ ∈ Z ↔ γ ∈ Z) (g x : G E s) :
    V.partialKernel k φ Z (V.ratEmbed ν * g) x = V.partialKernel k φ Z g x := by sorry

lemma hasLevel_partialKernel {k : GInf E s → ℂ} {φ : Gf E n → ℂ} {J : Subgroup (Gf E n)}
    (h_level : ∀ u ∈ J, ∀ y : Gf E n, φ (u⁻¹ * y) = φ y) (Z : Set (U V.J)) (x : G E s) :
    HasLevel (fun g : G E s ↦ V.partialKernel k φ Z g x) J := by sorry

lemma integral_mul_kernelTerm {k : GInf E s → ℂ} (φ : Gf E n → ℂ) (he : IsIdempotentKernel k)
    (a : U V.J → ℂ) (g : G E s) (γ : U V.J) (x : G E s) :
    ∫ h : GInf E s, k h * V.kernelTerm k φ a (g * (h, 1)) γ x = V.kernelTerm k φ a g γ x := by sorry

lemma realConv_partialKernel {k : GInf E s → ℂ} (φ : TestFunction (Gf E n))
    (he : IsIdempotentKernel k) {Z : Set (U V.J)} {x : G E s} {T : ℝ}
    (hT : ∀ g : G E s,
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤ ENNReal.ofReal T) :
    realConv k (fun g : G E s ↦ V.partialKernel k φ Z g x) =
      fun g : G E s ↦ V.partialKernel k φ Z g x := by sorry

lemma CuspFrame.isIsotropicFrame {V : Space E n s} {x : G E s} {δ : ℝ}
    (A : (V.move x).CuspFrame δ) : IsIsotropicFrame V.J A.isotropicCols A.perpCols := by sorry

lemma height_le_pow_mul_height {δ : ℝ} (hδ : 1 ≤ δ) (x : G E s) :
    V.height x ≤ δ ^ card n * V.height x := by sorry

end

lemma norm_mul_le_majorant {B : ℕ} {k : GInf E s → ℂ} {C : ℝ}
    (hC : ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (φ : Gf E n → ℂ) (y : G E s) : ‖k y.1 * φ y.2‖ ≤ C * majorant φ B y := by sorry

lemma majorant_le_pow_mul {B : ℕ} {φ : Gf E n → ℂ} {A j : ℕ} (hB : A + j ≤ B) {r : ℝ} {y : G E s}
    (hr : φ y.2 ≠ 0 → 1 ≤ r * ∏ w : InfinitePlace E, ‖((y.1 w : GL n ℂ) : Matrix n n ℂ)‖) :
    majorant φ B y ≤ r ^ j * majorant φ A y := by sorry

theorem exists_tsum_enorm_kernelTerm_le {B : ℕ} {k : GInf E s → ℂ} {j : ℕ}
    (hB : 8 * card n ^ 2 + 1 + j ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (Z : Set (U V.J)) (g x : G E s), ∀ r ≥ (0 : ℝ),
      (∀ γ ∈ Z, (φ : Gf E n → ℂ) (g⁻¹ * V.ratEmbed γ * x).2 ≠ 0 →
        1 ≤ r * ∏ w : InfinitePlace E,
          ‖(((g⁻¹ * V.ratEmbed γ * x).1 w : GL n ℂ) : Matrix n n ℂ)‖) →
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤
        ENNReal.ofReal (C * r ^ j * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by sorry

theorem exists_tsum_enorm_kernelTerm_le_height {B : ℕ} {k : GInf E s → ℂ}
    (hB : 8 * card n ^ 2 < B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (Z : Set (U V.J)) (g x : G E s),
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤
        ENNReal.ofReal (C * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by sorry

theorem summable_kernelTerm {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (Z : Set (U V.J)) (g x : G E s) :
    Summable fun γ : U V.J ↦ V.kernelTerm k φ (Z.indicator 1) g γ x := by sorry

theorem summable_polyTerm {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (S : Set E[X]) (x : G E s) :
    Summable fun γ : U V.J ↦ V.polyTerm k φ S γ x := by sorry

theorem exists_tsum_enorm_kernelTerm_le_of_notMem {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (x : G E s), ∀ δ ≥ (0 : ℝ), ∀ (A : (V.move x).CuspFrame δ) (Z : Set (U V.J)),
      (∀ γ ∈ Z, γ ∉ spanStabilizer V.J A.isotropicCols) →
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) x γ x‖ₑ ≤
        ENNReal.ofReal
          (C * (δ ^ card n * V.height x) ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by sorry

theorem exists_tsum_enorm_irreducibleTerm_le {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C : ℝ, ∀ x : G E s, ∑' γ : U V.J, ‖V.irreducibleTerm k φ γ x‖ₑ ≤ ENNReal.ofReal C := by sorry

theorem exists_norm_partialKernel_spanStabilizer_le {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n)) (he : IsCuspKernel B k)
    {J : Subgroup (Gf E n)} [hJ : IsLevel J]
    (h_level : ∀ u ∈ J, ∀ y : Gf E n, (φ : Gf E n → ℂ) (u⁻¹ * y) = (φ : Gf E n → ℂ) y) :
    ∃ C : ℝ, ∀ (x : G E s), ∀ δ ≥ (0 : ℝ), ∀ A : (V.move x).CuspFrame δ,
      (V.move x).RadicalCovered A.isotropicCols δ J → ∀ S : Set E[X],
      ‖V.partialKernel k φ {γ : U V.J | γ ∈ spanStabilizer V.J A.isotropicCols ∧
          ((γ : GL n E) : Matrix n n E).charpoly ∈ S} x x‖ ≤
        C * (δ ^ card n * V.height x) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by sorry

theorem exists_norm_tsum_polyTerm_le {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B k) :
    ∃ D : ℝ, ∀ (x : G E s) (S : Set E[X]), ‖∑' γ : U V.J, V.polyTerm k φ S γ x‖ ≤ D := by sorry

end Space

end New

end
