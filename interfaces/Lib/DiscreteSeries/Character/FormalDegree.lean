import Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral
import Lib.DiscreteSeries.Character.OpenOrbitIntegral

namespace New.Orbital

open Finset AddMonoidAlgebra Equiv Fintype Matrix HCParam

variable {n : Type _} [Fintype n] [DecidableEq n]

theorem dotProduct_add_gain_le_comp_perm (o b : n → ℤ) (ho : ∀ i j : n, b j < b i → o i < o j)
    (w : Perm n) (i : n) : o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ b ∘ w := by sorry

lemma sum_sign_mul_eval_alternant (ε : n → ℤˣ) (κ : n → ℤ) (x : n → Circle) :
    ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ) =
      #{σ : Perm n | ε ∘ σ = ε} * torusEval x (alternant 1 κ) := by sorry

lemma lowerCount_dotProduct_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} (l : HCParam ε)
    (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * l.rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        ((-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ γ + (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by sorry

lemma coeff_top_of_isConeSeriesMultiple {ε : n → ℤˣ} {l : HCParam ε} {o a b : n → ℤ} {k : ℕ}
    {P : ℂ[n → ℤ]} (hl : l.Injective) (ho : ∀ i j : n, l j < l i → o i < o j)
    (hb : ∀ i j : n, l j < l i → b j < b i) (hP : IsConeSeriesMultiple l a ((-l).rootProd Ne ^ k) P)
    (hab : a + k • (-l).lowerCount Ne = b) :
    P.coeff b = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b := by sorry

lemma prod_compact_mul_prod_noncompact {ε : n → ℤˣ} (l : HCParam ε) :
    l.rootProd Eq * l.rootProd Ne = l.compactForm.rootProd Eq := by sorry

lemma prod_noncompact_neg {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) :
    (-l).rootProd Ne = ((-1) ^ #(oppositePairs ε) : ℂ) • l.rootProd Ne := by sorry

omit [DecidableEq n] in

lemma lowestKType_add_lowerCount_eq (ε' : n → ℤˣ) (l : n → ℤ) :
    (toHCParam ε' l).lowestKType + (toHCParam ε' l).lowerCount Eq =
      paramAddRho l + (toHCParam 1 (-l)).lowerCount Eq - (-toHCParam ε' l).lowerCount Ne := by sorry

omit [DecidableEq n] in

lemma add_smul_lowerCount_lt [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {κ : n → ℤ}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ))
    (two_κ : ∀ a : n, l a + card n - 1 = 2 * κ a) (i j : n) (lt : l j < l i) :
    (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) j <
      (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) i := by sorry

lemma coeff_mul_alternant_of_level_le {ε : n → ℤˣ} {o κ : n → ℤ} {h m : ℤ} {Q : ℂ[n → ℤ]}
    (ho : ∀ i j : n, κ j < κ i → o i < o j) (gap : ∀ i j : n, ε i ≠ ε j → h ≤ |κ i - κ j|)
    (level : ∀ β : n → ℤ, Q.coeff β ≠ 0 → m < o ⬝ᵥ κ + o ⬝ᵥ β + h) (γ : n → ℤ) (hγ : o ⬝ᵥ γ ≤ m) :
    (Q * alternant 1 κ).coeff γ = (Q * alternant ε κ).coeff γ := by sorry

lemma coeff_alternant_self (ε : n → ℤˣ) {κ : n → ℤ} (hκ : κ.Injective) :
    (alternant ε κ).coeff κ = 1 := by sorry

lemma eq_smul_of_coeff_eq_of_level_le {ε : n → ℤˣ} {o : n → ℤ} {m : ℤ} {c : ℂ} {P Q : ℂ[n → ℤ]}
    (P_anti : IsWeylAntisymm ε P.coeff) (Q_anti : IsWeylAntisymm ε Q.coeff)
    (P_low : ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (Q_low : ∀ γ : n → ℤ, Q.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (h_low : ∀ γ : n → ℤ, o ⬝ᵥ γ ≤ m → P.coeff γ = c * Q.coeff γ) : P = c • Q := by sorry

omit [DecidableEq n] in

lemma lowerCount_neg_compactForm_lt {ε : n → ℤˣ} (l : HCParam ε) {i j : n} (h_lt : l j < l i) :
    (-l).compactForm.lowerCount Eq i < (-l).compactForm.lowerCount Eq j := by sorry

def numeratorExponent {ε : n → ℤˣ} (l : HCParam ε) : n → ℤ :=
  paramAddRho l + (-l).compactForm.lowerCount Eq

omit [DecidableEq n] in

lemma two_mul_numeratorExponent {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) (a : n) :
    l a + card n - 1 = 2 * numeratorExponent l a := by sorry

lemma torusEval_rootProd_mul_kTypeChar {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h)
    (x : n → Circle) :
    torusEval x (l.compactForm.rootProd Eq) * l.compactForm.lowestKType.kTypeChar (diagTorusK x) =
      torusEval x (alternant 1 (numeratorExponent l)) := by sorry

lemma level_add_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε}
    (hgap : l.HasGap h) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (a : n → ℤ) {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * (-l).rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        (a + (-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ a + (-l).compactForm.lowerCount Eq ⬝ᵥ γ +
        (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by sorry

lemma coeff_pow_mul_alternant_one_of_level_le [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ)) (γ : n → ℤ)
    (hγ : (-l).compactForm.lowerCount Eq ⬝ᵥ γ ≤ (-l).compactForm.lowerCount Eq ⬝ᵥ
      (numeratorExponent l + (4 * card n ^ 2) • (-l).lowerCount Ne)) :
    ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant 1 (numeratorExponent l)).coeff γ =
      ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)).coeff γ := by sorry

lemma isWeylAntisymm_pow_mul_alternant {ε : n → ℤˣ} {l : HCParam ε} (hl : l.Injective)
    (κ : n → ℤ) (N : ℕ) :
    IsWeylAntisymm ε ((-l).rootProd Ne ^ N * alternant ε κ).coeff := by sorry

lemma isConeSeriesMultiple_pow_mul_alternant {ε : n → ℤˣ} (l : HCParam ε) {κ : n → ℤ}
    (hκ : κ.Injective) (N : ℕ) :
    IsConeSeriesMultiple l κ ((-l).rootProd Ne ^ N) ((-l).rootProd Ne ^ N * alternant ε κ) := by sorry

lemma formalDegree_mul_kTypeNormSq_and_isOrbitalLaurent [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    l.formalDegree * l.compactForm.lowestKType.kTypeNormSq = 1 ∧
    IsOrbitalLaurent l ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1))
      ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)) := by sorry

theorem formalDegree_eq_weylDimensionPoly [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) : l.formalDegree = weylDimensionPoly l := by sorry

theorem integrable_dsCoeff_conj [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) {x : n → Circle} (x_inj : x.Injective) :
    MeasureTheory.Integrable fun g : USign ε ↦ l.dsCoeff (g⁻¹ * diagTorus ε x * g :) := by sorry

theorem neg_one_pow_mul_sum_integral_dsKernel [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) {x : n → Circle} (x_inj : x.Injective) :
    (-1) ^ #(oppositePairs ε) *
        ∑ σ : Perm n, ∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ) * g) =
      #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x)) := by sorry

theorem harish_chandra_degree_and_orbital {ε : n → ℤˣ} {l : HCParam ε} [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    l.formalDegree = weylDimensionPoly l ∧
    ∀ x : n → Circle, x.Injective →
      (-1) ^ #(oppositePairs ε) *
          ∑ σ : Perm n, ∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ) * g) =
        #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x)) := by sorry

end New.Orbital
