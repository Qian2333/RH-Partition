import Lib.DiscreteSeries.Theta.FockDualPair

noncomputable section

section JointHarmonicUnique

open Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

@[local grind .] theorem DiscreteSeries.int_unit_val_eq_one_or_neg_one (x : ℤˣ) :
    (x : ℤ) = 1 ∨ (x : ℤ) = -1 := by sorry

open MvPolynomial Finset InnerProductSpace ComplexOrder Fischer Fock Int Units DiscreteSeries
  FockDualPair

@[local grind .] theorem HCParam.HasGap.two_mul_relWeight {h : ℕ} (r : R) (hg : l.HasGap h) :
    2 * T.relWeight l r = l r + ∑ j : R, ε r * ε j * (l j - l r).sign -
      (2 * T.rowShift - (card C - ∑ c : C, (T.varSign (r, c) : ℤ))) := by sorry

theorem IsMatch.hasLargeGap [Fintype ι] (hm : IsMatch T l l') {A : ℕ} (hA : A ≤ Fintype.card ι) :
    l.HasLargeGap A := by sorry

theorem IsMatch.col_eq_of_isMatchedPair (hm : IsMatch T l l') {r : R} {c d : C}
    (hc : T.IsMatchedPair l l' r c) (hd : T.IsMatchedPair l l' r d) : c = d := by sorry

theorem IsMatch.row_eq_of_isMatchedPair (hm : IsMatch T l l') {a r : R} {c : C}
    (ha : T.IsMatchedPair l l' a c) (hr : T.IsMatchedPair l l' r c) : a = r := by sorry

theorem IsMatch.sum_cols_le_sum_rows (hm : IsMatch T l l') (F : R → ℤ) (G : C → ℤ)
    (h_matched : ∀ (r : R) (c : C), T.IsMatchedPair l l' r c → G c ≤ F r)
    (h_rows : ∀ r : R, |T.centredParam l r| < card R - card C → 0 ≤ F r)
    (h_cols : ∀ c : C, |T.swap.centredParam l' c| < card C - card R → G c ≤ 0) :
    ∑ c : C, G c ≤ ∑ r : R, F r := by sorry

theorem IsMatch.relWeight_eq_neg (hm : IsMatch T l l') {r : R} {c : C}
    (hrc : T.IsMatchedPair l l' r c) :
    T.relWeight l r = -T.swap.relWeight l' c := by sorry

theorem IsMatch.sign_mul_relWeight_nonneg (hm : IsMatch T l l') (r : R) (s : ℤˣ)
    (hr : card C - card R < (s : ℤ) * T.centredParam l r) :
    0 ≤ s * T.relWeight l r := by sorry

theorem DiscreteSeries.polarisation_one_eq_of_lt [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ}
    (h_prim : T.oscRows.IsCompactPrimitive l P) {a b : R} (hab : ε a = ε b) (h_lt : l b < l a) :
    T.polarisation P a b 1 = T.polarisation P b a (-1) := by sorry

theorem DiscreteSeries.inner_polarisation_eq_zero [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ} (hl : l.Injective)
    (h_prim : T.oscRows.IsCompactPrimitive l P) (h_harm : T.swap.IsLaplaceHarmonic P) (s : ℤˣ)
    {a b : R} (hab : ε a = ε b) :
    ⟪T.polarisation P b a (-s), T.polarisation P a b s⟫_ℂ = 0 := by sorry

theorem DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ} (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) {s : ℤˣ} {a b : R} (hab : ε a = ε b)
    (h_lt : s * l b < s * l a) :
    T.polarisation P a b s = 0 := by sorry

theorem DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive [DecidableEq R]
    [DecidableEq C] [Fintype ι] {P : MvPolynomial ι ℂ}
    (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) {s : ℤˣ} {a : R}
    (h_wt : T.oscRows.E a a P = (l.lowestKType a : ℂ) • P) (h_nonneg : 0 ≤ s * T.relWeight l a) :
    T.polarisation P a a s = ((s * T.relWeight l a : ℤ) : ℂ) • P ∧
      ∀ c : C, T.varSign (a, c) = -s → pderiv (T.varEquiv (a, c)) P = 0 := by sorry

theorem DiscreteSeries.polarisation_eq_of_isCompactPrimitive [DecidableEq R] [DecidableEq C]
    [Fintype ι] {P : MvPolynomial ι ℂ}
    (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) (a : R) (s : ℤˣ) :
    (∀ b : R, ε a = ε b → s * l b < s * l a → T.polarisation P a b s = 0) ∧
      (T.oscRows.E a a P = (l.lowestKType a : ℂ) • P → 0 ≤ s * T.relWeight l a →
        T.polarisation P a a s = ((s * T.relWeight l a : ℤ) : ℂ) • P ∧
          ∀ c : C, T.varSign (a, c) = -s → pderiv (T.varEquiv (a, c)) P = 0) := by sorry

omit [Fintype R] in

theorem FockDualPair.IsTermwiseHarmonic.isLaplaceHarmonic {Φ : MvPolynomial ι ℂ}
    (hΦ : T.IsTermwiseHarmonic Φ) : T.IsLaplaceHarmonic Φ := by sorry

lemma FockDualPair.IsJointHighest.isPreJointHarmonic [DecidableEq R] [DecidableEq C] [Fintype ι]
    {Φ : MvPolynomial ι ℂ} {ν : C → ℤ} (hΦ : T.IsJointHighest l l' Φ l.lowestKType ν) :
    T.IsPreJointHarmonic l l' Φ := by sorry

theorem FockDualPair.IsPreJointHarmonic.sub_smul [DecidableEq R] [DecidableEq C] [Fintype ι]
    {P Q : MvPolynomial ι ℂ} {c : ℂ}
    (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) (h_ne : P ≠ c • Q) :
    T.IsPreJointHarmonic l l' (P - c • Q) := by sorry

noncomputable def FockDualPair.matchingPoint (T : FockDualPair ε ε' ι) (l : HCParam ε)
    (l' : HCParam ε') (i : ι) : ℂ :=
  if T.IsMatchedPair l l' (T.varEquiv.symm i).1 (T.varEquiv.symm i).2 then 1 else 0

theorem FockDualPair.matchingPoint_ne_zero_iff (r : R) (c : C) :
    T.matchingPoint l l' (T.varEquiv (r, c)) ≠ 0 ↔ T.IsMatchedPair l l' r c := by sorry

inductive DiscreteSeries.IsEigenDirection (F : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : Prop

  | intro (κ : Type) (S : Finset κ) (a b : κ → ι) (j : κ) (μ : ℂ)
      (mem : j ∈ S) (direction_eq : b j = i) (ne_zero_iff : ∀ k : κ, x (a k) ≠ 0 ↔ k = j)
      (eigen : ∑ k ∈ S, X (a k) * pderiv (b k) F = μ • F) : DiscreteSeries.IsEigenDirection F x i

theorem DiscreteSeries.bind₁_X_add_C_pderiv {τ : Type*} (x : τ → ℂ) (G : MvPolynomial τ ℂ) (i : τ) :
    bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) (pderiv i G) =
      pderiv i (bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) G) := by sorry

theorem DiscreteSeries.coeff_zero_bind₁_X_add_C {τ : Type*} (x : τ → ℂ) (G : MvPolynomial τ ℂ) :
    (bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) G).coeff 0 = eval x G := by sorry

theorem DiscreteSeries.exists_not_isEigenDirection {F : MvPolynomial ι ℂ} {x : ι → ℂ}
    (hF : F ≠ 0) (hx : eval x F = 0) :
    ∃ i : ι, pderiv i F ≠ 0 ∧ ¬IsEigenDirection F x i := by sorry

theorem IsMatch.lt_or_exists_isMatchedPair (hm : IsMatch T l l') (r : R) (c : C) {s : ℤˣ}
    (hs : T.varSign (r, c) = s) :
    card C - card R < -(s : ℤ) * T.centredParam l r ∨
      (card C - card R < (s : ℤ) * T.centredParam l r ∧ T.IsMatchedPair l l' r c) ∨
      (∃ d : C, ε' d = ε' c ∧ s * l' d < s * l' c ∧ T.IsMatchedPair l l' r d) ∨
      ∃ a : R, ε a = ε r ∧ s * l r < s * l a ∧ T.IsMatchedPair l l' a c := by sorry

theorem IsMatch.isEigenDirection_of_polarisation (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    {a r : R} {c : C} {μ : ℂ} (hac : T.IsMatchedPair l l' a c)
    (h_eigen : T.polarisation F a r (T.varSign (r, c)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by sorry

theorem IsMatch.isEigenDirection_of_swap_polarisation (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    {r : R} {c d : C} {μ : ℂ} (hrd : T.IsMatchedPair l l' r d)
    (h_eigen : T.swap.polarisation F d c (T.swap.varSign (c, r)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by sorry

variable [DecidableEq R] [DecidableEq C] [Fintype ι]

theorem IsMatch.eval_matchingPoint_ne_zero (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    (hF : T.IsPreJointHarmonic l l' F) :
    eval (T.matchingPoint l l') F ≠ 0 := by sorry

theorem IsMatch.unique (hm : IsMatch T l l') {P Q : MvPolynomial ι ℂ}
    (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) :
    ∃ c : ℂ, P = c • Q := by sorry

theorem IsJointHarmonic.exists_eq_smul_of_row_weight {Φ P : MvPolynomial ι ℂ}
    (hΦ : IsJointHarmonic T l l' Φ) (h_harmonic : T.IsTermwiseHarmonic P)
    (h_harmonic_swap : T.swap.IsTermwiseHarmonic P)
    (h_rows : l.IsKHighest T.oscRows l.lowestKType P)
    (h_cols : T.swap.oscRows.IsCompactPrimitive l' P) :
    ∃ c : ℂ, P = c • Φ := by sorry

theorem IsJointHarmonic.exists_eq_smul_of_column_weight {Φ P : MvPolynomial ι ℂ}
    (hΦ : IsJointHarmonic T l l' Φ) (h_harmonic : T.IsTermwiseHarmonic P)
    (h_harmonic_swap : T.swap.IsTermwiseHarmonic P)
    (h_rows : T.oscRows.IsCompactPrimitive l P)
    (h_cols : l'.IsKHighest T.swap.oscRows l'.lowestKType P) :
    ∃ c : ℂ, P = c • Φ := by sorry

end New

end JointHarmonicUnique

end
