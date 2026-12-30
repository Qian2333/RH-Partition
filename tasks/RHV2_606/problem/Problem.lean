import Lib.SiegelWeil.Formula.LagrangianZeroTerms
import Lib.Weil.DualPair.ThetaIntegrals

section SiegelSets

namespace New.SiegelWeil

open ENNReal Matrix Space _root_.New.Core Splitting Finset Fintype Set MonoidHom Int G
  Subsingleton Lagrangian
variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s}
  (T : Space E m t) (P : CompleteSplitting S p)

@[local simp]
lemma radicalElement_eq_conj_levi (a : GL p (𝔸 E)) (b : Matrix p p (𝔸 E)) :
    P.radicalElement 0 (a.val * (b * a.valᴴ)) = MulAut.conj (P.levi (a, 1))
      (P.radicalElement 0 b) := by sorry

lemma exists_compact_parabolic_normal_form :
    ∃ Ω : Set (Matrix p p (𝔸 E) × G E s),
      IsCompact Ω ∧
      ∀ (g : G E s) (γ : U S.J), ∃ (δ : U S.J) (x : p → ℤ), ∃ y : GL p E, ∃ ν : Matrix p p (𝔸 E),

        (ν, P.levi (dyadicDiag x, 1) * (P.radicalElement 0 ν)⁻¹ * S.ratEmbed δ⁻¹ * g) ∈ Ω ∧

        P.ActsOnFrame (S.ratEmbed (δ⁻¹ * γ)) (y.map toAdele).val := by sorry

seal Finset.sum in

lemma exists_siegel_set :
    ∃ Ω : Set (G E s), IsCompact Ω ∧ ∀ g : G E s, ∃ (γ : U S.J) (x : p → ℕ), ∃ κ ∈ Ω,
      g = S.ratEmbed γ * P.levi (dyadicDiag fun i : p ↦ x i, 1) * κ := by sorry

lemma tsum_div_two_pow_lt_top {ι : Type*} {exps : ι → p → ℕ} {d k N : ℕ} {C : ℝ≥0∞} (A : NNReal)
    (hd : d ≠ 0) (hk : 2 * Fintype.card p < k) (hC : C ≠ ∞)
    (fibre_le : ∀ x : p → ℕ,
      ((exps ⁻¹' {x}).encard : ℝ≥0∞) ≤
        C * ENNReal.ofReal ((2 ^ d) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * N) :
    ∑' L : ι, (A / ((2 ^ d) ^ ∑ i : p, exps L i) ^ k : ℝ≥0∞) < ∞ := by sorry

omit [WeilData E] in

lemma exists_mul_k_apply_ne_zero (δ : U S.J) (j : p) :
    ∃ i : n, (δ.val.val * P.k) i j ≠ 0 := by sorry

lemma lagrangian_isometrySplitting_comp_eq (L : Lagrangian S) {γ δ : U S.J} {y : GL p E}
    (h_orth : L.chosenSplitting.kᴴ * S.J * (γ.val.val * P.k) = 0)
    (h_frame : γ.val.val * P.k = δ.val.val * (P.k * y.val)) :
    CompleteSplitting.lagrangian ((isometrySplitting δ).comp P) = L := by sorry

open Pointwise in

lemma exists_summable_zeroTerm_bound (hm : 2 * Fintype.card p < Fintype.card m) :
    ∃ c : Lagrangian S → ℝ,
      Summable c ∧
      ∀ (x : p → ℕ) (L : Lagrangian S),
        ‖Lagrangian.zeroTerm T L ∘L normalisedTorus T P x‖ ≤ c L := by sorry

end New.SiegelWeil

end SiegelSets

section SiegelWeilFormula

open Set Matrix MeasureTheory Filter Fintype New Core Space Splitting SiegelWeil.Lagrangian Metric
  Subsingleton

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : Space E n s} (T : Space E m t) (P : SiegelWeil.CompleteSplitting S p)

omit [WeilData E] in

lemma New.SiegelWeil.lCoord_mul_levi_dyadicDiag {n₁ : Type} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) (x : p → ℕ) :
    D₁.lCoord * (P.levi (dyadicDiag (x ·), 1)).adeleMatrix =
      star (twoAtInfinity E ^ x ι)⁻¹.val • D₁.lCoord := by sorry

lemma New.SiegelWeil.tendsto_integral_theta_zeroTerm_sub
    (hm : 2 * card p < card m) {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
    {S₁ : Space E n₁ s₁} {ι : p} (D₁ : S.Splitting S₁ Unit)
    (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        ∫ h : G E t, θ (S₁.hom T)
            (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm (normalisedTorus T P z.1 z.2))) -
          θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2)) ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by sorry

lemma New.SiegelWeil.tendsto_zeroTerm_of_notMem (hm : card m ≠ 0) {L : Lagrangian S} {ι : p}
    (hL_notMem : P.k.col ι ∉ L.val) {C : Set (𝒮 (S.hom T))} {R : ℝ}
    (h_norm_le : ∀ f ∈ C, ‖f‖ ≤ R) :
    Tendsto (fun z : (p → ℕ) × C ↦ Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2))
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by sorry

lemma New.SiegelWeil.bddAbove_norm_sub_tsum_norm_zeroTerm {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (h_inv : ∀ (γ : U S.J) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (S.ratEmbed γ, 1) f) = ℓ f)
    (h_lim : ∀ C : Set (𝒮 (S.hom T)), IsCompact C → ∀ ι : p,
      Tendsto (fun z : (p → ℕ) × C ↦ ℓ (normalisedTorus T P z.1 z.2))
        (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0))
    (h_summable : ∀ f : 𝒮 (S.hom T),
      Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L f‖)
    (f : 𝒮 (S.hom T)) :
    BddAbove
      (range fun g : G E s ↦
        ‖ℓ (splitWeil S T (g, 1) f)‖ -
          ∑' L : Lagrangian S,
            ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖) := by sorry

lemma New.SiegelWeil.exists_lagrangian_equiv_col_mem
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // P.k.col ι ∈ L.val},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L).val f =
          Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by sorry

lemma New.SiegelWeil.tendsto_tsum_zeroTerm_sub_integral_theta (hm : 2 * card p < card m)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_int : ∀ f : 𝒮 (S.hom T),
      Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure)
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι)
    (h_formula : ∀ f : 𝒮 (S₁.hom T),
      Integrable (fun h : G E t ↦ θ (S₁.hom T) (splitWeil S₁ T (1, h) f)) T.quotMeasure ∧
      ∫ h : G E t, θ (S₁.hom T) (splitWeil S₁ T (1, h) f) ∂T.quotMeasure =
        T.quotMeasure.real univ * ∑' L : Lagrangian S₁, Lagrangian.zeroTerm T L f)
    {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        T.quotMeasure.real univ *
            ∑' L : Lagrangian S, Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2) -
          ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2))
            ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by sorry

lemma New.SiegelWeil.integrable_theta_splitWeil (P : SiegelWeil.CompleteSplitting S p)
    (hm : 2 * card p < card m) (f : 𝒮 (S.hom T)) :
    Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure := by sorry

theorem New.SiegelWeil.siegel_weil (P : SiegelWeil.CompleteSplitting S p)
    (hm : 2 * card p < card m) :
    (Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L‖) ∧
    ∀ f : 𝒮 (S.hom T),
      Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure ∧
      ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) f) ∂T.quotMeasure =
        T.quotMeasure.real univ * ∑' L : Lagrangian S, Lagrangian.zeroTerm T L f := by sorry

end SiegelWeilFormula
