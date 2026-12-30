import Lib.Weil.Periods.BesselIntegral

open MeasureTheory Measure Subgroup QuotientGroup MulAction Set Pointwise ProbabilityTheory

namespace New.Seesaw

section Group

variable {H : Type*} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J))

variable (S A) in

noncomputable def coverMultiplicity (t : H ⧸ J) : ℕ :=
  (QuotientGroup.mk (s := A.subgroupOf S) '' {r : S | r⁻¹ • t ∈ T}).ncard

lemma coverMultiplicity_smul (p : S) (t : H ⧸ J) :
    coverMultiplicity S A T (p • t) = coverMultiplicity S A T t := by sorry

lemma exists_index_dvd_pow_of_pow_mem {G : Type*} [Group G] {K : Subgroup G} [K.FiniteIndex]
    {q n : ℕ} (h_pow : ∀ g : G, g ^ q ^ n ∈ K) :
    ∃ j : ℕ, K.index ∣ q ^ j := by sorry

lemma coverMultiplicity_eq_index_stabilizer {C : Set (H ⧸ J)} (hC : InjOn (orbit S) C)
    (hT : ∀ t : H ⧸ J, t ∈ T ↔ ∃ p : S, ↑p ∈ A ∧ p⁻¹ • t ∈ C) {t : H ⧸ J} (ht : t ∈ C) :
    coverMultiplicity S A T t = ((A.subgroupOf S).subgroupOf (stabilizer S t)).index := by sorry

lemma measure_union_cosets [MeasurableSpace H] [MeasurableMul H] {μ : Measure H}
    [IsMulLeftInvariant μ] (hJ : MeasurableSet (J : Set H)) {s : Set (H ⧸ J)} (hs : ncard s ≠ 0) :
    μ (QuotientGroup.mk (s := J) ⁻¹' s) = s.ncard * μ J := by sorry

end Group

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

lemma exists_index_stabilizer_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A] (hJA : J ≤ A)
    {x : Gf E ι} {q n : ℕ} (hx : ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A) :
    ∃ j : ℕ, ((A.subgroupOf S).subgroupOf (stabilizer S (x : Gf E ι ⧸ J))).index ∣ q ^ j := by sorry

lemma exists_finset_coverMultiplicity_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J]
    (hJA : J ≤ A) {D : Set (Gf E ι)} {q : ℕ} {B : Subgroup (Gf E ι)} (hD_compact : IsCompact D)
    {W : Gf E ι → Prop} (hAB : A ≤ B)
    (hD_mem_pow : ∀ x ∈ D, x ∈ B ∧ ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A)
    (hW_orbit : ∀ x : Gf E ι, W x → ∃ r ∈ S, r * x ∈ D) :
    ∃ T : Finset (Gf E ι ⧸ J),
      (∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) ∧
      (∀ ⦃x : Gf E ι⦄, ↑x ∈ T → x ∈ B) ∧
      ∀ x : Gf E ι, ↑x ∈ T ∨ W x → ∃ j : ℕ, coverMultiplicity S A T x ∣ q ^ j := by sorry

lemma lintegral_indicator_inv_coverMultiplicity {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {η : Measure S} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf S) = 1)
    (hT : ∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) (t : Gf E ι ⧸ J) :
    ∫⁻ u : S, (indicator T (fun x : Gf E ι ⧸ J ↦ (coverMultiplicity S A T x : NNReal)⁻¹) (u⁻¹ • t) :
      NNReal) ∂η =
      {x : Gf E ι ⧸ J | coverMultiplicity S A T x ≠ 0}.indicator 1 t := by sorry

lemma integral_indicator_smul_quotient {J : Subgroup (Gf E ι)} [hJ : IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (c : Gf E ι ⧸ J → NNReal) (b : Gf E ι ⧸ J → ℂ) :
    ∫ g : Gf E ι, indicator T c (g : Gf E ι ⧸ J) • b g =
      (stdLevelIndex J : ℂ)⁻¹ * ∑ t ∈ T, c t * b t := by sorry

end Levels

section Bessel

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

omit [Fintype X] in

lemma lintegral_besselGroup_cutoff_mul {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1) (η : Measure Y.besselFin)
    [SFinite η] [IsMulLeftInvariant η] {φ : Gf E ι → ENNReal} (hφ : Measurable φ) (t : G E ε) :
    ∫⁻ r : Y.besselGroup, (∫⁻ u : Y.besselFin, β ((r * t : G E ε).1, u) ∂η) * φ (r * t : G E ε).2
        ∂haar =
      ∫⁻ u : Y.besselFin, φ ((u : Gf E ι)⁻¹ * t.2) ∂η := by sorry

lemma integral_quotMeasure_eq_integral_withDensity {w : G E ε → ENNReal} (hw : Measurable w)
    {U : Set (G E ε)} (hU : MeasurableSet U)
    (h_orbit : ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t)
    {f : G E ε → ℂ} (hf_meas : Measurable f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.quotMeasure) (hf_supp : ∀ g : G E ε, g ∉ U → f g = 0) :
    ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
      ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w := by sorry

lemma integral_withDensity_mul_eq_mul {α : GInf E ε → ENNReal} (hα : Measurable α)
    {ψ : Gf E ι → NNReal} (hψ : Measurable ψ) (a : GInf E ε → ℂ) (b : Gf E ι → ℂ) :
    ∫ t : G E ε, a t.1 * b t.2 ∂volume.withDensity (fun g : G E ε ↦ α g.1 * ψ g.2) =
      (∫ g : GInf E ε, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g := by sorry

lemma _root_.New.Grading.exists_integral_eq_sum_over_cut (A : Subgroup (Gf E ι)) [hA : IsLevel A]
    (a : GInf E ε → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι)} [IsLevel J] {T : Finset (Gf E ι ⧸ J)} {f : G E ε → ℂ}
      (b : Gf E ι ⧸ J → ℂ) (_hf_cont : Continuous f) (_hf_rat : Y.ratBessel.FixesLeft f)
      (_hf_int : Integrable f Y.ratBessel.quotMeasure)
      (_hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T)
      (_hf_supp : ∀ g : G E ε, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0)
      (_h_period : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
        stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
        κ * ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t := by sorry

end Bessel

end New.Seesaw
