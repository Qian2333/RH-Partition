import Lib.ClassField.HeckeL.EulerProduct
import Lib.ClassField.HeckeL.IdelicThetaSum
import Lib.General.Analysis.HolomorphicIntegrals

noncomputable section

section HeckeContinuation

open NumberField Complex MeasureTheory Valued Function IsDedekindDomain

namespace New

variable {K : Type*} [Field K] [NumberField K] {ψ : (𝔸f K)ˣ →* ℂˣ}

lemma CharUnramifiedAt.apply_locIdele_eq_zpow {w : FinPlace K} (hψ : CharUnramifiedAt ψ w)
    (x : (LocField w)ˣ) :
    ψ (locIdele w x) = ψ (locIdele w (uniformizer w)) ^ (-(v x.val).log) := by sorry

lemma measureReal_idelesUnitOff_empty_inter_ne_zero (μ : Measure (𝔸f K)ˣ) [μ.IsHaarMeasure]
    {V : Set (𝔸f K)ˣ} (hV : IsOpen V) (hV_one : 1 ∈ V) :
    μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) ≠ 0 := by sorry

theorem _root_.MeasureTheory.integral_tsum_mul_indicator_mul_left_of_hasSum {G ι : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [Countable ι] {W : Set G} (hW : MeasurableSet W) (hW_vol : μ.real W ≠ 0) {c : ι → ℂ} {a : ℂ}
    (hc : HasSum c a) (t : ι → G) :
    ∫ x : G, ∑' i : ι, c i * W.indicator 1 (t i * x) ∂μ = a * μ.real W := by sorry

open scoped Classical in
open Real HeightOneSpectrum Set in

private lemma mul_finIdeleAbs_rpow_locIdele_uniformizer_mul {S : Set (FinPlace K)} {f : (𝔸f K)ˣ → ℂ}
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x)
    {χ : Ideal (𝓞 K) →* ℂ} (hχ_prime : ∀ w : FinPlace K, χ w.asIdeal = heckeCoeff ψ S w)
    (s : ℝ) (w : FinPlace K) {x : (𝔸f K)ˣ} (hx : x.val ∈ Ô K)
    (hx_unif : (locIdele w (uniformizer w) * x).val ∈ Ô K) :
    f (locIdele w (uniformizer w) * x) * ψ (locIdele w (uniformizer w) * x) *
        (finIdeleAbs (locIdele w (uniformizer w) * x) ^ s : ℝ) =
      χ w.asIdeal * w.q ^ (-s : ℂ) * (f x * ψ x * (finIdeleAbs x ^ s : ℝ)) := by sorry

open HeightOneSpectrum FractionalIdeal in

private lemma exists_eq_coeIdeal_of_count_nonneg {J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
    (hJ : J ≠ 0) (h_count : ∀ w : FinPlace K, 0 ≤ count K w J) :
    ∃ I : Ideal (𝓞 K), J = I := by sorry

private lemma exists_divisor_eq_coeIdeal_of_supp {K : Type*} [Field K] [NumberField K]
    {d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ}
    (hd_count : ∀ (a : (𝔸f K)ˣ) (w : FinPlace K),
      Valued.v (a.val w) ≤ 1 ↔ 0 ≤ FractionalIdeal.count K w (d a).val)
    {S : Set (FinPlace K)} {x : (𝔸f K)ˣ}
    (hx_integral : ∀ w : FinPlace K, w ∉ S → Valued.v (x.val w) ≤ 1)
    (hx_unit : ∀ w : FinPlace K, w ∈ S → Valued.v (x.val w) = 1) :
    ∃ I : Ideal (𝓞 K), (d x).val = (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by sorry

namespace IsHeckeOfType

variable [PlaceEmbedding K] {n : InfinitePlace K → ℤ} {S : Set (FinPlace K)}
  (h : IsHeckeOfType ψ n) (hS : S.Finite)

attribute [local fun_prop] Continuous.rpow_const

private lemma isOpen_ker (hψ : IsHeckeOfType ψ n) : ψ.ker.IsOpen := by sorry

private lemma apply_principalIdele_mul_prod_eq_one (hψ : IsHeckeOfType ψ n) (x : Kˣ) :
    (ψ (principalIdele x) : ℂ) * ∏ w : InfinitePlace K, (Φ w x.val / ‖Φ w x‖) ^ n w = 1 := by sorry

lemma norm_eq_one (hψ : IsHeckeOfType ψ n) (x : (𝔸f K)ˣ) : ‖(ψ x).val‖ = 1 := by sorry

lemma norm_heckeCoeff_le (hψ : IsHeckeOfType ψ n) (v : FinPlace K) : ‖heckeCoeff ψ S v‖ ≤ 1 := by sorry

lemma pow (hψ : IsHeckeOfType ψ n) (d : ℕ) : IsHeckeOfType (ψ ^ d) (d • n) := by sorry

lemma ne_one (hψ : IsHeckeOfType ψ n) [IsCMField K] (hn : n ≠ 0) : ψ ≠ 1 := by sorry

open HeightOneSpectrum UniqueFactorizationMonoid in

lemma exists_monoidHom_asIdeal_eq_heckeCoeff (hψ : IsHeckeOfType ψ n) (S : Set (FinPlace K)) :
    ∃ χ : Ideal (𝓞 K) →* ℂ, χ ⊥ = 0 ∧
      (∀ w : FinPlace K, χ w.asIdeal = heckeCoeff ψ S w) ∧ ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1 := by sorry

open scoped Classical in
open Real HeightOneSpectrum UniqueFactorizationMonoid FractionalIdeal Set in

lemma integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul (hψ : IsHeckeOfType ψ n)
    (S : Set (FinPlace K)) (f : (𝔸f K)ˣ → ℂ) (V : Set (𝔸f K)ˣ) (μ : Measure (𝔸f K)ˣ)
    [μ.IsHaarMeasure] (hV : IsOpen V) (hV_one : 1 ∈ V)
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_units : ∀ u : (𝔸f K)ˣ, u ∈ idelesUnitOff ∅ → f u * ψ u = if u ∈ V then 1 else 0)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x) :
    ∀ s : ℝ, 1 < s →
      Integrable (fun x : (𝔸f K)ˣ ↦ f x * ψ x * (finIdeleAbs x ^ s : ℝ)) μ ∧
        ∫ x : (𝔸f K)ˣ, f x * ψ x * (finIdeleAbs x ^ s : ℝ) ∂μ =
          eulerProd (heckeCoeff ψ S) s * μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) := by sorry

open scoped Classical in

lemma tate_integral (hψ : IsHeckeOfType ψ n) (S : Set (FinPlace K)) (f : (𝔸f K)ˣ → ℂ)
    (V : Set (𝔸f K)ˣ) (μ : Measure (𝔸f K)ˣ) [μ.IsHaarMeasure] (hV : IsOpen V) (hV_one : 1 ∈ V)
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_units : ∀ u : (𝔸f K)ˣ, u ∈ idelesUnitOff ∅ → f u * ψ u = if u ∈ V then 1 else 0)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x) :
    μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) ≠ 0 ∧
      ∀ s : ℝ, 1 < s →
        Integrable (fun x : (𝔸f K)ˣ ↦ f x * ψ x * (finIdeleAbs x ^ s : ℝ)) μ ∧
          ∫ x : (𝔸f K)ˣ, f x * ψ x * (finIdeleAbs x ^ s : ℝ) ∂μ =
            eulerProd (heckeCoeff ψ S) s * μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) := by sorry

open InfinitePlace Pi in

lemma exists_continuousAlgHom_mixedEmbedding_eq (w : InfinitePlace K) :
    ∃ p : mixedEmbedding.mixedSpace K →A[ℝ] ℂ, ∀ x : K, p (mixedEmbedding K x) = Φ w x := by sorry

open Units in

lemma exists_level (hψ : IsHeckeOfType ψ n) :
    ∃ d : (𝔸f K)ˣ, ∀ y : (𝔸f K)ˣ, d * (y.val - 1) ∈ Ô K →
      y.val ∈ Ô K ∧ (y ∈ idelesUnitOff ∅ → ψ y = 1) := by sorry

open InfinitePlace Units Real ZetaIntegral Module DFunLike in

lemma exists_idele_character (hψ : IsHeckeOfType ψ n) (hψ_ne : ψ ≠ 1) :
    ∃ X : (mixedEmbedding.mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ,
      (∀ γ : principalIdeles K, X γ = 1) ∧
      (∀ (t : (mixedEmbedding.mixedSpace K)ˣ) (a : (𝔸f K)ˣ), X (t, a) = X (t, 1) * ψ a) ∧
      Continuous (fun t : (mixedEmbedding.mixedSpace K)ˣ ↦ X (t, 1)) ∧
      ∃ c : (mixedEmbedding.mixedSpace K)ˣ × (𝔸f K)ˣ, ideleModule c = 1 ∧ X c ≠ 1 := by sorry

open scoped Classical in
omit [PlaceEmbedding K] in
open Units Real ZetaIntegral in

lemma exists_radius_tent_integral_ne_zero {χ : (mixedEmbedding.mixedSpace K)ˣ → ℂ}
    (hχ_cont : Continuous χ) (hχ_one : χ 1 = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ρ ≤ r,
      (∀ s : ℝ, Integrable (fun t : (mixedEmbedding.mixedSpace K)ˣ ↦
        max (ρ - dist t.val 1) 0 * χ t * (ideleModule (t, 1) ^ s : ℝ)) .haar) ∧
      (0 < ρ → ∫ t : (mixedEmbedding.mixedSpace K)ˣ,
        max (ρ - dist t.val 1) 0 * χ t * (ideleModule (t, 1) ^ (1 : ℝ) : ℝ) ∂.haar ≠ 0) := by sorry

open NumberField.mixedEmbedding (mixedSpace)

private theorem _root_.Valuation.map_eq_one_of_one_lt_of_mul_map_sub_one_le {R Γ₀ : Type*}
    [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {a x : R} (ha : 1 < v a)
    (h_mul : v a * v (x - 1) ≤ 1) : v x = 1 := by sorry

private theorem _root_.Valuation.mul_map_sub_one_le_one_of_map_le_one {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {a x : R} (ha : v a ≤ 1)
    (hx : v x ≤ 1) : v a * v (x - 1) ≤ 1 := by sorry

open Valuation ZetaIntegral in

lemma exists_level_tate_integral (h : IsHeckeOfType ψ n) :
    ∃ (d : (𝔸f K)ˣ) (T : Finset (FinPlace K)) (κ : ℂ), κ ≠ 0 ∧ ∀ s : ℝ, 1 < s →
      Integrable (fun x : (𝔸f K)ˣ ↦
        (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)) .haar ∧
      ∫ x : (𝔸f K)ˣ, (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ) ∂.haar =
        eulerProd (heckeCoeff ψ T) s * κ := by sorry

omit [PlaceEmbedding K] in
open Units ZetaIntegral in

lemma integral_tsum_adelicTent_eq_mul [DiscreteTopology (principalIdeles K)]
    {X : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ} (hX_principal : ∀ γ : principalIdeles K, X γ = 1)
    {ρ s : ℝ} {d : (𝔸f K)ˣ} {A : (mixedSpace K)ˣ → ℂ} {B : (𝔸f K)ˣ → ℂ}
    (hA : Integrable A .haar) (hB : Integrable B .haar)
    (h_split : ∀ a : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      A a.fst * B a.snd = X a * adelicTent ρ d (a.map val val) * (ideleModule a ^ s : ℝ))
    {g : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hg : ideleModule g = 1) :
    Integrable (fun a : (mixedSpace K)ˣ × (𝔸f K)ˣ ↦ X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ)) ((principalIdeles K).quotMeasure (Measure.haar.prod .haar)) ∧
      ∫ a : (mixedSpace K)ˣ × (𝔸f K)ˣ, X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ) ∂(principalIdeles K).quotMeasure (Measure.haar.prod .haar) =
      (∫ t : (mixedSpace K)ˣ, A t ∂.haar) * ∫ x : (𝔸f K)ˣ, B x ∂.haar := by sorry

open scoped Classical in
omit [PlaceEmbedding K] in
open Units Real ZetaIntegral in

private lemma integral_tsum_adelicTent_eq_integral_mul [DiscreteTopology (principalIdeles K)]
    {X : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ} (hX_principal : ∀ γ : principalIdeles K, X γ = 1)
    (hX_split : ∀ (t : (mixedSpace K)ˣ) (x : (𝔸f K)ˣ), X (t, x) = X (t, 1) * ψ x)
    {ρ s : ℝ} {d : (𝔸f K)ˣ} {I : ℂ}
    (hA : Integrable (fun t : (mixedSpace K)ˣ ↦
      max (ρ - dist t.val 1) 0 * X (t, 1) * (ideleModule (t, 1) ^ s : ℝ)) .haar)
    (hB : Integrable (fun x : (𝔸f K)ˣ ↦
      (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)) .haar)
    (hB_eq : ∫ x : (𝔸f K)ˣ, (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)
      ∂.haar = I)
    {g : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hg : ideleModule g = 1) :
    Integrable (fun a : (mixedSpace K)ˣ × (𝔸f K)ˣ ↦ X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ)) ((principalIdeles K).quotMeasure (Measure.haar.prod .haar)) ∧
      ∫ a : (mixedSpace K)ˣ × (𝔸f K)ˣ, X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ) ∂(principalIdeles K).quotMeasure (Measure.haar.prod .haar) =
      (∫ t : (mixedSpace K)ˣ,
        max (ρ - dist t.val 1) 0 * X (t, 1) * (ideleModule (t, 1) ^ s : ℝ) ∂.haar) * I := by sorry

private theorem _root_.MeasureTheory.hasFiniteIntegral_mul_sub_mul_rpow_of_abs_sub_le
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {N : G → ℝ} (hN_pos : ∀ a : G, 0 < N a)
    {u : G → ℂ} {θ₁ θ₂ φ₁ φ₂ : G → ℝ} {C δ σ : ℝ}
    (h₁ : Integrable (fun a : G ↦ u a * φ₁ a * (N a ^ (σ + δ) : ℝ)) μ)
    (h₂ : Integrable (fun a : G ↦ u a * φ₂ a * (N a ^ (σ + δ) : ℝ)) μ)
    (h_le : ∀ a : G, |θ₁ a - θ₂ a| ≤ C * N a ^ δ * (|φ₁ a| + |φ₂ a|)) :
    HasFiniteIntegral (fun a : G ↦ u a * ((θ₁ a : ℂ) - θ₂ a) * (N a ^ σ : ℝ)) μ := by sorry

private theorem _root_.abs_sub_le_mul_rpow_of_forall_exists_abs_sub_le {G : Type*}
    {N θ φ : G → ℝ} {C δ : ℝ}
    (h_approx : ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : G, N b = l → |i - θ b| ≤ C * l ^ δ * |φ b|)
    {a b : G} (ha_pos : 0 < N a) (h_eq : N b = N a) :
    |θ a - θ b| ≤ C * N a ^ δ * (|φ a| + |φ b|) := by sorry

open Units Real ZetaIntegral in

lemma exists_analyticAt_one_mul_eulerProd (h : IsHeckeOfType ψ n) (hψ_ne : ψ ≠ 1) :
    ∃ (T : Finset (FinPlace K)) (F G : ℝ → ℂ), AnalyticAt ℝ F 1 ∧ AnalyticAt ℝ G 1 ∧ G 1 ≠ 0 ∧
      ∀ s : ℝ, 1 < s → F s = G s * eulerProd (heckeCoeff ψ T) s := by sorry

lemma exists_analyticAt_one_eulerProd (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ∃ F : ℝ → ℂ, AnalyticAt ℝ F 1 ∧
      ∀ᶠ s : ℝ in nhds 1, 1 < s → F s = eulerProd (heckeCoeff ψ S) s := by sorry

lemma continuousOn_eulerProd (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ContinuousOn (eulerProd (heckeCoeff ψ S)) (Set.Ici 1) := by sorry

lemma exists_hasPrimeDensity_neg_natCast (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ∃ m : ℕ, (m = 0 → ∀ s : ℝ, 1 ≤ s → eulerProd (heckeCoeff ψ S) s ≠ 0) ∧
      HasPrimeDensity (heckeCoeff ψ S) (-m) := by sorry

lemma exists_hasPrimeDensity (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ContinuousOn (eulerProd (heckeCoeff ψ S)) (Set.Ici 1) ∧
      ∃ m : ℕ, (m = 0 → ∀ s : ℝ, 1 ≤ s → eulerProd (heckeCoeff ψ S) s ≠ 0) ∧
        HasPrimeDensity (heckeCoeff ψ S) (-m) := by sorry

lemma eulerProd_ne_zero (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_sq : ψ ^ 2 ≠ 1) {s : ℝ}
    (hs : 1 ≤ s) : eulerProd (heckeCoeff ψ S) s ≠ 0 := by sorry

end IsHeckeOfType

end New

end HeckeContinuation

end
