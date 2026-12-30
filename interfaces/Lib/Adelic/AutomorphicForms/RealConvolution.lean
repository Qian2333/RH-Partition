import Lib.Adelic.AutomorphicForms.Basic
import Lib.Adelic.QuotientMeasure.IwasawaUnfolding
import Lib.DiscreteSeries.Rigidity.KernelFixes

section RealConvolution

open MeasureTheory Finset Matrix.Norms.L2Operator CompactlySupported Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

noncomputable def bumpProduct (α : NumberField.InfinitePlace E → DiscreteSeries.Bumps s) :
    C_c(GInf E s, ℂ) where
  toFun x := ∏ w : NumberField.InfinitePlace E, (α w).val.val (x w)⁻¹
  continuous_toFun := by fun_prop
  hasCompactSupport' := HasCompactSupport.intro (isCompact_univ_pi fun w ↦ (α w).2.inv) (by
    grind [prod_eq_zero_iff, image_eq_zero_of_notMem_tsupport, Set.mem_inv])

theorem le_prod_opNorm [Nonempty n] (g : GInf E s) :
    1 ≤ ∏ w : NumberField.InfinitePlace E, ‖(g w).val.val‖ ∧
    ∀ w : NumberField.InfinitePlace E,
      ‖(g w).val.val‖ ≤ ∏ v : NumberField.InfinitePlace E, ‖(g v).val.val‖ := by sorry

structure IsCuspKernel (B : ℕ) (e : GInf E s → ℂ) extends IsIdempotentKernel e where

  integrable_moment :
      Integrable fun x : GInf E s ↦
        ‖e x‖ * (∏ w : NumberField.InfinitePlace E, ‖(x w).val.val‖) ^ (B + 1)

  exists_bump : ∃ α : GInf E s →C_c ℂ, ∀ y : GInf E s, ∫ x : GInf E s, α x * e (x⁻¹ * y) = e y

  decay : ∃ C : ℝ, ∀ x : GInf E s,
    ‖e x‖ * (∏ w : NumberField.InfinitePlace E, ‖(x w).val.val‖) ^ B ≤ C

theorem IsCuspKernel.star {B : ℕ} {e : GInf E s → ℂ} (he : IsCuspKernel B e) :
    IsCuspKernel B (star e) := by sorry

theorem isIdempotentKernel_typeKernel [Nonempty n] {l : NumberField.InfinitePlace E → n → ℤ}
    {B : ℕ} (h : ∀ w : NumberField.InfinitePlace E, (toHCParam s (l w)).HasLargeGap B) :
    IsIdempotentKernel (typeKernel (E := E) l s) := by sorry

seal Finset.univ in

theorem isCuspKernel_typeKernel [Nonempty n] {l : NumberField.InfinitePlace E → n → ℤ} {B : ℕ}
    (h : ∀ w : NumberField.InfinitePlace E, (toHCParam s (l w)).HasLargeGap B) :
    IsCuspKernel B (typeKernel (E := E) l s) := by sorry

@[simp]
theorem Space.formRep_apply (k : Gf E n) (y : V.Form α) (g : G E s) :
    V.formRep α k y g = y (g * (1, k)) := by sorry

lemma Space.mem_levelSpace_formRep_iff {J : Subgroup (Gf E n)} {y : V.Form α} :
    y ∈ levelSpace (V.formRep α) J ↔ HasLevel y J := by sorry

lemma hasLevel_realConv (K : OpenSubgroup (Gf E n)) (h_level : HasLevel F K) :
    HasLevel (realConv α F) K := by sorry

lemma norm_realConv_mul_sub_le (hF : IsBoundedMeasurable F) (hα : Integrable α) (g : G E s)
    (u : GInf E s) {C : ℝ} (_hC_nonneg : 0 ≤ C)
    (hC : ∀ x : GInf E s, α (u⁻¹ * x) ≠ α x → ‖F (g * (x, 1))‖ ≤ C) :
    ‖realConv α F (g * (u, 1)) - realConv α F g‖ ≤
      (∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) * C := by sorry

lemma tendsto_integral_norm_translate_sub (hα : Integrable α) :
    Filter.Tendsto (fun u : GInf E s ↦ ∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) (nhds 1) (nhds 0) := by sorry

lemma eventually_norm_realConv_sub_le (K : OpenSubgroup (Gf E n)) (hα : Integrable α) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ z : G E s in nhds 1, ∀ {F : G E s → ℂ} (C : ℝ), IsBoundedMeasurable F → HasLevel F K →
      ∀ g : G E s,
      (∀ x : GInf E s, α (z.1⁻¹ * x) ≠ α x → ‖F (g * (x, 1))‖ ≤ C) →
      ‖realConv α F (g * z) - realConv α F g‖ ≤ ε * ‖C‖ := by sorry

lemma integral_mul_realConv (hF : IsBoundedMeasurable F) (hα : Integrable α) {Z : Type*}
    [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {c : Z → ℂ} (hc : Integrable c ν)
    (j : Z → G E s) (hj : Measurable j := by fun_prop) :
    ∫ z : Z, c z * realConv α F (j z) ∂ν =
      ∫ x : GInf E s, α x * ∫ z : Z, c z * F (j z * (x, 1)) ∂ν := by sorry

theorem realConv_realConv (hF : IsBoundedMeasurable F) (hα : Integrable α) {p : GInf E s → ℂ}
    (hp : Integrable p) (a : GInf E s) :
    realConv α (fun g : G E s ↦ realConv p F (g * (a, 1))) =
      realConv (fun y : GInf E s ↦ ∫ x : GInf E s, α x * p ((x * a)⁻¹ * y)) F := by sorry

theorem IsCuspKernel.exists_realConv_realConv_eq {B : ℕ} {e : GInf E s → ℂ}
    (he : IsCuspKernel B e) :
    ∃ α : GInf E s →C_c ℂ,
      (∀ y : GInf E s, ∫ x : GInf E s, α x * e (x⁻¹ * y) = e y) ∧
      ∀ F : G E s → ℂ, IsBoundedMeasurable F → realConv α (realConv e F) = realConv e F := by sorry

theorem IsIdempotentKernel.realConv_translate_realConv (hα : IsIdempotentKernel α)
    (hF : IsBoundedMeasurable F) (x : GInf E s) (g : G E s) :
    realConv α (fun g' : G E s ↦ realConv α F (g' * (x, 1))) g =
      starRingEnd ℂ (α x) / α 1 * realConv α F g := by sorry

theorem Space.petersson_realConv_right (hF : IsBoundedMeasurable F) (hα : Integrable α)
    {F' : G E s → ℂ} (hF' : IsBoundedMeasurable F') :
    V.petersson F' (realConv α F) =
      ∫ x : GInf E s, α x * V.petersson F' fun g : G E s ↦ F (g * (x, 1)) := by sorry

theorem continuous_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (h_level : HasLevel F K) (hα : Integrable α) : Continuous (realConv α F) := by sorry

theorem Space.isAutomorphic_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (hF_rat : V.Γ.FixesLeft F) (hF_level : HasLevel F K) (hα : Integrable α) :
    V.IsAutomorphic (realConv α F) ∧ IsBoundedMeasurable (realConv α F) := by sorry

theorem Space.exists_form_eq_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (hF_rat : V.Γ.FixesLeft F) (hF_level : HasLevel F K) (hα : IsIdempotentKernel α) :
    ∃ y : levelSpace (V.formRep α) K.toSubgroup, (y.val : G E s → ℂ) = realConv α F := by sorry

end New

end RealConvolution

section Petersson

open MeasureTheory ComplexConjugate InnerProductSpace

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ} {F F' : G E s → ℂ} {B : ℕ}

lemma integral_comp_mul_right (x : G E s) (h_rat : V.Γ.FixesLeft F)
    (hF : Continuous F := by fun_prop) :
    ∫ g : G E s, F (g * x) ∂V.quotMeasure = ∫ g : G E s, F g ∂V.quotMeasure ∧
    (Integrable (fun g : G E s ↦ F (g * x)) V.quotMeasure ↔ Integrable F V.quotMeasure) := by sorry

theorem inner_eq_petersson (y y' : V.Form e) : ⟪y, y'⟫_ℂ = V.petersson y y' := by sorry

lemma IsAutomorphic.petersson_comp_mul_right (hF : V.IsAutomorphic F) (hF' : V.IsAutomorphic F')
    (x : G E s) :
    V.petersson (fun g : G E s ↦ F (g * x)) F' = V.petersson F (fun g : G E s ↦ F' (g * x⁻¹)) := by sorry

theorem inner_formRep (k : Gf E n) (y y' : V.Form e) :
    ⟪V.formRep e k y, V.formRep e k y'⟫_ℂ = ⟪y, y'⟫_ℂ := by sorry

@[simp]
theorem conj_petersson : conj (V.petersson F F') = V.petersson F' F := by sorry

theorem petersson_realConv_comm (he : IsIdempotentKernel e) (hF_aut : V.IsAutomorphic F)
    (hF_bdd : IsBoundedMeasurable F) (hF'_aut : V.IsAutomorphic F')
    (hF'_bdd : IsBoundedMeasurable F') :
    V.petersson F (realConv e F') = V.petersson (realConv e F) F' := by sorry

theorem IsForm.petersson_realConv (he : IsIdempotentKernel e) (hF : V.IsForm e F) {T : G E s → ℂ}
    (hT_aut : V.IsAutomorphic T) (hT_bdd : IsBoundedMeasurable T) :
    V.petersson F (realConv e T) = V.petersson F T := by sorry

theorem IsForm.conj (h : V.IsForm e F) : V.IsForm (star e) (star F) := by sorry

theorem IsForm.realConv_translate (he : IsCuspKernel B e) (h : V.IsForm e F) (x : GInf E s)
    (g : G E s) :
    ∫ z : GInf E s, e z * F (g * (z, 1) * (x, 1)) = conj (e x) / e 1 * F g := by sorry

theorem IsForm.petersson_real_translate (he : IsCuspKernel B e) (h : V.IsForm e F)
    (h' : V.IsForm e F') (x : GInf E s) :
    V.petersson F (fun g : G E s ↦ F' (g * (x, 1))) = conj (e x) / e 1 * V.petersson F F' := by sorry

theorem IsForm.petersson_realConv_realConv (he : IsCuspKernel B e) (h : V.IsForm e F)
    (h' : V.IsForm e F') {α β : GInf E s → ℂ} (hα : Integrable α) (hβ : Integrable β) :
    V.petersson (realConv α F) (realConv β F') =
      (∫ x : GInf E s, ∫ y : GInf E s, conj (α x) * β y * (conj (e (x⁻¹ * y)) / e 1)) *
        V.petersson F F' := by sorry

end New.Space

end Petersson

section Poincare

open MeasureTheory ENNReal New
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ}

theorem New.Space.exists_form_eq_tsum_of_fixesLeft (he : IsIdempotentKernel e)
    (K : OpenSubgroup (Gf E n)) {ι : Type*} [Countable ι] {W : ι → G E s → ℂ}
    (hW_meas : ∀ i : ι, Measurable (W i))
    (h_invariant : V.Γ.FixesLeft fun g : G E s ↦ ∑' i : ι, W i g)
    (h_level : HasLevel (fun g : G E s ↦ ∑' i : ι, W i g) K)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (h_le : ∀ g : G E s, ∑' i : ι, ‖W i g‖ₑ ≤ M) :
    ∃ y : levelSpace (V.formRep e) K.toSubgroup,
      (y.val : G E s → ℂ) = fun g : G E s ↦ ∑' i : ι, realConv e (W i) g := by sorry

theorem New.Space.exists_form_eq_tsum (he : IsIdempotentKernel e) (K : OpenSubgroup (Gf E n))
    {ι : Type*} [Countable ι] {W : ι → G E s → ℂ} (hW_meas : ∀ i : ι, Measurable (W i))
    {c : G E s → ℂ} (hc_level : HasLevel c K)
    (h_sum : ∀ g : G E s, ∑' γ : V.Γ, c (γ.val * g) = ∑' i : ι, W i g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h_le : ∀ g : G E s, ∑' i : ι, ‖W i g‖ₑ ≤ M) :
    ∃ y : levelSpace (V.formRep e) K.toSubgroup,
      (y.val : G E s → ℂ) = fun g : G E s ↦ ∑' i : ι, realConv e (W i) g := by sorry

end Poincare
