import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability

namespace New

open Matrix MeasureTheory ComplexConjugate Complex DiscreteSeries Norms.L2Operator ComplexOrder
  GlModule Submodule WithLp HCParam

variable {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {A : ℕ} {X : Type*} {l : HCParam (n := n) ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

@[fun_prop]
theorem continuous_dsKernel : Continuous l.dsKernel := by sorry

lemma conj_dsKernel_neg {h : ℕ} (hg : l.HasGap h) (x : USign ε) :
    conj ((-l).dsKernel x) = l.dsKernel x := by sorry

noncomputable def integratedRep : X →L[ℂ] X := strongIntegral volume fun g ↦ f g • π g

variable {π f} [Nonempty n]
  {M Y W : Type*} [AddCommGroup M] [Module ℂ M]
  {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : M →ₗ[ℂ] X} {v : M} {c : ℝ} {ρ : GlModule n M}
  (hu : IsUnitaryRep A π B) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)

attribute [local fun_prop] IsUnitaryRep.continuous

theorem re_integral_pos [NeZero ν] {f : W → ℂ} (hf_int : Integrable f ν)
    (hf_pos : ∀ w : W, 0 < re (f w)) :
    0 < (integral ν f).re := by sorry

omit [Nonempty n] in

theorem HCParam.IsKHighest.integral_conj_weightMinors_mul (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {h : ℕ} {ν : HCParam ε}
    (hv_highest : l.IsKHighest ρ ν v) [h_gap : l.HasGap h] (hν : IsKDominant ε (-l) ν)
    (φ : X →L[ℂ] ℂ) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * φ (π k (ι v)) ∂haarK ε =
      ν.kTypeNormSq * φ (ι v) := by sorry

theorem integrable_smul_rep (hu : IsUnitaryRep A π B)
    (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A) (x : X) :
    Integrable fun g : USign ε ↦ f g • π g x := by sorry

variable [CompleteSpace X]

include hu hf in

theorem map_integratedRep (T : X →L[ℂ] Y) (x : X) :
    T (integratedRep π f x) = ∫ g : USign ε, f g • T (π g x) := by sorry

theorem HCParam.HasLargeGap.isIdempotentKernel_dsKernel (hg : l.HasLargeGap A) :
    IsIdempotentKernel l.dsKernel := by sorry

theorem HCParam.HasLargeGap.exists_bump_conv_dsKernel (hg : l.HasLargeGap A) :
    ∃ α : Bumps ε, ∀ g : USign ε,
      ∫ x : USign ε, α.val.val x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := by sorry

theorem exists_integration_by_parts (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) :
    ∃ P : (-l).DsModule →ₗ[ℂ] X →L[ℂ] X,

      integratedRep π l.dsKernel = P (-l).dsGenerator ∧

      ∀ (Y : Matrix n n ℂ) (f : (-l).DsModule) (v : M),
        P f (ι (ρ Y v)) = -P ((-l).dsAction Y f) (ι v) := by sorry

theorem integratedRep_dsKernel_casimir (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) :
    integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
      ofReal l.casimirValue • integratedRep π l.dsKernel (ι v) := by sorry

omit [CompleteSpace X] [Nonempty n] in

theorem HCParam.IsKHighest.isKDominant_of_isUnitaryRep (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {ν : n → ℤ} (hv : l.IsKHighest ρ ν v) (hv_ne : ι v ≠ 0) :
    IsKDominant ε (-l) ν := by sorry

theorem integratedRep_eq_zero_of_notMem_rootCone (hg : l.HasLargeGap A)
    (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) {ν : n → ℤ}
    (hv : l.IsKHighest ρ ν v) (hν_cone : ν - l.lowestKType ∉ l.rootCone) (y : USign ε) :
    integratedRep π l.dsKernel (π y (ι v)) = 0 := by sorry

theorem re_integratedRep_dsKernel_pos (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hv : l.IsKHighest ρ l.lowestKType v)
    (h_pos : ∀ z : USign ε, z.val.val.PosDef → 0 < B (ι v) (π z (ι v))) :
    0 < (B (ι v) (integratedRep π l.dsKernel (ι v))).re := by sorry

omit [Nonempty n] in

theorem IsUnitaryCasimirGe.exists_prodL2 {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ρ₁ : GlModule n H₁} {ρ₂ : GlModule n H₂} (h₁ : IsUnitaryCasimirGe l ρ₁)
    (h₂ : IsUnitaryCasimirGe l ρ₂) :
    ∃ P : GlModule n (WithLp 2 (H₁ × H₂)),
      (∀ (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)), P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd)) ∧
      IsUnitaryCasimirGe l P := by sorry

attribute [-simp] Complex.coe_smul coe_inner Subtype.forall in
omit [CompleteSpace X] [Nonempty n] in

theorem exists_isUnitaryCasimirGe_generatedModule (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : X ≃ₗ[ℂ] H) (inner_j : ∀ x y : X, inner ℂ (j x) (j y) = B x y)
    (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v) (hc_ge : l.casimirValue ≤ c) :
    ∃ σ : GlModule n (j.toLinearMap ∘ₗ ι).range,
      (∀ (Y : Matrix n n ℂ) (w : M), σ Y ((j.toLinearMap ∘ₗ ι).rangeRestrict w) =
        (j.toLinearMap ∘ₗ ι).rangeRestrict (ρ Y w)) ∧
      IsUnitaryCasimirGe l (σ.generatedModule ((j.toLinearMap ∘ₗ ι).rangeRestrict v)) := by sorry

attribute [-simp] Complex.coe_smul coe_inner Subtype.forall in
omit [CompleteSpace X] in

theorem coeff_eq_dsCoeff_of_isKHighest (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hv : l.IsKHighest ρ l.lowestKType v)
    (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v) (hc_ge : l.casimirValue ≤ c) (g : USign ε) :
    B (ι v) (π g (ι v)) = B (ι v) (ι v) * l.dsCoeff g := by sorry

theorem integratedRep_fix_of_isKHighest (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)
    (hv : l.IsKHighest ρ l.lowestKType v) (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v)
    (hc_ge : l.casimirValue ≤ c)
    (h_repr : ∀ g : USign ε, ∫ y : USign ε, f y * l.dsKernel (y⁻¹ * g) = l.dsKernel g) :
    integratedRep π f (ι v) = ι v := by sorry

end New
