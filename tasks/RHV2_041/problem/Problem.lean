import Lib.Adelic.QuotientMeasure.Basic

open MeasureTheory Measure

namespace New

lemma IsCutoff.integrable_orbitMeasure_iff {H X : Type*} [Group H] [MeasurableSpace H]
    [MeasurableInv H] [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
    {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {β : X → ENNReal} (hβ : IsCutoff ν β) {f : X → ℂ}
    (h_inv : ∀ (h : H) (x : X), f (h • x) = f x) (hf : Measurable f) :
    Integrable f (orbitMeasure ν μ) ↔ Integrable (fun x : X ↦ (β x).toReal • f x) μ := by sorry

theorem integral_cutoff_swap {G Λ : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Group Λ] [Countable Λ] {R : Subgroup G} [MeasurableMul R]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (ν : Measure R) [SFinite ν] [ν.IsMulLeftInvariant] (i : Λ →* R) {β : G → ENNReal}
    (hβ : Measurable β) (hβ_one : ∀ x : G, ∑' l : Λ, β (i l * x) = 1) {F : R × G → ℂ}
    (hF : Measurable F) (hF_inv : ∀ (l : Λ) (s : R) (x : G), F (i l * s, i l * x) = F (s, x))
    (h_int : Integrable (fun p : R × G ↦ (β p.1).toReal • F p) (ν.prod μ)) :
    ∫ x : G, (β x).toReal • ∫ s : R, F (s, x) ∂ν ∂μ =
      ∫ s : R, (β s).toReal • ∫ x : G, F (s, x) ∂μ ∂ν := by sorry

lemma integrable_mul_comp_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {ν : Measure R} [SFinite ν] {a : R → ℂ} (ha : Integrable a ν) {e : G → ℂ}
    (he : Integrable e μ) (g : G) :
    Integrable (fun p : R × G ↦ a p.1 * e (g * (p.1 : G)⁻¹ * p.2)) (ν.prod μ) := by sorry

end New
