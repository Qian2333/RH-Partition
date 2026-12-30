import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Lib.DiscreteSeries.Bruhat.FloorMeasures
import Lib.DiscreteSeries.Bruhat.QuadricBlocks

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype Set Sum

lemma enorm_integral_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℂ} {S : Set Y}
    (hg_meas : AEStronglyMeasurable g μ) (hg_supp : ∀ y : Y, g y ≠ 0 → y ∈ S) :
    ‖∫ y : Y, g y ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ y : Y in S, ‖g y‖ₑ ^ 2 ∂μ := by sorry

section Fibres

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {ν : Measure W} {ζ : Kernel W Z}
  [SFinite ν] [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞}

lemma setLIntegral_comp_fst_le {B : Set W} {F : W → ℝ≥0∞} (hB : MeasurableSet B)
    (hV : MeasurableSet V) (h_fibre : ∀ w : W, ζ w V ≤ M) (hF : Measurable F) :
    ∫⁻ p : W × Z in B ×ˢ V, F p.1 ∂ν ⊗ₘ ζ ≤ M * ∫⁻ w : W in B, F w ∂ν := by sorry

lemma lintegral_enorm_integral_kernel_sq_le {f : W × Z → ℂ} (hf : Measurable f)
    (h_supp : ∀ p : W × Z, f p ≠ 0 → p.2 ∈ V) (h_fibre : ∀ w : W, ζ w V ≤ M) :
    ∫⁻ w : W, ‖∫ z : Z, f (w, z) ∂ζ w‖ₑ ^ 2 ∂ν ≤ M * ∫⁻ p : W × Z, ‖f p‖ₑ ^ 2 ∂ν ⊗ₘ ζ := by sorry

lemma integrable_integral_kernel {f : W × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (ν ⊗ₘ ζ)) : Integrable (fun w : W ↦ ∫ z : Z, f (w, z) ∂ζ w) ν := by sorry

lemma enorm_integral_prod_compProd_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {η : Kernel (Y × W) Z} [IsSFiniteKernel η] {f : (Y × W) × Z → ℂ} {S : Set Y}
    (hf_meas : Measurable f) (hf_int : Integrable f ((μ.prod ν) ⊗ₘ η))
    (h_supp : ∀ p : (Y × W) × Z, f p ≠ 0 → p.1.1 ∈ S) :
    ‖∫ p : (Y × W) × Z, f p ∂(μ.prod ν) ⊗ₘ η‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : W, ∫ z : Z, f ((y, w), z) ∂η (y, w) ∂ν‖ₑ ^ 2 ∂μ := by sorry

end Fibres

namespace Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {κ n : Type} [Fintype κ] [Fintype n] {J : Matrix κ κ A} {ξ : A} {ρ' ρ : Measure (κ → A)}
  {S' S : Set (κ → A)} {C : ℝ≥0∞}

def FourierSqNormLe (J : Matrix κ κ A) (ξ : A) (ρ' ρ : Measure (κ → A)) (S' S : Set (κ → A))
    (C : ℝ≥0∞) : Prop :=
  ∀ φ : (κ → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y : κ → A, φ y ≠ 0 → y ∈ S) →
    ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
      C * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ

lemma FourierSqNormLe.mono {C' : ℝ≥0∞} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hC : C ≤ C') :
    FourierSqNormLe J ξ ρ' ρ S' S C' := by sorry

lemma FourierSqNormLe.map {J₁ : Matrix n n A} {ξ₁ : A} {f' f : (κ → A) → n → A}
    {U' U : Set (n → A)} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hf' : Measurable f')
    (hf : Measurable f)
    (h_phase : ∀ v y : κ → A, ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ f y = ξ * star v ⬝ᵥ J *ᵥ y)
    (hU' : MeasurableSet U') (h_sub' : ∀ v : κ → A, f' v ∈ U' → v ∈ S')
    (h_sub : ∀ y : κ → A, f y ∈ U → y ∈ S) :
    FourierSqNormLe J₁ ξ₁ (ρ'.map f') (ρ.map f) U' U C := by sorry

variable {ι B B' : Type} [Fintype ι] [Fintype B'] {blk : B → κ} {blk' : B' → κ}
  {inner : ι → κ} {R R' : Set A} {M M' : ℝ≥0∞}

omit [Fintype κ] [Fintype n] in

lemma enorm_psi_mul (x : A) (z : ℂ) : ‖P.ψ x * z‖ₑ = ‖z‖ₑ := by sorry

lemma lintegral_lintegral_fourier_le [DecidableEq ι] {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [SFinite μ] (ξ : Aˣ) {g : Y × (ι → A) → ℂ} (hg_meas : Measurable g)
    (hg_int : Integrable g (μ.prod volume)) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * g (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι * ∫⁻ q : Y × (ι → A), ‖g q‖ₑ ^ 2 ∂μ.prod volume := by sorry

lemma lintegral_lintegral_fourier_integral_kernel_le [DecidableEq ι] {Y Z : Type}
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞} (ξ : Aˣ)
    {f : (Y × (ι → A)) × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f ((μ.prod volume) ⊗ₘ ζ))
    (h_supp : ∀ p : (Y × (ι → A)) × Z, f p ≠ 0 → p.2 ∈ V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y,
        ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * ∫ z : Z, f ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι *
        (M * ∫⁻ p : (Y × (ι → A)) × Z, ‖f p‖ₑ ^ 2 ∂(μ.prod volume) ⊗ₘ ζ) := by sorry

def blockChart {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (p : ((η → A) × (ι → A)) × (B → A)) : κ → A :=
  ((p.1.1 ⊕ᵥ p.1.2) ⊕ᵥ p.2) ∘ e.symm

omit [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] P [Fintype κ] [Fintype ι]
  in

lemma preimage_blockChart_coordinateBox {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (R : Set A) :
    blockChart e ⁻¹' coordinateBox κ R =
      (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R := by sorry

omit [CommRing A] [StarRing A] [TopologicalSpace A] P in

lemma measurableSet_coordinateBox (κ : Type) [Fintype κ] (hR : MeasurableSet R) :
    MeasurableSet (coordinateBox κ R) := by sorry

omit [CommRing A] [StarRing A] [TopologicalSpace A] P [Fintype κ] in

lemma setLIntegral_le_of_le_comp_fst {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [SFinite (volume : Measure (ι → A))] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {S : Set Y} {U : Set (ι → A)} {V : Set Z}
    {M K D : ℝ≥0∞} {T : (Y × (ι → A)) × Z → ℝ≥0∞} {H : Y × (ι → A) → ℝ≥0∞}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) (hH : Measurable H)
    (hT : ∀ p : (Y × (ι → A)) × Z, T p ≤ K * H p.1)
    (hD : ∀ y : Y, ∫⁻ w : ι → A, H (y, w) ≤ D) :
    ∫⁻ p : (Y × (ι → A)) × Z in (S ×ˢ U) ×ˢ V, T p ∂(μ.prod volume) ⊗ₘ ζ ≤
      K * (M * (D * μ S)) := by sorry

omit [Fintype n] in

lemma measurable_enorm_integral_fourier_sq [SFinite ρ] {φ : (κ → A) → ℂ} (hφ : Measurable φ)
    (J : Matrix κ κ A) (ξ : A) :
    Measurable fun v : κ → A ↦ ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 := by sorry

omit [Fintype κ] in

lemma measurable_lintegral_fourier_integral_kernel {Y Y' Z : Type} [MeasurableSpace Y]
    [MeasurableSpace Y'] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] (ξ : A) {f : Y' → (Y × (ι → A)) × Z → ℂ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun q' : Y' × (ι → A) ↦ ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) *
      ∫ z : Z, f q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by sorry

lemma enorm_integral_fourier_sq_le {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} [SFinite μ] {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ]
    {x : (Y × (ι → A)) × Z → κ → A}
    (h_chart : MeasurePreserving x ((μ.prod volume) ⊗ₘ ζ) ρ) {φ : (κ → A) → ℂ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ ρ) {S : Set Y}
    (h_supp : ∀ p : (Y × (ι → A)) × Z, φ (x p) ≠ 0 → p.1.1 ∈ S) (ξ : A) (v : κ → A)
    (w' : ι → A) {b : Y → A} {a : (Y × (ι → A)) × Z → A}
    (h_phase : ∀ p : (Y × (ι → A)) × Z,
      star v ⬝ᵥ J *ᵥ x p = b p.1.1 + (star w' ⬝ᵥ p.1.2 + a p)) :
    ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) *
        ∫ z : Z, P.ψ (ξ * a ((y, w), z)) * φ (x ((y, w), z)) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [StarRing A] P [Fintype κ] [Fintype ι] [Fintype B'] in

lemma exists_inl_inl_eq_of_injective {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ)
    (h_inj : Function.Injective ((e ∘ inl ∘ inr) ⊕ᵥ (blk' ⊕ᵥ (e ∘ inr)))) (i : B') :
    ∃ k : η, e (inl (inl k)) = blk' i := by sorry

omit [TopologicalSpace A] [MeasureSpace A] P in

lemma star_blockChart_dotProduct_mulVec [DecidableEq κ] {η η' : Type} [Fintype η']
    (e : (η ⊕ ι) ⊕ B ≃ κ) (e' : (η' ⊕ ι) ⊕ B' ≃ κ) {J : Matrix κ κ A} {out : B' → η}
    (h_inner : e' ∘ inl ∘ inr = e ∘ inl ∘ inr)
    (h_out : ∀ i : B', e (inl (inl (out i))) = e' (inr i))
    (h_orth : ∀ (i : ι ⊕ B') (k : κ), J (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k =
      (1 : Matrix κ κ A) (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k)
    (p' : ((η' → A) × (ι → A)) × (B' → A)) (p : ((η → A) × (ι → A)) × (B → A)) :
    star (blockChart e' p') ⬝ᵥ J *ᵥ blockChart e p =
      star p'.2 ⬝ᵥ p.1.1 ∘ out + (star p'.1.2 ⬝ᵥ p.1.2 +
        star p'.1.1 ⬝ᵥ (J *ᵥ blockChart e p) ∘ e' ∘ inl ∘ inl) := by sorry

variable [Fintype B]

lemma IsSolvedIn.exists_blockChart (h : IsSolvedIn blk ρ R M)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) :
    ∃ (η : Type) (_ : Fintype η) (e : (η ⊕ ι) ⊕ B ≃ κ)
      (ζ : Kernel ((η → A) × (ι → A)) (B → A)) (_ : IsSFiniteKernel ζ),
      e ∘ inl ∘ inr = inner ∧ e ∘ inr = blk ∧ card η = card κ - card ι - card B ∧
      MeasurePreserving (blockChart e) ((volume.prod volume) ⊗ₘ ζ) ρ ∧
      ∀ q : (η → A) × (ι → A), ζ q (coordinateBox B R) ≤ M := by sorry

theorem IsSolvedIn.setLIntegral_le (h : IsSolvedIn blk ρ R M) (hR : MeasurableSet R)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) {G : (ι → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ inner) ∂ρ ≤
      volume R ^ (card κ - card ι - card B) * M * ∫⁻ w : ι → A in coordinateBox ι R, G w := by sorry

theorem IsSolvedIn.fourierSqNormLe [DecidableEq ι] [DecidableEq κ] (h' : IsSolvedIn blk' ρ' R' M')
    (h : IsSolvedIn blk ρ R M) (hR' : MeasurableSet R')
    (h_inj : Function.Injective (inner ⊕ᵥ (blk' ⊕ᵥ blk))) {J : Matrix κ κ A}
    (h_orth : ∀ (i : ι ⊕ B') (k : κ),
      J ((inner ⊕ᵥ blk') i) k = (1 : Matrix κ κ A) ((inner ⊕ᵥ blk') i) k) (ξ : Aˣ) :
    FourierSqNormLe J ξ ρ' ρ (coordinateBox κ R') (coordinateBox κ R)
      (volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
        (P.kernelBound / P.modulus ξ) ^ card ι) := by sorry

end Place

end New.Floors
