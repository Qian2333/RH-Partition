import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Lib.DiscreteSeries.Bruhat.FloorGroups
import Lib.General.Measure.QuadricDisintegration

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype Set Sum Function FloorGroups

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {B κ : Type} [Fintype B] [Fintype κ] {S : Set A} {M : ℝ≥0∞}

abbrev coordinateBox (κ : Type) (S : Set A) : Set (κ → A) := {x : κ → A | ∀ i : κ, x i ∈ S}

lemma volume_coordinateBox (κ : Type) [Fintype κ] (S : Set A) :
    volume (coordinateBox κ S) = volume S ^ card κ := by sorry

lemma exists_equiv_comp_inr_eq {α κ : Type} [Finite κ] {j : α → κ} (hj : Injective j) :
    ∃ (η : Type) (_ : Fintype η) (e : η ⊕ α ≃ κ), e ∘ inr = j := by sorry

lemma exists_kernel_eq_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ] {K : X × Z → Y} (hK : Measurable K) :
    ∃ l : Kernel X Y, IsSFiniteKernel l ∧ ∀ x : X, l x = ζ.map fun z : Z ↦ K (x, z) := by sorry

lemma measurePreserving_sumElim_comp_symm {η : Type} [Fintype η] (e : η ⊕ B ≃ κ) :
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ (p.1 ⊕ᵥ p.2) ∘ e.symm) (volume.prod volume) := by sorry

namespace Place

def IsSolvedIn (blk : B → κ) (ρ : Measure (κ → A)) (S : Set A) (M : ℝ≥0∞) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (e : η ⊕ B ≃ κ) (ζ : Kernel (η → A) (B → A)),
    e ∘ inr = blk ∧ IsSFiniteKernel ζ ∧
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ (p.1 ⊕ᵥ p.2) ∘ e.symm) (volume ⊗ₘ ζ) ρ ∧
    ∀ w : η → A, ζ w (coordinateBox B S) ≤ M

lemma isSolvedIn_volume {blk : B → κ} (h_inj : Injective blk) (hM : volume S ^ card B ≤ M) :
    IsSolvedIn blk (volume : Measure (κ → A)) S M := by sorry

def quadricIndex (r : A) : skewAdjoint A := skewPart (P.element * P.skewUnit * r)

@[fun_prop]
lemma measurable_quadricIndex : Measurable (quadricIndex : A → skewAdjoint A) := by sorry

lemma coe_quadricIndex {r : A} (hr : star r = r) : (quadricIndex r : A) = P.skewUnit * r := by sorry

lemma IsDisintegration.lintegral_quadricIndex {μ : Measure (κ → A)} {J : Matrix κ κ A}
    {l : skewAdjoint A → Measure (κ → A)} (hl : IsDisintegration μ J l)
    {G : skewAdjoint A × (κ → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A, G (quadricIndex (star x ⬝ᵥ J *ᵥ x), x) ∂μ =
      ∫⁻ b : skewAdjoint A, ∫⁻ x : κ → A, G (b, x) ∂l b ∂skewMeasure := by sorry

theorem IsDisintegration.lintegral_lintegral_comm {μ : Measure (κ → A)} {μ' : Measure (B → A)}
    {J : Matrix κ κ A} {J' : Matrix B B A} {l : Kernel (skewAdjoint A) (κ → A)}
    {l' : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : IsDisintegration μ J l) (hl' : IsDisintegration μ' J' l') (β : skewAdjoint A)
    {f : (κ → A) × (B → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : κ → A, ∫⁻ z : B → A, f (y, z) ∂l' (β - quadricIndex (star y ⬝ᵥ J *ᵥ y)) ∂μ =
      ∫⁻ z : B → A, ∫⁻ y : κ → A, f (y, z) ∂l (β - quadricIndex (star z ⬝ᵥ J' *ᵥ z)) ∂μ' := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [Fintype B] [Fintype κ] in

lemma submatrix_eq_fromBlocks_one_of_orthonormal [DecidableEq B] [DecidableEq κ] {κ₂ : Type}
    {T : Matrix κ κ A} (hT : Tᴴ = T) (e : κ₂ ⊕ B ≃ κ)
    (h_orth : ∀ (i : B) (k : κ), T (e (inr i)) k = (1 : Matrix κ κ A) (e (inr i)) k) :
    T.submatrix e e = fromBlocks (T.submatrix (e ∘ inl) (e ∘ inl)) 0 0 1 := by sorry

lemma flatChart_sumElim_comp_symm [DecidableEq B] [DecidableEq κ] {κ₂ : Type} [Fintype κ₂]
    [DecidableEq κ₂] {T : Matrix κ κ A} {T₂ : Matrix κ₂ κ₂ A} {e : κ₂ ⊕ B ≃ κ}
    (h_split : T.submatrix e e = fromBlocks T₂ 0 0 1) (β : skewAdjoint A) (t : A) (w : κ₂ → A)
    (z : B → A) (a : skewAdjoint A) :
    flatChart T β ((t, (w ⊕ᵥ z) ∘ e.symm), a) =
      (flatChart T₂ (β - quadricIndex (star z ⬝ᵥ (1 : Matrix B B A) *ᵥ z)) ((t, w), a) ⊕ᵥ z) ∘
        ((Equiv.sumAssoc (Fin 2) κ₂ B).trans (.sumCongr (.refl (Fin 2)) e)).symm := by sorry

lemma measurePreserving_join_coordinates {κ₂ : Type} [Fintype κ₂] (e : κ₂ ⊕ B ≃ κ) :
    MeasurePreserving
      (fun p : (B → A) × (A × (κ₂ → A)) × skewAdjoint A ↦
        ((p.2.1.1, (p.2.1.2 ⊕ᵥ p.1) ∘ e.symm), p.2.2))
      (volume.prod (volume.prod skewMeasure)) (volume.prod skewMeasure) := by sorry

theorem IsDisintegration.isSolvedIn_quadricMeasure [DecidableEq B] [DecidableEq κ]
    {l : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l]
    (hl : IsDisintegration volume (1 : Matrix B B A) l)
    (h_mass : ∀ b : skewAdjoint A, l b (coordinateBox B S) ≤ M) {T : Matrix κ κ A} (hT : Tᴴ = T)
    {blk : B → κ} (h_inj : Injective blk)
    (h_orth : ∀ (i : B) (k : κ), T (blk i) k = (1 : Matrix κ κ A) (blk i) k) (β : skewAdjoint A) :
    IsSolvedIn (inr ∘ blk) (quadricMeasure T β) S M := by sorry

end Place

end New.Floors
