import Lib.Adelic.TraceFormula.OrbitalUnfolding
import New.Appendix.DiscreteSeries.PositionGroup
import New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
import New.Determinant.AuxiliaryForms.PathData
import New.UpperBound.Objects.RowChain

section DeepLevelTest

open New MeasureTheory Matrix Finset Fintype Norms.L2Operator ComplexConjugate Space DiscreteSeries
  U

variable {P : Parameters} {D : Data P} (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ}

lemma New.Exchange.norm_prod_conj_dsCoeff_inv_mul_sub_le {β δ : ℝ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (hβ : 2000 * (card n + L + 1) ^ 6 ≤ β) (hfβ : D.f ≤ β) {u : GInf D.E s} (hu : dist u 1 ≤ δ)
    (z : GInf D.E s) :
    ‖∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff ((u⁻¹ * z) w)) -
      ∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff (z w))‖ ≤ β * (β * δ) := by sorry

variable {n A} {β m : ℝ}

structure New.Exchange.HasDeepLevelSizes (D : Data P) (n : Type) [Fintype n] (A L N : ℕ)
    (β m : ℝ) : Prop where

  rank_sq_lt : 8 * (card n + 1) ^ 2 < A

  exponent_lt : N < A

  dim_le : 2 * D.f * (card n + 1) + 2 ≤ A

  cuspConst_sq_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β

  rank_pow_le : 2000 * (card n + L + 1) ^ 6 ≤ β

  places_le : D.f ≤ β

  pow_le : β ^ (20 * A * (D.f + 1)) ≤ m

  pow_le_norm_gridLevelGen : ∀ w : NumberField.InfinitePlace D.E,
    m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖

section Sizes
omit [Nonempty n]

section

omit [DecidableEq n]

lemma New.Exchange.HasDeepLevelSizes.sixteen_le
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) : 16 ≤ β := by sorry

lemma New.Exchange.HasDeepLevelSizes.beta_le_m (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    β ≤ m := by sorry

lemma New.Exchange.HasDeepLevelSizes.pow_places_le_div
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ D.f ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by sorry

end

lemma New.Exchange.HasDeepLevelSizes.sq_le_pow_mul_firstMinimum
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m)
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      V.firstMinimum) :
    m ^ 2 ≤ m ^ (3 * card n + 2) * V.firstMinimum := by sorry

end Sizes

noncomputable def New.Exchange.typeKernelMajorant (l : NumberField.InfinitePlace D.E → HCParam s)
    (A : ℕ) (u : GInf D.E s) : ℝ :=
  ∏ w : NumberField.InfinitePlace D.E, (l w).formalDegree * (2 / ‖(u w).val.val‖) ^ (2 * A)

seal Finset.univ in

lemma New.Exchange.integral_typeKernelMajorant_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L) :
    Integrable (typeKernelMajorant l A) ∧
    ∫ u : GInf D.E s, typeKernelMajorant l A u ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by sorry

lemma New.Exchange.norm_typeKernel_inv_mul_sub_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {u : GInf D.E s} (hu : dist u 1 ≤ m⁻¹ ^ 2) (z : GInf D.E s) :
    ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖ ≤
      (typeKernelMajorant l A (u⁻¹ * z) + typeKernelMajorant l A z) * (β / m) := by sorry

lemma New.Exchange.norm_le_half_of_firstMinimum_lt {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.M))
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_small : (V.move x).firstMinimum <
      (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n) :
    ‖y x‖ ≤ S / 2 := by sorry

omit [Nonempty n] in

lemma New.Exchange.poincare_period_translatedCoeff_eq_zero
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA : 8 * (card n + 1) ^ 2 < A)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ}
    {K : Subgroup (Gf D.E (n ⊕ Unit))} [IsLevel K]
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    (x : G D.E s) (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ h : G D.E s, ∑' γ : (V.sum (signedSpace D.E (1 : Unit → ℤˣ))).Γ,
      poincareKernel (translatedCoeff l' α ω) K
        ((G.inlLine D.E s x)⁻¹ * γ * G.inlLine D.E s h) * y h ∂V.quotMeasure = 0 := by sorry

omit [Nonempty n] in

lemma New.Exchange.norm_realConv_translatedCoeff_le
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ} (hy : V.IsAutomorphic y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : m ^ 2 ≤ m ^ (3 * card n + 2) * (V.move x).firstMinimum)
    (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) ∧
    ‖realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y x‖ ≤
      sliceConst A α ω * S * (10 / m) := by sorry

lemma New.Exchange.norm_dsKernel_mul_pow_le {l : HCParam s} (h_gap : l.HasLargeGap (4 * A))
    (hβ : 16 ≤ β) {ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β) (r : USign s) :
    ‖dsKernel l r‖ *
      ((2 * (‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
        ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A * 16 ^ A) ≤
      l.formalDegree * (2 / ‖(r : Matrix n n ℂ)‖) ^ (2 * A) * (2 * β) ^ (3 * A) := by sorry

lemma New.Exchange.integral_translatedCoeff_mul_eq_prod
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ z : GInf D.E s,
        translatedCoeff l' ω ω (inl s 1 ∘ z) * (conj (typeKernel l s z) / typeKernel l s 1) =
      ∏ w : NumberField.InfinitePlace D.E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1))) := by sorry

omit [Nonempty n] in

lemma New.Exchange.realConv_translatedCoeff_mul
    (l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ)))
    (α ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : G D.E s → ℂ) (x : G D.E s) (u : GInf D.E s) :
    realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y (x * (u, 1)) =
      realConv (fun r : GInf D.E s ↦ translatedCoeff l' (inl s 1 ∘ u * α) ω (inl s 1 ∘ r)) y x := by sorry

lemma New.Exchange.norm_le_half_of_le_firstMinimum {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      (V.move x).firstMinimum) :
    ‖y x‖ ≤ S / 2 := by sorry

theorem New.Exchange.eq_zero_of_petersson_translate_eq_zero
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y) (hy_level : HasLevel y D.chosenLevel)
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0) :
    y = 0 := by sorry

variable (n A β) in

lemma New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero {t : n ⊕ Unit → ℤˣ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (h_rank : 8 * (card n + 1) ^ 2 < A) (h_exponent : N < A)
    (h_dim : 2 * D.f * (card n + 1) + 2 ≤ A)
    (h_cusp : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β)
    (h_rank_pow : 2000 * (card n + L + 1) ^ 6 ≤ β) (h_places : D.f ≤ β)
    (h_pow_le : β ^ (20 * A * (D.f + 1)) ≤ m)
    (h_level : ∀ w : NumberField.InfinitePlace D.E,
      m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
    (h_place : ∀ w : NumberField.InfinitePlace D.E, ∃ ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ)),
      ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            (ω⁻¹ * inl s 1 r * ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
    ∃ g : GInf D.E t, ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) D.chosenLevel,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace D.E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel l' t))
          (principalLevel (n ⊕ Unit) D.gridLevelGen),
        V.petersson y
          (fun x : G D.E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by sorry

end DeepLevelTest

section RowsReached

open Matrix.Norms.L2Operator

lemma New.Data.norm_gridLevelGen {P : Parameters} (D : Data P)
    (w : NumberField.InfinitePlace D.E) : ‖Φ w D.gridLevelGen.val‖ = √D.M ^ D.natB := by sorry

lemma New.Data.exists_eq_zero_of_orthogonal_gridLevelForms {P : Parameters} (D : Data P) :
    ∃ g : GInf (n := D.Y 0 ⊕ Unit) D.E (D.gridSigns true 0 0 0),
      ∀ y ∈ D.principalForms (D.spaceY 0),
      (∀ φ ∈ D.gridLevelForms 0, (D.spaceY 0).petersson y.val
        (fun x : New.G D.E (D.signsY 0) ↦
          φ (G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm (.sum (x, 1)) * (g, 1))) =
            0) →
      y.val = 0 := by sorry

end RowsReached
