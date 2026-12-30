import New.Appendix.DiscreteSeries.SteepParameters
import New.UpperBound.Objects.Columns
import New.UpperBound.Objects.Parameters

section SteepParameters

local grind_pattern New.Data.liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

lemma New.Data.abs_targetParameter_sub_lowestKType_le_and_eq {P : Parameters} (D : Data P)
    {z : Bool} {τ : D.Φ} {ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat)}
    (h_entry : ∀ x : D.GridIndex z 0 0,
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N : ℕ := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by sorry

lemma New.Data.exists_isSteep {P : Parameters} (D : Data P) (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0,
      ∀ τ : D.Φ, DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) e := by sorry

end SteepParameters

section DeepLevelPeriod

open New MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

lemma New.Space.hasSum_integral_translates {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (V : Space E n s) {𝕜 : Type*} [RCLike 𝕜]
    {f : G E s → 𝕜} (hf : Integrable f) :
    (∀ δ : V.Γ, Integrable (fun h : G E s ↦ f (δ * h)) V.quotMeasure) ∧
    HasSum (fun δ : V.Γ ↦ ∫ h : G E s, f (δ * h) ∂V.quotMeasure) (∫ g : G E s, f g) := by sorry

section RealSlices

noncomputable def New.Exchange.translatedCoeff {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (l : NumberField.InfinitePlace E → HCParam s)
    (α ω g : GInf E s) : ℂ :=
  ∏ w : NumberField.InfinitePlace E, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w : USign s))

noncomputable def New.Exchange.sliceConst {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (A : ℕ) (α ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) : ℝ :=
  ∏ w : NumberField.InfinitePlace E,
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A *
    (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1})

lemma New.Exchange.norm_dsCoeff_translate_le {n : Type} {s : n → ℤˣ} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℕ} {l : HCParam s} (h_gap : l.HasLargeGap (2 * A)) (α x ω : USign s) :
    ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖ ≤
      (2 * (‖(α : Matrix n n ℂ)‖ * ‖(ω : Matrix n n ℂ)‖) ^ 2) ^ A *
        (2 / ‖(x : Matrix n n ℂ)‖) ^ A * ‖(x : Matrix n n ℂ)‖⁻¹ ^ A := by sorry

lemma New.Exchange.integrable_translatedCoeff_and_integral_norm_le {E : Type*} {n : Type}
    {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] {A : ℕ}
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α g : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ r : GInf E s,
      t ≤ ∏ w : NumberField.InfinitePlace E,
        ‖((g w * inl s 1 (r w) : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (g * inl s 1 ∘ r)) ∧
    ∫ r : GInf E s, ‖translatedCoeff l α ω (g * inl s 1 ∘ r)‖ ≤ sliceConst A α ω * t⁻¹ ^ A := by sorry

end RealSlices

noncomputable def New.G.inlLine (E : Type) {n : Type} (s : n → ℤˣ) [Field E] [CMType E]
    [Fintype n] [DecidableEq n] : G E s →* G E (s ⊕ᵥ (1 : Unit → ℤˣ)) :=
  sum.comp (.inl (G E s) (G E 1))

lemma New.G.inlLine_snd_mem_principalLevel_iff {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (h : G E s) :
    (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a := by sorry

def New.Space.IsLastColumn {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : n ⊕ Unit → E) : Prop :=
  ∀ (k : G E s) (u : G E (s ⊕ᵥ (1 : Unit → ℤˣ))),
    ((V.sum (signedSpace (n := Unit) E 1)).move u).vecAtPoint y =
      (u⁻¹ * γ * inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1

lemma New.Space.exists_isLastColumn {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : (V.sum (signedSpace (n := Unit) E 1)).Γ) : ∃ y : n ⊕ Unit → E, V.IsLastColumn γ y := by sorry

lemma New.Space.IsLastColumn.inv_mul_mem_range {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hγ : V.IsLastColumn γ y)
    (hγ' : V.IsLastColumn γ' y) : γ⁻¹ * γ' ∈ (inlLine E s).range := by sorry

lemma New.Space.IsLastColumn.le_norm_archCoords_sub {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y y' : n ⊕ Unit → E}
    (hγ : V.IsLastColumn γ y) (hγ' : V.IsLastColumn γ' y') (h_ne : y ≠ y')
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) {x k k' : G E s}
    (hk : ((inlLine E s x)⁻¹ * γ * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a)
    (hk' : ((inlLine E s x)⁻¹ * γ' * inlLine E s k').2 ∈ principalLevel (n ⊕ Unit) a) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖) :
    R * (V.move x).firstMinimum ≤
      ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords (y - y')‖ := by sorry

lemma New.Space.IsLastColumn.norm_archCoords_one_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {y : n ⊕ Unit → E}
    (hy : V.IsLastColumn 1 y) (x : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      Core.numInfPlaces E := by sorry

lemma New.Space.IsLastColumn.norm_archCoords_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hy : V.IsLastColumn γ y) (x k : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      (∏ w : NumberField.InfinitePlace E,
        ‖(((inlLine E s x)⁻¹ * γ * inlLine E s k).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) *
        Core.numInfPlaces E := by sorry

lemma New.Space.tsum_eq_tsum_cosets {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    {C : Set (V.sum (signedSpace (n := Unit) E 1)).Γ}
    (hC : Subgroup.IsComplement C
      ((inlLine E s).range.subgroupOf (V.sum (signedSpace (n := Unit) E 1)).Γ))
    {W : Set C} {p : G E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ}
    (h_supp : ∀ (σ : C) (h : G E s), p (σ * inlLine E s h) ≠ 0 → σ ∈ W) :
    ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ, p γ =
      ∑' q : W × V.Γ, p (q.1 * inlLine E s q.2) := by sorry

lemma New.Space.hasSum_integral_of_summable_integral_norm {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (V : Space E n s) {ι : Type*} [Countable ι]
    {P : ι → G E s → ℂ} (hP_int : ∀ i : ι, Integrable (P i))
    (hP_sum : Summable fun i : ι ↦ ∫ h : G E s, ‖P i h‖) :
    HasSum (fun i : ι ↦ ∫ h : G E s, P i h)
      (∫ h : G E s, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) := by sorry

lemma New.Exchange.integrable_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {ψ : GInf E s → ℂ} (hψ : Integrable ψ) :
    Integrable fun h : G E s ↦ ψ h.1 * indicator (principalLevel n a) 1 h.2 := by sorry

lemma New.Exchange.integral_norm_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (ψ : GInf E s → ℂ) :
    ∫ h : G E s, ‖ψ h.1 * indicator (principalLevel n a) 1 h.2‖ =
      (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by sorry

lemma New.Exchange.integral_mul_indicator_mul_eq_smul_realConv {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] {F : G E s → ℂ}
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (hF_level : HasLevel F (principalLevel n a))
    (ψ : GInf E s → ℂ) (x : G E s) :
    ∫ h : G E s, ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      volume.real (principalLevel n a : Set (Gf E n)) • realConv ψ F x := by sorry

noncomputable def New.Exchange.poincareKernel {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E s → ℂ) (K : Subgroup (Gf E n)) (g : G E s) : ℂ :=
  φ g.1 * indicator K 1 g.2

lemma New.Exchange.poincareKernel_mul_inlLine {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ)
    {a : NumberField.RingOfIntegers E} {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hg : g.2 ∈ principalLevel (n ⊕ Unit) a) (h : G E s) :
    poincareKernel φ (principalLevel (n ⊕ Unit) a) (g * inlLine E s h) =
      φ (g.1 * inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by sorry

lemma New.Exchange.integral_norm_poincareKernel_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {A : ℕ} {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {k : G E s}
    (hk : (g * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ h : G E s, t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun h : G E s ↦
      poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)) ∧
    ∫ h : G E s,
        ‖poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by sorry

lemma New.Exchange.tsum_div_norm_pow_le_of_separated {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {col : ι → X} {base : ι} {d : ℝ} {A : ℕ}
    (hd_ten_le : 10 ≤ d) (h_sep : Pairwise fun i j : ι ↦ d ^ 2 ≤ ‖col i - col j‖)
    (h_base : ‖col base‖ ≤ d) (hA : Module.finrank ℝ X + 2 ≤ A) :
    Summable (fun i : Elem {base}ᶜ ↦ (d / ‖col i‖) ^ A) ∧
    ∑' i : Elem {base}ᶜ, (d / ‖col i‖) ^ A ≤ 10 / d := by sorry

lemma New.Exchange.norm_poincare_period_sub_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {V : Space E n s} [HasPrimitiveRoot5040 E]
    {F : G E s → ℂ} {S : ℝ} {a : NumberField.RingOfIntegers E} {R : ℝ} {A : ℕ} {d : ℝ}
    (hF : V.IsAutomorphic F) (hS : ∀ g : G E s, ‖F g‖ ≤ S) (ha : a ≠ 0)
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hF_level : HasLevel F (principalLevel n a))
    (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖)
    (hA : 2 * Core.numInfPlaces E * (card n + 1) + 2 ≤ A) (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A)) (hR_nonneg : 0 ≤ R)
    (x : G E s) (h_sep : d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : Core.numInfPlaces E ≤ d)
    (hd_ten_le : 10 ≤ d) (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) ∧
    ‖∫ h : G E s, ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ,
          poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a)
            ((inlLine E s x)⁻¹ * γ * inlLine E s h) * F h ∂V.quotMeasure -
        volume.real (principalLevel n a : Set (Gf E n)) •
          realConv (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) F x‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * S * (10 / d) := by sorry

end DeepLevelPeriod
