import Lib.Analytic.EntireLFunction
import Lib.SiegelWeil.Formula.WeilRange
import Lib.Weil.MixedModel.AdaptedSplitting

section OneVector

open NumberField Real Matrix MeasureTheory Complex Finset Function New SiegelWeil WeilData Space Int
  AddChar GaussianFourier FractionalIdeal CompleteSplitting Splitting Prod Fintype Lagrangian Nat
  FourierTransform

noncomputable def New.SiegelWeil.shearSplitting {E : Type} [Field E] [CMType E] [WeilData E]
    (a : maximalRealSubfield E) : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit where
  k := (hyperbolicSplitting E Unit).l + (j⁻¹ * a : E) • (hyperbolicSplitting E Unit).k
  l := (hyperbolicSplitting E Unit).k
  i := 0
  gram_kk := by
    simp [mem_maximalRealSubfield_iff_star_eq.1, hyperbolicSplitting,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.add_mul, fromCols_mul_fromBlocks,
      Matrix.mul_add, fromCols_mul_fromRows]
  gram_ll := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  gram_lk := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, Matrix.mul_add, fromCols_mul_fromRows]
  gram_ii := by simp [← ext_iff]
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp

lemma New.SiegelWeil.eq_lagrangian_of_notMem_range_shear {E : Type} [Field E] [CMType E]
    [WeilData E] {L : Lagrangian (hyperbolicSpace E Unit)}
    (hL : L ∉ Set.range (lagrangian ∘ shearSplitting)) :
    L = lagrangian (hyperbolicSplitting E Unit) := by sorry

lemma New.SiegelWeil.zeroTerm_shearSplitting {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] {f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ))}
    {Ψ : (κ → 𝔸 E) → ℂ}
    (hf : ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x)
    (β : maximalRealSubfield E) :
    (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * ((β : E) * (star x ⬝ᵥ x))) := by sorry

lemma New.SiegelWeil.siegel_weil_one_vector {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] (h_card : 3 ≤ card κ) :
    (Summable fun β : maximalRealSubfield E ↦
      ‖(lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ)‖) ∧
    ∀ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)),
      ∫ h : G E (1 : κ → ℤˣ), ((hyperbolicSpace E Unit).hom (stdSpace E κ)).θ
          (splitWeil (hyperbolicSpace E Unit) (stdSpace E κ) (1, h) f) ∂(stdSpace E κ).quotMeasure =
        (stdSpace E κ).quotMeasure.real Set.univ *
          (mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) 0 f +
            ∑' β : maximalRealSubfield E,
              (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f) := by sorry

lemma New.exists_fundamentalDomain_real {E : Type} [Field E] [CMType E] [WeilData E]
    (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
    (ι_fst : ∀ (a : maximalRealSubfield E) (v : InfinitePlace E), (ι a).1 v = (Φ v a).re)
    (ι_snd : ∀ a : maximalRealSubfield E, ((ι a).2 : 𝔸f E) = (a : E)) :
    ∃ Ω : Set (InfinitePlace E → ℝ),
      MeasurableSet Ω ∧
      Bornology.IsBounded Ω ∧
      √√|NumberField.discr E| * volume.real Ω = 1 ∧
      ∀ x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E),
        ∃! a : maximalRealSubfield E, ι a + x ∈ Ω ×ˢ selfAdjointCodifferent E 1 := by sorry

noncomputable def New.realAdele {E : Type} [Field E] [CMType E]
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : 𝔸 E :=
  (fun v ↦ z.1 v, z.2)

open scoped Classical in

lemma New.exists_isAddFundamentalDomain_realAdele (E : Type) [Field E] [CMType E] [WeilData E] :
    ∃ (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
      (Ω : Set (InfinitePlace E → ℝ)),
      Injective ι ∧
      (∀ (a : maximalRealSubfield E) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)),
        realAdele (ι a + z) = toAdele (a : E) + realAdele z) ∧
      Bornology.IsBounded Ω ∧
      IsAddFundamentalDomain ι.range (Ω ×ˢ selfAdjointCodifferent E 1) (volume.prod volume) ∧
      ∀ β : E, star β = β → (√√|discr E| : ℂ) * ∫ z in Ω ×ˢ selfAdjointCodifferent E 1,
        (stdAddChar E ((2⁻¹ : E) * (realAdele z * β)) : ℂ) ∂volume.prod volume =
        if β = 0 then 1 else 0 := by sorry

lemma New.star_adeleMatrix_mulVec_dotProduct {E κ : Type} [Field E] [CMType E] [Fintype κ]
    [DecidableEq κ] (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) :
    star (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) ⬝ᵥ h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ =
      toAdele (star ξ ⬝ᵥ ξ) := by sorry

lemma New.integrable_and_integral_eq_tsum_of_fundamentalDomain {A X I : Type*} [AddCommGroup A]
    [MeasurableSpace A] {μ : Measure A} {Γ : AddSubgroup A} [Countable Γ] [MeasurableConstVAdd Γ A]
    [VAddInvariantMeasure Γ A μ] {D : Set A} (hD : IsAddFundamentalDomain Γ D μ)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (e : I ≃ Γ) {T : I → X →L[ℂ] ℂ}
    (hT : Summable fun i : I ↦ ‖T i‖) {F : A → X} (hF : IntegrableOn F D μ) {P : A → ℂ}
    (hP_meas : AEStronglyMeasurable P μ) (hPF : ∀ (i : I) (z : A), P (e i +ᵥ z) = T i (F z)) :
    Integrable P μ ∧ ∫ z, P z ∂μ = ∑' i : I, T i (∫ z in D, F z ∂μ) := by sorry

open scoped Classical in

lemma New.SiegelWeil.siegel_weil_fourierCoeff {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] (h_card : 3 ≤ card κ)
    (f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ))) {Ψ : (κ → 𝔸 E) → ℂ}
    (hf : ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x)
    {α : E} (hα : star α = α) (hα_ne : α ≠ 0)
    {P : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) → ℂ}
    (hP : ∀ z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E), P z =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α)))) :
    let σ (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) : ℂ :=
      if star ξ ⬝ᵥ ξ = α then Ψ (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) else 0
    Integrable P (volume.prod volume) ∧
    (∀ h : G E (1 : κ → ℤˣ), Summable (σ h)) ∧
    ((stdSpace E κ).Γ.FixesLeft fun h : G E (1 : κ → ℤˣ) ↦ ∑' ξ : κ → E, σ h ξ) ∧
    ∫ h : G E (1 : κ → ℤˣ), ∑' ξ : κ → E, σ h ξ ∂(stdSpace E κ).quotMeasure =
      (stdSpace E κ).quotMeasure.real Set.univ * (√√|discr E| *
        ∫ z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E), P z ∂volume.prod volume) := by sorry

noncomputable def New.normDensity {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    (Φ₀ : (κ → 𝔸f E) → NNReal) (α : 𝔸f E) : ℂ :=
  ∫ z : selfAdjoint (𝔸f E), ∫ x : κ → 𝔸f E,
    (ψf E ((2⁻¹ : E) * (z.1 * (star x ⬝ᵥ x - α))) : ℂ) ∂volume.withDensity fun x ↦ Φ₀ x

lemma New.SiegelWeil.exists_mixedValue_eq_gaussian_mul {E κ : Type} [Field E] [CMType E]
    [WeilData E]
    [Fintype κ] [DecidableEq κ] {Φ₀ : (κ → 𝔸f E) → ℂ} (hΦ₀ : IsSchwartzBruhat Set.univ Φ₀) :
    ∃ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)), ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f =
        cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) * Φ₀ fun i : κ ↦ (x i).2 := by sorry

lemma New.integral_fourierChar_mul_inv_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    ∫ z : ℝ, 𝐞 (x * z) * ((1 + 2 * π * Complex.I * z : ℂ) ^ (k + 1))⁻¹ =
      x ^ k * cexp (-x) / k ! := by sorry

lemma New.integral_fourierChar_mul_gaussian_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, 𝐞 (a * t) * (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * t) * ‖w‖ ^ 2)) ^ n =
      π ^ n / (n - 1)! * a ^ (n - 1) * cexp (-a) := by sorry

lemma New.integral_gaussian_mul_stdAddChar {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] (Φ₀ : LocallyConstant (κ → 𝔸f E) NNReal) (α : E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
    ∫ x : κ → 𝔸 E, cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) *
        Φ₀ (fun i : κ ↦ (x i).2) *
        stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α))) =
      (∏ v : InfinitePlace E, 𝐞 ((Φ v α).re * z.1 v) *
          (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖w‖ ^ 2)) ^ card κ) *
        ∫ x : κ → 𝔸f E, (ψf E ((2⁻¹ : E) * (z.2.1 * (star x ⬝ᵥ x - α))) : ℂ)
          ∂volume.withDensity fun x : κ → 𝔸f E ↦ Φ₀ x := by sorry

lemma New.classSum_eq_mul_integral {E κ : Type} [Field E] [CMType E] [Fintype κ] [DecidableEq κ]
    (K : Subgroup (Gf E κ)) [hK : IsLevel K] {c : Gf E κ → ℝ}
    (left : (stdSpace E κ).Γ.FixesLeft fun h : G E 1 ↦ c h.2)
    (right : ∀ k ∈ K, ∀ x : Gf E κ, c (x * k) = c x) :
    classSum stdRatPoints K c =
      stdLevelIndex K * ∫ x : G E 1, c x.2 ∂(stdSpace E κ).quotMeasure := by sorry

open scoped Classical in

lemma New.classSum_eq_mul_normDensity {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    [DecidableEq κ] (h_card : 3 ≤ card κ) (K : Subgroup (Gf E κ)) [hK : IsLevel K]
    (Φ₀ : LocallyConstant (κ → 𝔸f E) NNReal)
    (hΦ₀_inv : ∀ k ∈ K, ∀ x : κ → 𝔸f E, Φ₀ ((k : Matrix κ κ (𝔸f E)) *ᵥ x) = Φ₀ x)
    (hΦ₀ : HasCompactSupport Φ₀) {α : E} (hα : star α = α)
    (hα_pos : ∀ v : InfinitePlace E, 0 < (Φ v α).re) :
    let σ (h : Gf E κ) (x : κ → E) : NNReal :=
      if star x ⬝ᵥ x = α then
        Φ₀ (((h⁻¹ : Gf E κ) : Matrix κ κ (𝔸f E)) *ᵥ fun i : κ ↦ (x i : 𝔸f E))
      else 0
    (∀ h : Gf E κ, Summable (σ h)) ∧
    ((classSum stdRatPoints K fun h : Gf E κ ↦ (∑' x : κ → E, σ h x : NNReal) : ℝ) : ℂ) =
      (classSum stdRatPoints K 1 * √√|NumberField.discr E| *
        ∏ v : InfinitePlace E,
          π ^ card κ / (card κ - 1)! * (Φ v α).re ^ (card κ - 1) : ℝ) *
        normDensity Φ₀ α := by sorry

end OneVector

section MassRatio

open NumberField Real MeasureTheory Set New stdLattice Matrix

lemma New.mass_eq_mass_succ_mul_normDensity (E : Type) [Field E] [CMType E] [WeilData E] {j : ℕ}
    (hj : 2 ≤ j) :
    (mass E j : ℂ) = mass E (j + 1) * √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
      (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
      normDensity ((stdLattice E (Fin j ⊕ Unit) : Set (Fin j ⊕ Unit → 𝔸f E)).indicator 1) 1 := by sorry

lemma New.norm_sub_one_le_of_normDensity_eq {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {u : ℕ} (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hn : 4 * u + 12 ≤ Fintype.card n)
    {x : ℂ} (x_ne : x ≠ 0)
    (hx : normDensity ((stdLattice E n : Set (n → 𝔸f E)).indicator 1) 1 =
      x * volÔ E ^ Fintype.card n) :
    ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ := by sorry

lemma New.abs_log_mass_ratio_sub_le (E : Type) [Field E] [CMType E] [WeilData E] (j u : ℕ)
    (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) :
    |log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤
      2 / 2 ^ u := by sorry

end MassRatio
