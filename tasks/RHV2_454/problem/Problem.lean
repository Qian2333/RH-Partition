import New.Spanning.MainTerm.Frequencies
import New.Spanning.RemainingTerms.Box
import New.Spanning.Unfolding.BesselLevelStructure

namespace New.Filling

open NumberField ENNReal Finset Fintype MeasureTheory Measure Real AddSubgroup Matrix ComplexOrder
  SemilocalField Complex

lemma selfDualChar_apply {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (x : 𝔸f E) : S.selfDualChar x = ψf E (algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) * x) := by sorry

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
  (T : Finset (FinPlace E)) [T.StarStable]

noncomputable def charOnPlaces : AddChar (LocProd T) ℂ :=
  S.selfDualChar.compAddMonoidHom (adeleOfLocal T)

section

omit [WeilData E] [T.StarStable]

lemma charOnPlaces_evalPlaces {x : 𝔸f E} (hx : x ∈ integralOff T) :
    S.charOnPlaces T (evalPlaces T x) = S.selfDualChar x := by sorry

lemma continuous_charOnPlaces : Continuous (S.charOnPlaces T) := by sorry

noncomputable def globalChar (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  (∏ v : InfinitePlace E, wave (x.1 v)) * S.charOnPlaces T x.2

lemma continuous_globalChar : Continuous (S.globalChar T) := by sorry

noncomputable def frequencyDecay (ξ : LocProd T) : ℝ :=
  √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O ξ ^ 3 * S.b ^ (𝔰.n ^ 9 * numInfPlaces E)

noncomputable def ratPoint (l : InfinitePlace E → ℂ) (t : E) : (InfinitePlace E → ℂ) × LocProd T :=
  (fun v : InfinitePlace E ↦ l v * Φ v t, ratToPlaces T t)

lemma absNorm_denominator_le {y : E} (hy : y ∈ ratIntegralOff T) :
    Ideal.absNorm (denominator y) ≤ denomIndex O (ratToPlaces T y) := by sorry

lemma frequency_term_le {B : ℝ} (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ}
    (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) {y : E} (hy₀ : y ≠ 0)
    (hyT : y ∈ ratIntegralOff T) :
    (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      (∏ v : InfinitePlace E, |x v| ^ k * B ^ 6) *
        ((∏ v : InfinitePlace E, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
          (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3) := by sorry

theorem sum_frequencies_le (B : ℝ) (k : ℕ) (X : Finset E) (c : InfinitePlace E → ℂ)
    (x : InfinitePlace E → ℝ) (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) (hX₀ : ∀ y ∈ X, y ≠ 0)
    (hXT : ∀ y ∈ X, y ∈ ratIntegralOff T) :
    ∑ y ∈ X, (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      ∏ v : InfinitePlace E, |x v| ^ k * (S.b * B ^ 2) ^ 3 := by sorry

lemma measurePreserving_scale_evalPlaces {r : InfinitePlace E → ℝ}
    (hr : ∀ v : InfinitePlace E, 0 < r v) :
    MeasurePreserving (fun z : 𝔸 E ↦ (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2))
      (volume.restrict (Set.univ ×ˢ (integralOff T : Set (𝔸f E))))
      (ENNReal.ofReal (volÔ E / ∏ v : InfinitePlace E, r v ^ 2) • volume) := by sorry

end

lemma coe_stdAddChar_apply {E : Type*} [Field E] [NumberField E] (x : 𝔸 E) :
    (New.stdAddChar E x : ℂ) = fourierChar (-∑ v : InfinitePlace E, 2 * (x.1 v).re) * ψf E x.2 := by sorry

lemma wave_two_pi_I_mul (w : ℂ) : wave (2 * π * .I * w) = fourierChar (2 * w.re) := by sorry

omit [WeilData E] [T.StarStable] in

lemma stdAddChar_div_deltaE {y : E} (hy : y ∈ ratIntegralOff T) {z : 𝔸 E}
    (hz : z.2 ∈ integralOff T) :
    (New.stdAddChar E (toAdele (y / S.deltaE) * -z) : ℂ) =
      (∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v)) *
        S.charOnPlaces T (ratToPlaces T y * evalPlaces T z.2) := by sorry

omit [WeilData E] [T.StarStable] in

lemma mem_ratIntegralOff_of_transform_ne_zero {G : 𝔸 E → ℂ}
    (hG : ∀ a ∈ Ô E, ∀ z : 𝔸 E, G ((0, a - adeleOfLocal T (evalPlaces T a)) + z) = G z) {y : E}
    (hy : ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z ≠ 0) :
    y ∈ ratIntegralOff T := by sorry

noncomputable def extendToAdeles (r : InfinitePlace E → ℝ)
    (F : (InfinitePlace E → ℂ) × LocProd T → ℝ) : 𝔸 E → ℝ :=
  (Set.univ ×ˢ (integralOff T : Set (𝔸f E))).indicator fun z : 𝔸 E ↦
    F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2)

section ExtendToAdeles

variable {r : InfinitePlace E → ℝ} {F : (InfinitePlace E → ℂ) × LocProd T → ℝ}

section

omit [WeilData E] [T.StarStable]

lemma extendToAdeles_of_mem {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
    extendToAdeles T r F z = F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2) := by sorry

lemma extendToAdeles_of_notMem {z : 𝔸 E} (hz : z.2 ∉ integralOff T) :
    extendToAdeles T r F z = 0 := by sorry

lemma extendToAdeles_toAdele {y : E} (hy : y ∈ ratIntegralOff T) :
    extendToAdeles T r F (toAdele y) = F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y) := by sorry

lemma extendToAdeles_sub_adeleOfLocal_add {a : 𝔸f E} (ha : a ∈ Ô E) (z : 𝔸 E) :
    extendToAdeles T r F ((0, a - adeleOfLocal T (evalPlaces T a)) + z) =
      extendToAdeles T r F z := by sorry

lemma integrable_extendToAdeles (hr : ∀ v : InfinitePlace E, 0 < r v) (hF : Integrable F) :
    Integrable (extendToAdeles T r F) := by sorry

lemma lowerSemicontinuousAt_extendToAdeles {y : E} (hy : y ∈ ratIntegralOff T)
    (hF : LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y)) :
    LowerSemicontinuousAt (extendToAdeles T r F) (toAdele y) := by sorry

lemma integral_stdAddChar_mul_extendToAdeles (hr : ∀ v : InfinitePlace E, 0 < r v)
    (hF : Integrable F) {y : E} (hy : y ∈ ratIntegralOff T) {ξ : (InfinitePlace E → ℂ) × LocProd T}
    (hξ : ξ = ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) :
    ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (extendToAdeles T r F z : ℂ) =
      (volÔ E / ∏ v : InfinitePlace E, r v ^ 2 : ℝ) •
        ∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x := by sorry

end

end ExtendToAdeles

omit [WeilData E] [T.StarStable] in

lemma sum_ratPoint_le_mul_add_integral_of_fourier_le {r : InfinitePlace E → ℝ}
  (hr : ∀ v : InfinitePlace E, 0 < r v)
    {V : Finset Eˣ} (hV : ∀ t ∈ V, (t : E) ∈ ratIntegralOff T)
    {β : (InfinitePlace E → ℂ) × LocProd T → ℝ} {ε M : ℝ}
    (hβ : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) ≤ ε)
    {F : (InfinitePlace E → ℂ) × LocProd T → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (hM_nonneg : 0 ≤ M) (hF_lsc : ∀ t ∈ V,
      LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)))
    (hF_hat : ∀ ξ : (InfinitePlace E → ℂ) × LocProd T, IsUnit ξ →
      ‖∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x‖ ≤ β ξ * M) :
    ∑ t ∈ V, F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)) ≤
      volÔ E / (∏ v : InfinitePlace E, r v ^ 2) *
        (ε * M + ∫ x : (InfinitePlace E → ℂ) × LocProd T, F x) := by sorry

abbrev GlobalHead : Type := ℕ → (InfinitePlace E → ℂˣ) × (LocProd T)ˣ

noncomputable abbrev unitOrOneAtPlaces (x : (InfinitePlace E → ℂ) × LocProd T) :
    (InfinitePlace E → ℂˣ) × (LocProd T)ˣ :=
  Prod.map (unitOrOne ∘ ·) unitOrOne x

abbrev IsGlobalSieveSystem (n : ℕ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (En : ℝ)
    (Λ : ℕ → GlobalHead T → ℝ) (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) : Prop :=
  SieveSystem (unitOrOneAtPlaces T)
    (Prod.map (fun z : InfinitePlace E → ℂˣ ↦ (fun w : ℂˣ ↦ ((w⁻¹ : ℂˣ) : ℂ)) ∘ z)
      fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
    n J (S.globalChar T) En Λ β

def BoundsDecay (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) (ε : ℝ) : Prop :=
  ∀ (a : ℕ) (c : InfinitePlace E → ℂ), (∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |S.realM v| / S.M) →
    ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ c v / S.frameScaleSq v a) y) ≤ ε

noncomputable def scaledEntry (a : ℕ) (t : Eˣ) : (InfinitePlace E → ℂ) × LocProd T :=
  ratPoint T (fun v : InfinitePlace E ↦ (S.frameScaleSq v a : ℂ)) (t : E)

noncomputable def scaledHead {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (t : Eˣ) : GlobalHead T :=
  fun a : ℕ ↦ unitOrOneAtPlaces T (S.scaledEntry T a (padTuple (fun j : Fin i ↦ (p j : Eˣ)) t a))

noncomputable def poissonConst (a : ℕ) : ℝ :=
  volÔ E / ∏ v : InfinitePlace E, S.frameScaleSq v a ^ 2

omit [WeilData E] in
lemma poissonConst_nonneg (a : ℕ) : 0 ≤ S.poissonConst a := by sorry

noncomputable def entryDensity (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (i : ℕ)
    (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1)
    (Function.update (S.scaledHead T p 1) i (unitOrOneAtPlaces T x))
    (Function.update (S.scaledHead T q 1) i (unitOrOneAtPlaces T x))

noncomputable def densitySum (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) : ℕ → ℝ
  | 0 => (J 0 (S.scaledHead T (A := A) ![] 1) (S.scaledHead T (A := A) ![] 1)).re
  | i + 1 => ∑ t ∈ A, (S.entryDensity T A J i (S.scaledEntry T i t)).re

section OneEntryFewer

variable {A : Finset Eˣ} {n : ℕ} {J : ℕ → GlobalHead T → GlobalHead T → ℂ} {massBound ε : ℝ}
  {Λ : ℕ → GlobalHead T → ℝ} {β : (InfinitePlace E → ℂ) × LocProd T → ℝ}

omit [WeilData E] [T.StarStable]

lemma entryDensity_scaledEntry (i : ℕ) (t : Eˣ) :
    S.entryDensity T A J i (S.scaledEntry T i t) =
      ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1) (S.scaledHead T p t) (S.scaledHead T q t) := by sorry

lemma scaledHead_snoc {i : ℕ} (p : Fin i → A) (t : A) :
    S.scaledHead T (Fin.snoc p t : Fin (i + 1) → A) 1 = S.scaledHead T p t := by sorry

lemma entryDensity_nonneg (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ} (hi : i ≤ n) :
    0 ≤ S.entryDensity T A J i := by sorry

lemma lowerSemicontinuousAt_entryDensity (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ}
    (hi : i ≤ n) (t : Eˣ) :
    LowerSemicontinuousAt
      (fun x : (InfinitePlace E → ℂ) × LocProd T ↦ (S.entryDensity T A J i x).re)
      (S.scaledEntry T i t) := by sorry

lemma densitySum_succ_le [S.IsAdmissible] (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    (K : S.IsGlobalSieveSystem T n J massBound Λ β) (hβ : S.BoundsDecay T β ε) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 +
        (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re) := by sorry

lemma re_le_of_last_entries_ne [S.IsAdmissible]
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ} (hi : i < n)
    {t s : A} (hts : t ≠ s) (p q : Fin i → A) :
    (J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)).re ≤
      ε * (Λ (i + 1) (S.scaledHead T p t) * Λ (i + 1) (S.scaledHead T q s)) := by sorry

lemma re_sum_sum_le_densitySum_add [S.IsAdmissible]
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re ≤
      S.densitySum T A J i + ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 := by sorry

lemma densitySum_succ_le_mul_densitySum_add [S.IsAdmissible]
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (S.densitySum T A J i + 2 * (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2)) := by sorry

lemma densitySum_le [S.IsAdmissible]
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {Γ : ℝ}
    (hΓ : ∀ i ≤ n, (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 ≤
      Γ * ∏ a ∈ range i, S.poissonConst a) {i : ℕ} (hi : i ≤ n + 1) :
    S.densitySum T A J i ≤ (∏ a ∈ range i, S.poissonConst a) * (massBound + 2 * i * Γ * ε) := by sorry

end OneEntryFewer

section

omit [WeilData E]

lemma frameScaleSq_le_realM_pow [S.IsAdmissible] (v : InfinitePlace E) (a : ℕ) :
    S.frameScaleSq v a ≤ |S.realM v| ^ (2 * 𝔰.ϱ) / S.N := by sorry

lemma prod_abs_realM : ∏ v : InfinitePlace E, |S.realM v| =
    (S.M * rootDiscr E / (2 * π)) ^ numInfPlaces E := by sorry

noncomputable def decayConst : ℝ :=
  ∏ v : InfinitePlace E,
    𝔰.scaledVolumeRatio * (|S.realM v| ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)

lemma decayConst_nonneg : 0 ≤ S.decayConst := by sorry

omit [T.StarStable] in

lemma boundsDecay_prod [S.IsAdmissible] :
    S.BoundsDecay T
      (fun ξ : (InfinitePlace E → ℂ) × LocProd T ↦
        (∏ v : InfinitePlace E, 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) *
          dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ.1 v‖⁻¹) * S.frequencyDecay T ξ.2)
      (S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)) := by sorry

end

noncomputable def headProduct {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : E :=
  ∏ a ∈ range j, (padTuple (fun l : Fin i ↦ (p l : Eˣ)) 1 a : Eˣ)

omit [CMType E] [WeilData E] in
lemma headProduct_ne_zero {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ≠ 0 := by sorry

omit [WeilData E] [T.StarStable] in
lemma headProduct_mem_ratIntegralOff {A : Finset Eˣ} (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ∈ ratIntegralOff T := by sorry

omit [CMType E] [WeilData E] in

lemma headProduct_injective {A : Finset Eˣ} {i : ℕ} :
    Function.Injective fun (p : Fin i → A) (j : Fin i) ↦ headProduct p (j + 1) := by sorry

omit [WeilData E] [T.StarStable] in

lemma prod_max_inv_norm_mul_sqrt_genIndex_le {δ : E} (hδ₀ : δ ≠ 0) (hδT : δ ∈ ratIntegralOff T)
    {c : InfinitePlace E → ℂ} {r : ℝ} (hc : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ r)
    (hδ : ∀ v : InfinitePlace E, ‖Φ v δ‖ ≤ r) :
    (∏ v : InfinitePlace E, max 1 ‖c v * Φ v δ‖⁻¹) * √(genIndex (ratToPlaces T δ)) ≤
      r ^ numInfPlaces E := by sorry

section

omit [WeilData E]

lemma inv_norm_prod_frameScaleSq_le [S.IsAdmissible] (v : InfinitePlace E) {j : ℕ} (hj : j ≤ 𝔰.ϱ) :
    ‖(∏ a ∈ range j, S.frameScaleSq v a : ℂ)‖⁻¹ ≤ S.b ^ (60 * 𝔰.n ^ 2) := by sorry

noncomputable def globalWeight (i : ℕ) (p : GlobalHead T) : ℝ :=
  (∏ v : InfinitePlace E, headWeight (S.b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i ((·.1 v) ∘ p)) *
    finHeadWeight (𝔰.n ^ 6) i ((·.2) ∘ p)

omit [T.StarStable] in
lemma globalWeight_nonneg (i : ℕ) (p : GlobalHead T) : 0 ≤ S.globalWeight T i p := by sorry

open scoped Classical in
omit [T.StarStable] in

lemma globalWeight_scaledHead [S.IsAdmissible] {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) :
    let c (j : Fin i) (v : InfinitePlace E) : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
    S.globalWeight T i (S.scaledHead T p 1) = ∏ j : Fin i,
      (∏ v : InfinitePlace E,
        if ‖c j v * Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (60 * 𝔰.n ^ 2) then
          max 1 ‖c j v * Φ v (headProduct p (j + 1))‖⁻¹ ^ 𝔰.n ^ 6 else 0) *
      if ratToPlaces T (headProduct p (j + 1)) ∈ O then
        √(genIndex (ratToPlaces T (headProduct p (j + 1)))) ^ 𝔰.n ^ 6 else 0 := by sorry

omit [T.StarStable] in

lemma isIntegral_headProduct_and_norm_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) {p : Fin i → A}
    (hp : S.globalWeight T i (S.scaledHead T p 1) ≠ 0) (j : Fin i) :
    IsIntegral ℤ (headProduct p (j + 1)) ∧
      ∀ v : InfinitePlace E, ‖Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (120 * 𝔰.n ^ 2) := by sorry

omit [T.StarStable] in

lemma globalWeight_scaledHead_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) (p : Fin i → A) :
    S.globalWeight T i (S.scaledHead T p 1) ≤ S.b ^ (120 * 𝔰.n ^ 8 * numInfPlaces E * i) := by sorry

omit [T.StarStable] in

lemma sum_globalWeight_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    ∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1) ≤
      S.b ^ (130 * 𝔰.n ^ 9 * numInfPlaces E) := by sorry

lemma one_le_pow_mul_prod_poissonConst [S.IsAdmissible] {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    1 ≤ S.b ^ (100 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by sorry

omit [T.StarStable] in

lemma sq_sum_globalWeight_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    (∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1)) ^ 2 ≤
      S.b ^ (400 * 𝔰.n ^ 9 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by sorry

end

omit [WeilData E] [T.StarStable] in

theorem sieve [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T)
    {J_T : ℕ → (ℕ → (LocProd T)ˣ) → (ℕ → (LocProd T)ˣ) → ℂ} {mass_T : ℝ} {U : Finset Eˣ}
    (hJ_T : SieveSystem unitOrOne
      (fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
      𝔰.ϱ J_T (S.charOnPlaces T) mass_T (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T))
    (hU : U ⊆ A) :

    let x (v : InfinitePlace E) (p : Fin 𝔰.ϱ → A) (t : Eˣ) (i : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v i * Φ v (padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t i : Eˣ))

    let y (p : Fin 𝔰.ϱ → A) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
      Units.map (ratToPlaces T) ∘ padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t
    (∑ t ∈ U, ∑ p : Fin 𝔰.ϱ → A, ∑ q : Fin 𝔰.ϱ → A,
        (∏ v : InfinitePlace E, (S.besselSystem v).bandLimit 𝔰.n (x v p t) (x v q t)) *
          J_T 𝔰.n (y p t) (y q t)).re ≤
      (∏ i ∈ range 𝔰.n, S.poissonConst i) *
        ((∏ v : InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) * mass_T +
          S.b ^ (2403 * 𝔰.n ^ 9 * numInfPlaces E) * S.decayConst) := by sorry

end New.Filling
