import New.Spanning.RemainingTerms.OneRealPlace
import New.Spanning.Unfolding.AmplitudeSums

noncomputable section

open MeasureTheory Fintype Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

def boxCutoff (S : Filling E 𝔰) (c : S.Classes) :
    (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal :=
  S.boxedPoints.indicator (S.classCutoff c)

def besselCutNormSq (S : Filling E 𝔰) (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  ∏ v : NumberField.InfinitePlace E, ‖(S.besselSystem v).besselFn .cut (y v)‖ₑ ^ 2

def schurWeight (S : Filling E 𝔰) (c : S.Classes) (γ : S.G E) (i : ℕ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) *
    ∏ v : NumberField.InfinitePlace E,
      ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + i))

def schurIntegral (S : Filling E 𝔰) (c c' : S.Classes) (γ : S.G E) (i : ℕ) : ENNReal :=
  ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
    S.boxCutoff c y * S.besselCutNormSq y * S.schurWeight c' γ i y

variable {S : Filling E 𝔰}

omit [HasPrimitiveRoot5040 E] in

lemma inCut_of_besselKernel_ne_zero {γ : S.G E} {y : NumberField.InfinitePlace E → 𝔰.G₁}
    (h_kernel : S.besselKernel .cut γ y ≠ 0) (v : NumberField.InfinitePlace E) :
    InCut (y v) S.b ∧ InCut (((S.ratToInf γ)⁻¹ * y) v) S.b := by sorry

@[fun_prop]
lemma measurable_boxCutoff {c : S.Classes} [S.IsAdmissible] : Measurable (S.boxCutoff c) := by sorry

omit [HasPrimitiveRoot5040 E] in
@[fun_prop]
lemma measurable_besselCutNormSq : Measurable S.besselCutNormSq := by sorry

@[fun_prop]
lemma measurable_schurWeight {c : S.Classes} {γ : S.G E} [S.IsAdmissible] (shift : ℕ) :
    Measurable (S.schurWeight c γ shift) := by sorry

lemma amplitudeMajorant_sq_le {c c' : S.Classes} {γ : S.G E} [S.IsAdmissible] (shift : ℕ) :
    S.amplitudeMajorant .cut c c' γ ^ 2 ≤
      S.schurIntegral c c' γ shift * S.schurIntegral c' c γ⁻¹ shift := by sorry

lemma lintegral_cutoff_mul_eq_mul_right {G Γ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Group Γ] [Countable Γ] (ν : Measure G) [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal} (p_meas : Measurable p)
    (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (t : G) :
    ∫⁻ u : G, p u * F u ∂ν = ∫⁻ u : G, F (u * t) * p u ∂ν := by sorry

lemma lintegral_cutoff_mul_le_of_average {G Γ Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [Group Γ] [Countable Γ] [MeasurableSpace Y] (ν : Measure G) [SFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal}
    (p_meas : Measurable p) (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (m : Measure Y) [SFinite m]
    {t : Y → G} (t_meas : Measurable t) {B : Set Y} (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤)
    {C : ENNReal} (h_bound : ∀ u : G, ∫⁻ x in B, F (u * t x) ∂m ≤ m B * C) :
    ∫⁻ u, p u * F u ∂ν ≤ ∫⁻ u, C * p u ∂ν := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma enorm_besselSystem_cut_mul (v : NumberField.InfinitePlace E) {u : 𝔰.G₁} (hu : u ∈ besselU)
    (y : 𝔰.G₁) :
    ‖(S.besselSystem v).besselFn .cut (u * y)‖ₑ = ‖(S.besselSystem v).besselFn .cut y‖ₑ := by sorry

lemma lintegral_classCutoff_mul_sq_le [S.IsAdmissible] (c : S.Classes) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.classCutoff c y * S.besselCutNormSq y ≤
      ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma lintegral_eq_lintegral_orbit
    {f : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (hf : Measurable f) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, f y =
      ∫⁻ a : NumberField.InfinitePlace E → 𝔰.G₁,
          ∫⁻ u : NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0,
            f ((fun v : NumberField.InfinitePlace E ↦ (u v : 𝔰.G₁)) * a) ∂Measure.pi
              fun _ ↦ 𝔰.besselHaar₀
        ∂Measure.pi fun _ ↦ orbitMeasure 𝔰.besselHaar₀ volume := by sorry

lemma lintegral_boxCutoff_le_of_average {X : Type*} [MeasurableSpace X] [S.IsAdmissible]
    (c : S.Classes) (m : Measure X) [SFinite m]
    {s : X → NumberField.InfinitePlace E → 𝔰.G₁} (s_meas : Measurable s)
    (hs : ∀ (x : X) (v : NumberField.InfinitePlace E), s x v ∈ besselU0)
    {F : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (F_meas : Measurable F)
    (hF : ∀ u ∈ S.classUnipotent₀ c, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      F (S.ratToInf u * y) = F y)
    (B : Set X) (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤) {C : ENNReal}
    (h_bound : ∀ u : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, u v ∈ besselU0) →
      ∀ y ∈ S.boxedPoints, ∫⁻ x in B, F (u * s x * y) ∂m ≤ m B * C) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.boxCutoff c y * S.besselCutNormSq y * F y ≤
      C * (ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord) := by sorry

end New.Filling

end
