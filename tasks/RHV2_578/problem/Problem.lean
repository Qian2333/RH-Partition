import New.Spanning.Frames.FiberMeasures
import New.Spanning.Frames.TopCorrelation

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Set ENNReal SemilocalField FloorGroups InnerProductSpace
  ComplexOrder Function PlaceData Filter Finset

section FiberPairing

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {j : Type} [Fintype j]

open scoped Classical in

def PlaceData.fiberPairing (e : 𝔰.BesselIndex → A) : ℂ :=
  if h : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e then
    ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * h.choose),
      scaledOrbitalIntegral Z q (k * h.choose)⟫_ℂ ∂F.measureH
  else 0

lemma mul_inv_mem_besselH_of_orbitPoint_eq {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l l' : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ)
    (hl' : l' ∈ T.floorGroup 𝔰.ϱ) (h_point : orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l) :
    l' * l⁻¹ ∈ T.besselH := by sorry

lemma PlaceData.fiberPairing_orbitPoint {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q (orbitPoint 𝔰.top l) =
      ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * l),
        scaledOrbitalIntegral Z q (k * l)⟫_ℂ ∂F.measureH := by sorry

lemma mulVec_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) {e : 𝔰.BesselIndex → A}
    (he : e ∈ lastVectorQuadric T) : (l : GL 𝔰.BesselIndex A).val *ᵥ e ∈ lastVectorQuadric T := by sorry

def PlaceData.headSumNormSq (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) : ℂ :=
  ∑ a : j, ∑ b : j, R a b * ⟪scaledOrbitalIntegral Z (ω a) l, scaledOrbitalIntegral Z (ω b) l⟫_ℂ

lemma PlaceData.headSumNormSq_eq_sum {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {j : Type} [Fintype j] (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) :
    headSumNormSq Z R ω l = ∑ x : Z.Cosets × Z.Cosets,
      star (fun a : j ↦ scaledOrbitalIntegral Z (ω a) l x) ⬝ᵥ R *ᵥ fun a : j ↦
        scaledOrbitalIntegral Z (ω a) l x := by sorry

lemma PlaceData.headSumNormSq_nonneg {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (l : T.G) : 0 ≤ headSumNormSq Z R ω l := by sorry

lemma orbitPoint_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    orbitPoint 𝔰.top l ∈ lastVectorQuadric T := by sorry

namespace IntegralPlace.IsLargeLatticeData

lemma two_le_card {F : PlaceData ι T (m + 1)} [_h : P.IsLargeLatticeData F] :
    2 ≤ Fintype.card 𝔰.κ := by sorry

lemma lintegral_headSumNormSq_eq {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) {j : Type}
    [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∫⁻ g : T.G, ENNReal.ofReal (headSumNormSq Z R ω (g * l)).re ∂F.measureH =
      ENNReal.ofReal
        (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (orbitPoint 𝔰.top l)).re := by sorry

lemma sum_fiberPairing_nonneg {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) {j : Type}
    [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (e : 𝔰.BesselIndex → A) : 0 ≤ ∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) e := by sorry

lemma _root_.New.Floors.PlaceData.scaledOrbitalIntegral_mul_left {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (r : ℕ → Aˣ) {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup)
      (l : T.G) :
    scaledOrbitalIntegral Z r (k * l) = scaledOrbitalIntegral Z r l := by sorry

lemma _root_.New.Floors.sum_indicator_mul_le_of_inv_mul_mem {G i : Type*} [Group G] [Fintype i]
    {K : Subgroup G} {β : i → G} (h_sep : ∀ θ θ' : i, (β θ)⁻¹ * β θ' ∈ K → θ = θ') {g : G}
    {c : i → ℝ≥0∞} {b : ℝ≥0∞} (h_le : ∀ θ : i, g * β θ ∈ K → c θ ≤ b) :
    ∑ θ : i, (K : Set G).indicator (fun _ : G ↦ c θ) (g * β θ) ≤ b := by sorry

lemma sum_headSumNormSq_le_fiberPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {j : Type} [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef)
    (ω : j → ℕ → Aˣ) {e : 𝔰.BesselIndex → A} {i : Type} [Fintype i] {l : i → T.G}
    (hl : ∀ θ : i, l θ ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l θ) = e)
    (h_sep : ∀ θ θ' : i, l θ * (l θ')⁻¹ ∈ F.congruenceSubgroup → θ = θ') :
    F.measureH F.congruenceSubgroup * ∑ θ : i, ENNReal.ofReal (headSumNormSq Z R ω (l θ)).re ≤
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) e).re := by sorry

lemma fiberPairing_mulVec {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) {l : T.G}
    (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q ((k : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top l) =
      fiberPairing Z p q (orbitPoint 𝔰.top l) := by sorry

lemma exists_isCompact_fiberPairing_support {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧
      C ⊆ T.floorGroup 𝔰.ϱ ∧
      ∀ e : 𝔰.BesselIndex → A, fiberPairing Z p q e ≠ 0 → e ∈ orbitPoint 𝔰.top '' C := by sorry

lemma exists_section_orbitPoint {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]
    [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∃ σ : (𝔰.BesselIndex → A) → T.G, Tendsto σ (nhds (orbitPoint 𝔰.top l)) (nhds 1) ∧
      ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
        σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x := by sorry

lemma eventually_fiberPairing_eq {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
      fiberPairing Z p q x = fiberPairing Z p q (orbitPoint 𝔰.top l) := by sorry

lemma exists_step_function_eqOn_fiberPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] :
    ∃ Φ : (𝔰.BesselIndex → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric T, Φ e = fiberPairing Z p q e := by sorry

lemma floorForm_top_eq_integral_floorQuadric {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] (ξ : A) {Φ : (𝔰.BesselIndex → A) → ℂ}
    (hΦ : Continuous Φ) (Φ_eq : ∀ e ∈ lastVectorQuadric T, Φ e = fiberPairing Z p q e) :
    F.floorForm 𝔰.ϱ p q Z.besselVector
        (fun x : T.G ↦ P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)) =
      ∫ e : 𝔰.BesselIndex → A, P.ψ (ξ * (T.splitGram *ᵥ e) 𝔰.z) * Φ e
        ∂F.floorQuadricMeasure 𝔰.top := by sorry

end IntegralPlace.IsLargeLatticeData

end FiberPairing

section TopDensity

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j] {N : A}

def PlaceData.lastEntryDensity (π : Aˣ) [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) :
      ℂ :=
  (P.modulus π)⁻¹.toReal * ∫ x : 𝔰.κ → A, fiberPairing Z p q (vectorOfLastEntry π (p 𝔰.ϱ) x)
    ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (p 𝔰.ϱ))

variable {π : Aˣ} [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]

namespace IntegralPlace.IsLargeLatticeData

lemma integral_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) (ξ : A) :
    let f (t : A) : ℂ := P.ψ (ξ * t) *
      lastEntryDensity π Z (update p 𝔰.ϱ (unitOrOne t)) (update q 𝔰.ϱ (unitOrOne t))
    Integrable f ∧ ∫ t : A, f t = F.floorForm 𝔰.ϱ p q Z.besselVector
      fun x : (latticeMiddleGram 𝔰 N).G ↦
        P.ψ (ξ * (latticeMiddleGram 𝔰 N).frameGram x.val 𝔰.top 𝔰.top) := by sorry

lemma continuous_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) :
    Continuous (lastEntryDensity π Z).uncurry := by sorry

lemma integrable_fiberPairing_vectorOfLastEntry {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A]
    (hN : π * star ↑π = N) (t : A) :
    Integrable (fun x : 𝔰.κ → A ↦ fiberPairing Z p q (vectorOfLastEntry π t x))
      (P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)) := by sorry

lemma _root_.New.Floors.PlaceData.sum_lastEntryDensity_eq
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) =
      (P.modulus π)⁻¹.toReal * ∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
        fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t) := by sorry

lemma sum_lastEntryDensity_nonneg {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N)
    {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) := by sorry

lemma sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N)
    {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) ∧
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b)).re =
        (P.modulus π)⁻¹ * ∫⁻ x : 𝔰.κ → A, ENNReal.ofReal
            (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x)).re
          ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t) := by sorry

end IntegralPlace.IsLargeLatticeData

end TopDensity

end New.Floors

end
