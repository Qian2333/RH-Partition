import New.Spanning.Bessel.OpenCellPairing
import New.Spanning.RemainingTerms.SchurOrbit
import New.Spanning.Unfolding.TermStructure

section SecondMoment

open MeasureTheory ENNReal Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

open scoped Classical in

noncomputable def secondMoment (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) :
    ℝ :=
  ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL with s ∈ Ω,
    ‖A c s c'‖ ^ 2 / S.unipotentCovolume ^ 2

noncomputable def linkSecondMoment (T : Set (S.G E)) (Ω : Set S.ResidueGL) : ℝ≥0∞ :=
  ∑' (c : S.Classes) (c' : S.Classes) (s : Ω)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)),
    ‖S.amplitudeSum .cut (T ∩ link ⁻¹' {Λ}) c s.val c'‖ₑ ^ 2

lemma amplitudeSum_eq_inter_compl_add_inter [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T U : Set (S.G E)) {side : FullOrCut} :
    S.amplitudeSum side T = S.amplitudeSum side (T ∩ Uᶜ) + S.amplitudeSum side (T ∩ U) := by sorry

lemma secondMoment_nonneg {A : S.Classes → S.ResidueGL → S.Classes → V} {Ω : Set S.ResidueGL} :
    0 ≤ secondMoment A Ω := by sorry

lemma sqrt_secondMoment_add_le {A B : S.Classes → S.ResidueGL → S.Classes → V}
    {Ω : Set S.ResidueGL} :
    √(secondMoment (A + B) Ω) ≤ √(secondMoment A Ω) + √(secondMoment B Ω) := by sorry

lemma sum_norm_amplitudeSum_sub_cut_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑ c' : S.Classes, ‖S.amplitudeSum .full U c s c' - S.amplitudeSum .cut U c s c'‖ ≤
      S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * Core.numInfPlaces E))⁻¹ / 2 := by sorry

lemma card_residueGL_mul_b_pow_le :
    (Fintype.card S.ResidueGL : ℝ) * S.b ^ 40 ≤
      (S.b ^ (𝔰.k ^ 3 * Core.numInfPlaces E) * 2) ^ 2 := by sorry

lemma secondMoment_sub_cut_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) {Ω : Set S.ResidueGL} :
    secondMoment (S.amplitudeSum .full U - S.amplitudeSum .cut U) Ω ≤
      (S.b ^ 40)⁻¹ * S.identitySecondMoment := by sorry

end New.Filling

end SecondMoment

section SizeOfBlocks

open DoubleCoset MeasureTheory Matrix Finset Set ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {T : Set (S.G E)}

lemma eq_one_of_mul_eq_mul_of_termDisc_ne_zero {c c' : S.Classes} {γ w p : S.G E}
    (hγ : S.termDisc γ ≠ 0) (hp : p ∈ S.classUnipotent₀ c) (hw : w ∈ S.classUnipotent c')
    (h_eq : p * γ = γ * w) : w = 1 := by sorry

open scoped Classical in

lemma tsum_ite_representative_eq_one {c c' : S.Classes}
    {ρ : DoubleCoset.Quotient (S.classUnipotent₀ c) (S.classUnipotent c') → S.G E}
    (hρ : ∀ q : DoubleCoset.Quotient (S.classUnipotent₀ c : Set (S.G E))
      (S.classUnipotent c' : Set (S.G E)),
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') (ρ q) = q) {γ : S.G E}
    (hγ : S.termDisc γ ≠ 0) :
    ∑' (a : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c)) (b : S.classUnipotent c'),
      (if ρ ⟦(a : S.classUnipotent c) * γ * (b : S.G E)⁻¹⟧ =
          (a : S.classUnipotent c) * γ * (b : S.G E)⁻¹ then (1 : ℝ≥0∞) else 0) = 1 := by sorry

variable [S.IsAdmissible]

theorem enorm_integral_besselKernel_le [HasPrimitiveRoot5040 E] {γ : S.G E} (h_near : S.IsNear γ)
    (h_disc : S.termDisc γ ≠ 0) {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (ω_meas : Measurable ω) (ω_le : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁, ω y ≤ 1)
    (ω_inv : ∀ t y : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, t v ∈ besselFixer) → ω (t * y) = ω y)
    (ω_box : ∀ (y : NumberField.InfinitePlace E → 𝔰.G₁) (v : NumberField.InfinitePlace E),
      ω y ≠ 0 → InCut (y v) S.b → y v ∈ frameBox S.frameBoxRadius)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_pairingBound : ∏ v : NumberField.InfinitePlace E,
      pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg
      S.frameBoxRadius (Fintype.card (S.besselSystem v).Index) ≤ ε ^ 2) :
    ‖∫ y : NumberField.InfinitePlace E → 𝔰.G₁, (ω y).toReal • S.besselKernel .cut γ y‖ₑ ≤
      .ofReal ε +
      ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
        ω y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ := by sorry

lemma exists_isNearRepresentative_of_besselKernel_ne_zero [HasPrimitiveRoot5040 E]
    {c c' : S.Classes} {γ : S.G E}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.besselKernel .cut γ y ≠ 0)
    (h_reduced : S.reducedIndicator y ≠ 0) :
    ∃ δ : S.G E, S.IsNearRepresentative c c' δ ∧
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') δ =
        DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ := by sorry

lemma isIntegral_termDisc {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') : IsIntegral ℤ (S.termDisc γ) := by sorry

lemma toReal_smul_besselKernel_eq_zero [HasPrimitiveRoot5040 E] {c c' : S.Classes} {γ : S.G E}
    (h_none : ∀ δ : S.G E, S.IsNearRepresentative c c' δ →
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') δ ≠
        DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    (S.reducedIndicator y).toReal • S.besselKernel .cut γ y = 0 := by sorry

open scoped Classical in
omit [S.IsAdmissible] in

lemma tsum_representative_weight_eq_one {c c' : S.Classes}
    {ρ : DoubleCoset.Quotient (S.classUnipotent₀ c) (S.classUnipotent c') → S.G E}
    (hρ : ∀ q : DoubleCoset.Quotient (G := S.G E) (S.classUnipotent₀ c) (S.classUnipotent c'),
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') (ρ q) = q)
    {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞} (hω : S.IsBoxPartitionOfUnity c ω)
    (hT : S.IsStable T) (h_disc : ∀ γ ∈ T, S.termDisc γ ≠ 0) {γ : S.G E} (hγ : γ ∈ T)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c × S.classUnipotent c',
      (if ρ ⟦u.1 * γ * u.2⁻¹⟧ = u.1 * γ * u.2⁻¹ then 1 else 0) *
        ω (S.ratToInf u.1 * y) = 1 := by sorry

variable [HasPrimitiveRoot5040 E]

open scoped Classical in

lemma enorm_amplitudeSum_le_orbitBound_top (hT : S.IsStable T)
    (h_disc : ∀ γ ∈ T, S.termDisc γ ≠ 0) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'),
      if S.IsNearRepresentative c c' γ then
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ))
      else 0 := by sorry

lemma isNear_of_amplitudeMajorant_ne_zero {c c' : S.Classes} {γ : S.G E}
    (hγ : S.amplitudeMajorant .cut c c' γ ≠ 0) : S.IsNear γ := by sorry

open scoped Classical in

lemma enorm_amplitudeSum_le_of_termDiscNorm_le (hT : S.IsStable T) {j : Fin (𝔰.ϱ + 2)}
    (h_cell : ∀ γ ∈ T, S.HasCellRank j γ)
    (h_disc_le : ∀ γ ∈ T, S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm j γ)
    {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    (h_not_rank_zero : ∀ γ ∈ T ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'),
      if S.IsNearRepresentative c c' γ then
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))
      else 0 := by sorry

lemma enorm_amplitudeSum_le_orbitBound (hT : S.IsStable T) {j : Fin (𝔰.ϱ + 2)}
    (h_cell : ∀ γ ∈ T, S.HasCellRank j γ) {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    (h_not_rank_zero : ∀ γ ∈ T ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : {γ ∈ T ∩ S.termsOver c s c' | S.Agrees s ∧ S.IsNearRepresentative c c' γ},
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ)) := by sorry

lemma hasSum_amplitudeSum_fibre {side : FullOrCut} {ι : Type} (f : S.G E → ι) (c : S.Classes)
    (s : S.ResidueGL) (c' : S.Classes) :
    HasSum (fun i : ι ↦ S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c')
      (S.amplitudeSum side T c s c') := by sorry

lemma enorm_amplitudeSum_le_tsum_fibre {ι : Type} (f : S.G E → ι) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' i : ι, ‖S.amplitudeSum .cut (T ∩ f ⁻¹' {i}) c s c'‖ₑ := by sorry

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in

lemma hasCellRank_cellRank_of_mem {γ : S.G E} (hγ : γ ∈ S.remainingTerms) :
    S.HasCellRank (S.cellRank γ) γ := by sorry

theorem enorm_amplitudeSum_le_tsum_termSize (hT : S.IsStable T) (h_sub : T ⊆ S.remainingTerms)
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : S.nearRepresentativesOver T c s c',
        .ofReal (S.unipotentCovolume * S.termSize c c' γ) := by sorry

end New.Filling

end SizeOfBlocks
