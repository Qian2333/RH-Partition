import Lib.SiegelWeil.OneVector.SiegelClassSum
import New.Spanning.Frames.TopFloor
import New.Spanning.MainTerm.GlobalToLocal
import New.Spanning.Unfolding.ReducedGroups

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal NNReal Fintype Filter Topology Floors FloorGroups Set
  OpenAddSubgroup Finset Complex IntegralPlace CoordChange IsLargeLatticeData ComplexOrder

section

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

section Factorisation

variable (S T) in

noncomputable def adelicFrequency (b : skewAdjoint (LocProd T)) : selfAdjoint (𝔸f E) :=
  ⟨(-S.deltaE.val⁻¹ : E) * adeleOfLocal T b.1, by
    simp [selfAdjoint.mem_iff, ← adeleOfLocal_star, skewAdjoint.star_val_eq,
      ← coe_star_ringOfIntegers, S.star_deltaE]⟩

variable (S T) in

noncomputable def localFrequency (z : selfAdjoint (𝔸f E)) : skewAdjoint (LocProd T) :=
  ⟨evalPlaces T ((-S.deltaE.val : E) * z.1), by
    simp [skewAdjoint.mem_iff, star_evalPlaces, ← coe_star_ringOfIntegers, S.star_deltaE]⟩

@[fun_prop] lemma continuous_adelicFrequency : Continuous (S.adelicFrequency T) := by sorry

@[fun_prop] lemma continuous_localFrequency : Continuous (S.localFrequency T) := by sorry

lemma adelicFrequency_add (b b' : skewAdjoint (LocProd T)) :
    S.adelicFrequency T (b + b') = S.adelicFrequency T b + S.adelicFrequency T b' := by sorry

lemma localFrequency_adelicFrequency_add (b : skewAdjoint (LocProd T)) (z : selfAdjoint (𝔸f E)) :
    S.localFrequency T (S.adelicFrequency T b + z) = b + S.localFrequency T z := by sorry

lemma sub_adelicFrequency_mul_adeleOfLocal (z : selfAdjoint (𝔸f E)) (a : LocProd T) :
    (z.1 - S.adelicFrequency T (S.localFrequency T z)) * adeleOfLocal T a = 0 := by sorry

variable [P : IntegralPlace (LocProd T)]

lemma ψf_adelicFrequency_mul (hψ : P.ψ = S.charOnPlaces T) (b : skewAdjoint (LocProd T)) {y : 𝔸f E}
    (hy : star y = y) :
    (ψf E ((2⁻¹ : E) * (S.adelicFrequency T b * y)) : ℂ) = P.ψ
      (P.element * b * evalPlaces T y) := by sorry

lemma ψf_quadric_eq_mul (hψ : P.ψ = S.charOnPlaces T) {κ : Type} [Fintype κ] {β : 𝔸f E}
    (hβ : star β = β) (b : skewAdjoint (LocProd T)) {z : selfAdjoint (𝔸f E)}
    (hz : (S.localFrequency T z : LocProd T) ∈ P.integers) (y : κ → LocProd T) {w : κ → 𝔸f E}
    (hw : evalPlaces T ∘ w ∈ intVectors P.integers κ) :
    let x : κ → 𝔸f E := adeleOfLocal T ∘ y + w
    let y' : κ → LocProd T := y + evalPlaces T ∘ w
    (ψf E ((2⁻¹ : E) * ((S.adelicFrequency T b + z).val * (star x ⬝ᵥ x - β))) : ℂ) =
      ψf E ((2⁻¹ : E) * ((z : 𝔸f E) * (star w ⬝ᵥ w - (β - adeleOfLocal T (evalPlaces T β))))) *
        P.ψ (P.element * (b + S.localFrequency T z).val * (star y' ⬝ᵥ y' - evalPlaces T β)) := by sorry

lemma normDensity_indicator_eq_mul [WeilData E] (hψ : P.ψ = S.charOnPlaces T) {κ : Type} [Fintype κ]
    {Ψ : (κ → LocProd T) → ℝ≥0} (hΨ : Continuous Ψ) {β : 𝔸f E} (hβ : star β = β) :
    normDensity ((intVectors (integralOff T) κ : Set (κ → 𝔸f E)).indicator
        fun x : κ → 𝔸f E ↦ Ψ (evalPlaces T ∘ x)) β =
      (∫ z : selfAdjoint (𝔸f E) in
          {z : selfAdjoint (𝔸f E) | (S.localFrequency T z : LocProd T) ∈ P.integers},
        ∫ w : κ → 𝔸f E in (stdLattice E κ : Set (κ → 𝔸f E)),
          (ψf E ((2⁻¹ : E) *
            ((z : 𝔸f E) * (star w ⬝ᵥ w - (β - adeleOfLocal T (evalPlaces T β))))) : ℂ)) *
      ∫ b : skewAdjoint (LocProd T), ∫ y : κ → LocProd T,
        Ψ y * P.ψ (P.element * (b : LocProd T) * (star y ⬝ᵥ y - evalPlaces T β))
        ∂volume ∂P.skewMeasure := by sorry

end Factorisation

variable (S T) in

noncomputable abbrev piNAt : (LocProd T)ˣ := S.piN.map (evalPlaces T)

lemma piNAt_mul_star : S.piNAt T * star (S.piNAt T).1 = (S.N : LocProd T) := by sorry

end

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

lemma IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le
    [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) :
    ∃ D : ℝ,
      0 < D ∧
      S.scaledSiegelConst = D * Fintype.card S.Classes * S.siegelConst ∧
      Z.massRatio ≤ F.measureH F.congruenceSubgroup *
        (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) * ENNReal.ofReal D := by sorry

variable [ok : S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in

lemma siegel_constant_eq (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)] {t : E} {u : (LocProd T)ˣ} (hu : u * star u.1 = S.N)
    (hβ_pos : ∀ v : InfinitePlace E, 0 < (Φ v ((t * star t - S.N ^ 2) / S.N)).re) {C : ℂ}
    (hC : (classSum stdRatPoints S.sourceLevel 1 * √√|NumberField.discr E| *
      ∏ v : InfinitePlace E, Real.pi ^ card 𝔰.κ / (card 𝔰.κ - 1).factorial *
        (Φ v ((t * star t - S.N ^ 2) / S.N)).re ^ (card 𝔰.κ - 1) : ℝ) = C) :
    ‖C‖ₑ * (.ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k) * P.modulus u =
      .ofReal ((1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst *
        (∏ v : InfinitePlace E, (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) := by sorry

section Level

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

omit [IntegralPlace (LocProd T)] in

lemma hasCompactSupport_testFunction {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (hΨ : HasCompactSupport Ψ) (π : (LocProd T)ˣ) (τ : LocProd T) :
    HasCompactSupport ((intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
      fun y : 𝔰.κ → 𝔸f E ↦ Ψ (vectorOfLastEntry π τ (evalPlaces T ∘ y))) := by sorry

lemma IsFillingData.testFunction_mulVec (hF : S.IsFillingData T F)
    {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (hΨ : ∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
      Ψ (k.val.val *ᵥ x) = Ψ x)
    (t : E) {k : Gf E 𝔰.κ} (hk : k ∈ S.sourceLevel) (y : 𝔰.κ → 𝔸f E) :
    let f : (𝔰.κ → 𝔸f E) → ℝ≥0 := (intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
      fun x : 𝔰.κ → 𝔸f E ↦ Ψ (vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t)
        (evalPlaces T ∘ x))
    f ((k : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) *ᵥ y) = f y := by sorry

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in

lemma IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure [WeilData E]
    (hF : S.IsFillingData T F)
    {Ψ : (𝔰.κ → LocProd T) → ℝ≥0} (hΨ : Continuous Ψ) (h_supp : HasCompactSupport Ψ) {β : 𝔸f E}
    (hβ : star β = β) {δβ : skewAdjoint (LocProd T)}
    (hδβ : P.skewUnit⁻¹.1 * δβ = evalPlaces T β) :
    ‖normDensity ((intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
        fun x : 𝔰.κ → 𝔸f E ↦ Ψ (evalPlaces T ∘ x)) β‖ₑ ≤
      .ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k *
        ∫⁻ y : 𝔰.κ → LocProd T, Ψ y ∂P.normFiberMeasure 𝔰.κ δβ := by sorry

omit [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] ok in

lemma skewUnit_inv_mul_lastEntrySphereIndex_piNAt (t : E) :
    P.skewUnit⁻¹.1 * lastEntrySphereIndex (S.piNAt T) (ratToPlaces T t) =
      evalPlaces T (((t * star t - S.N ^ 2) / S.N : E) : 𝔸f E) := by sorry

lemma IsFillingData.classes_eq_and_eq_of_inv_mul_mem_congruenceSubgroup (hF : S.IsFillingData T F)
    {c₁ c₂ c₁' c₂' : S.Classes} {γ₁ γ₂ : S.G E} (h_leftClass : c₁ = c₂)
    (hγ₁ : γ₁ ∈ floorGroup 𝔰.ϱ) (hγ₂ : γ₂ ∈ floorGroup 𝔰.ϱ)
    (h_tail : S.frameProducts γ₁ 𝔰.top 𝔰.top = S.frameProducts γ₂ 𝔰.top 𝔰.top)
    (h_col : ∀ l : 𝔰.κ, γ₁.val.val (𝔰.indexX₀ l) 𝔰.z = γ₂.val.val (𝔰.indexX₀ l) 𝔰.z)
    (h_off₁ : S.IsIntegralOff T (S.translateByClassReps c₁ c₁' γ₁))
    (h_off₂ : S.IsIntegralOff T (S.translateByClassReps c₂ c₂' γ₂))
    (h_coset : (S.toPlaces T (S.translateByClassReps c₁ c₁' γ₁))⁻¹ *
      S.toPlaces T (S.translateByClassReps c₂ c₂' γ₂) ∈ F.congruenceSubgroup) :
    c₁' = c₂' ∧ γ₁ = γ₂ := by sorry

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in

lemma IsFillingData.exists_step_sum_fiberPairing (hF : S.IsFillingData T F)
    (Z : F.IntermediateGroup) {J : Type} [Fintype J] (R : Matrix J J ℂ) (ω : J → ℕ → (LocProd T)ˣ) :
    ∃ Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0,
      HasCompactSupport Ψ ∧
      (∀ᶠ v : 𝔰.BesselIndex → LocProd T in 𝓝 0, ∀ x : 𝔰.BesselIndex → LocProd T, Ψ (x + v) = Ψ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
        Ψ (k.val.val *ᵥ x) = Ψ x) ∧
      ∀ e ∈ lastVectorQuadric (S.latticeMiddle (LocProd T)),
        Ψ e = ENNReal.ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re := by sorry

lemma IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq [WeilData E]
    (hF : S.IsFillingData T F) {side : FullOrCut} {Z : F.IntermediateGroup}
    {ι J : Type} [Fintype ι] [Fintype J] {c c' : S.Classes} {γ : S.G E} (hγ : γ ∈ floorGroup 𝔰.ϱ)
    {n : ι → S.latticeStabilizer} (h_inj : (fun i : ι ↦ S.reduction (n i)).Injective)
    (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val) {a : J → ℕ → Eˣ} {ρ : J → ℝ} {w : ℝ}
    (h_weight : ∀ p : J,
      ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ))
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
    let R : Matrix J J ℂ := .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ))
    F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets *
        ∑ i : ι, ENNReal.ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side c (S.reduction (n i)) c'
          (weylElem 𝔰.ϱ (a p) * γ)‖ ^ 2) ≤
      ENNReal.ofReal (F.headSumNormSq Z R (fun p : J ↦ Units.map (ratToPlaces T) ∘ a p)
        (S.toPlaces T (S.translateByClassReps c c' γ))⁻¹).re := by sorry

lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing [WeilData E]
    (hF : S.IsFillingData T F) {side : FullOrCut}
    {Z : F.IntermediateGroup} {ι J : Type} [Fintype ι] [Fintype J] {c c' : ι → S.Classes}
    {γ : ι → S.G E} {n : ι → S.latticeStabilizer}
    (h_inj : (fun i : ι ↦ (c' i, S.reduction (n i), γ i)).Injective)
    (h_leftClass : ∀ i k : ι, c i = c k)
    (hγ : ∀ i : ι, γ i ∈ floorGroup 𝔰.ϱ)
    (h_tail : ∀ i k : ι, S.frameProducts (γ i) 𝔰.top 𝔰.top = S.frameProducts (γ k) 𝔰.top 𝔰.top)
    (h_col : ∀ (i k : ι) (l : 𝔰.κ),
      (γ i).val.val (𝔰.indexX₀ l) 𝔰.z = (γ k).val.val (𝔰.indexX₀ l) 𝔰.z)
    (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i)))
    {e : 𝔰.BesselIndex → LocProd T}
    (he : ∀ i : ι, orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps (c i) (c' i) (γ i)))⁻¹ =
      e)
    {a : J → ℕ → Eˣ} {R : Matrix J J ℂ} (R_psd : R.PosSemidef) {ρ : J → ℝ} {w : ℝ}
    (hR : ∀ i : ι, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
    (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
    let ω (p : J) : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ a p
    F.measureH F.congruenceSubgroup * (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) *
        ∑ i : ι, .ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
          (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2) ≤
      .ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re := by sorry

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]
  [IntegralPlace (LocProd T)] in

lemma orbitPoint_toPlaces_translateByClassReps {c c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ floorGroup 𝔰.ϱ) {t : E} (h_tail : S.frameProducts γ 𝔰.top 𝔰.top = t) :
    orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps c c' γ))⁻¹ =
      evalPlaces T ∘ vectorOfLastEntry S.piN (algebraMap E (𝔸f E) t)
        (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun l : 𝔰.κ ↦ γ.val.val (𝔰.indexX₀ l) 𝔰.z) := by sorry

end Level

variable [WeilData E]

theorem IsFillingData.siegel_sum_le_lintegral_sphere (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (Ψ_supp : HasCompactSupport Ψ)
    (Ψ_unif : ∀ᶠ v : 𝔰.BesselIndex → LocProd T in 𝓝 0,
      ∀ x : 𝔰.BesselIndex → LocProd T, Ψ (x + v) = Ψ x)
    (Ψ_inv : ∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
      Ψ (k.val.val *ᵥ x) = Ψ x)
    {s : Finset (S.Classes × (𝔰.κ → E))} {t : E}
    (ht : ∀ v : InfinitePlace E, S.N ^ 2 < ‖Φ v t‖ ^ 2)
    (h_norm : ∀ z ∈ s, S.N * star z.2 ⬝ᵥ z.2 = t * star t - S.N ^ 2)
    (h_int : ∀ z ∈ s, ∀ i : 𝔰.κ,
      (z.1.out⁻¹.1.1 *ᵥ algebraMap E (𝔸f E) ∘ z.2) i ∈ integralOff T) :
    (∑ z ∈ s, Ψ (evalPlaces T ∘
        vectorOfLastEntry S.piN t (z.1.out⁻¹.1.1 *ᵥ algebraMap E (𝔸f E) ∘ z.2)) : ℝ≥0∞) ≤
      .ofReal ((1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst *
          (∏ v : InfinitePlace E, (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) *
        ((P.modulus (S.piNAt T))⁻¹ *
          ∫⁻ y : 𝔰.κ → LocProd T, Ψ (vectorOfLastEntry (S.piNAt T) (ratToPlaces T t) y)
          ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex (S.piNAt T) (ratToPlaces T t))) := by sorry

omit [WeilData E] [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in

lemma x₀Part_mem_integralOff (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    [_P : IntegralPlace (LocProd T)] {c c' : S.Classes} {γ : S.G E} (hγ : γ ∈ floorGroup 𝔰.ϱ)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ)) (i : 𝔰.κ) :
    (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun l : 𝔰.κ ↦ γ.val.val (𝔰.indexX₀ l) 𝔰.z) i ∈
      integralOff T := by sorry

theorem IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {side : FullOrCut} {Z : F.IntermediateGroup}
    {j J : Type} [Fintype j] [Fintype J] {c c' : j → S.Classes} {γ : j → S.G E}
    {n : j → S.latticeStabilizer} {t : Eˣ}
    (h_inj : (fun i : j ↦ (c i, c' i, S.reduction (n i), γ i)).Injective)
    (hγ : ∀ i : j, γ i ∈ floorGroup 𝔰.ϱ) (h_tail : ∀ i : j, S.frameProducts (γ i) 𝔰.top 𝔰.top = t)
    (ht : ∀ v : InfinitePlace E, S.N ^ 2 < ‖Φ v (t : E)‖ ^ 2)
    (hn : ∀ i : j, S.toPlaces T (n i) ∈ Z.val)
    (h_off : ∀ i : j, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i))) (i₀ : j)
    {a : J → ℕ → Eˣ} (h_last : ∀ p : J, a p 𝔰.ϱ = t)
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T)
    {R : Matrix J J ℂ} {ρ : J → ℝ} {r : ℝ}
    (hR : ∀ i : j, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
    (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal =
      r * √((∏ v : InfinitePlace E, (‖Φ v (t : E)‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1))) :
    ∑ i : j, r ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
        (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * (∑ p : J, ∑ q : J, R p q *
        (F.lastEntryDensity (S.piNAt T) Z (Units.map (ratToPlaces T) ∘ a p)
          (Units.map (ratToPlaces T) ∘ a q) / Z.massRatio.toReal)).re := by sorry

end New.Filling
