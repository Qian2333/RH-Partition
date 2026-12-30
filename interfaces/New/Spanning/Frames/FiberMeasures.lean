import New.Spanning.Frames.StandardLevel

noncomputable section
namespace New.Floors
open Matrix MeasureTheory Measure ENNReal NNReal Sum Fintype FloorGroups Place SemilocalField
  Function Filter Topology

section Place
variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [Fintype κ] {𝔰 : Shape} {π : Aˣ} {t : A}

lemma Place.IsDisintegration.continuous_integral {μ : Measure (ι → A)} {J : Matrix ι ι A}
    {l : skewAdjoint A → Measure (ι → A)} (h : P.IsDisintegration μ J l) {f : (ι → A) → ℂ}
    (hf : Continuous f) (h_supp : HasCompactSupport f) :
    Continuous fun b : skewAdjoint A ↦ ∫ x : ι → A, f x ∂l b := by sorry

variable (κ) in

def Place.normFiberMeasure [DecidableEq κ] : skewAdjoint A → Measure (κ → A) :=
  Classical.epsilon fun l : skewAdjoint A → Measure (κ → A) ↦
    P.IsDisintegration volume (1 : Matrix κ κ A) l

def lastEntrySphereIndex (π : Aˣ) (t : A) : skewAdjoint A :=
  P.skewUnitMul (↑(π * star π)⁻¹ * t * star t - π * star (π : A)) <| by
    simp [mul_comm, mul_left_comm, mul_assoc]

@[fun_prop] lemma continuous_lastEntrySphereIndex :
    Continuous (lastEntrySphereIndex π : A → skewAdjoint A) := by sorry

lemma measurePreserving_append_last {Z : Type} [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ]
    (u : Aˣ) :
    MeasurePreserving
      (fun ((t, (s, w), z) : A × (A × (κ → A)) × Z) ↦ ((s, w ⊕ᵥ fun _ : Unit ↦ u * t), z))
      ((P.modulus u • volume).prod (volume.prod ζ)) (volume.prod ζ) := by sorry

def lastVectorQuadric (T : 𝔰.Form A) : Set (𝔰.BesselIndex → A) :=
  {e | (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
    star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z}

lemma isClosedEmbedding_vectorOfLastEntry :
    IsClosedEmbedding (vectorOfLastEntry π t : (𝔰.κ → A) → 𝔰.BesselIndex → A) := by sorry

end Place

section TailBasis
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {π : Aˣ} {t : A}

variable (𝔰 π) in

def middleBasisMatrix : Matrix 𝔰.MiddleIndex (𝔰.κ ⊕ Unit) A :=
  (middleInclusionMatrix 𝔰 π).fromCols (fromRows 0 (scalar Unit (↑π⁻¹ : A)))

lemma gram_middleBasisMatrix {N : A} (hN : π * star (π : A) = N) :
    (middleBasisMatrix 𝔰 π)ᴴ * latticeMiddleGram 𝔰 N * middleBasisMatrix 𝔰 π = fromBlocks 1 0 0
      (-1) := by sorry

lemma vectorOfLastEntry_eq_mulVec (x : 𝔰.κ → A) :
    vectorOfLastEntry π t x =
      inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ middleBasisMatrix 𝔰 π *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ (-(star π)⁻¹ : Aˣ) * t) := by sorry

end TailBasis

variable {A ι κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {𝔰 : Shape} {π : Aˣ} {N : A} {m : ℕ}

lemma IntegralPlace.isDisintegration_normFiberMeasure (h_rank : 2 ≤ card κ) :
    P.IsDisintegration volume (1 : Matrix κ κ A) (P.normFiberMeasure κ) := by sorry

lemma IntegralPlace.normFiberMeasure_eq_map (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (P.quadricMeasure 1 b).map (B *ᵥ ·) := by sorry

lemma IntegralPlace.normFiberMeasure_eq_map_flatChart (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (volume.prod P.skewMeasure).map
      fun p : (A × (Fin (card κ - 2) → A)) × skewAdjoint A ↦ B *ᵥ flatChart 1 b p := by sorry

lemma IntegralPlace.ae_normFiberMeasure_dotProduct_eq (h_rank : 2 ≤ card κ) (b : skewAdjoint A) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ b, star x ⬝ᵥ x = (↑P.skewUnit⁻¹ : A) * b := by sorry

lemma IntegralPlace.ae_vectorOfLastEntry_mem_lastVectorQuadric (hN : π * star (π : A) = N)
    (h_rank : 2 ≤ card 𝔰.κ) (t : A) :
    ∀ᵐ x : 𝔰.κ → A ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t),
      vectorOfLastEntry π t x ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N) := by sorry

lemma HyperbolicBasis.measurePreserving_inclMatrix_flatChart {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] (F : HyperbolicBasis ι T m) {S : Matrix κ κ A}
    {E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ κ) A} (hE : Eᴴ * T * E = planeSumGram S)
    (h_card : card 𝔰.MiddleIndex = card (Fin 2 ⊕ κ)) (hS : Sᴴ = S) (hS_sq : S * S = 1)
    (b : skewAdjoint A) :
    MeasurePreserving
      (fun p : (A × (κ → A)) × skewAdjoint A ↦ inclMatrix A (inr ∘ inl) *ᵥ E *ᵥ flatChart S b p)
      (volume.prod P.skewMeasure) (F.floorQuadricMeasure 𝔰.top b) := by sorry

lemma flatChart_comp_sumAssoc (hN : π * star (π : A) = N) {b : skewAdjoint A}
    (hb : (b : A) = P.skewUnit * -N) (t s : A) (w : κ → A) (a : skewAdjoint A) :
    flatChart (fromBlocks 1 0 0 (-1)) b ((s, w ⊕ᵥ fun _ : Unit ↦ (-(star π)⁻¹ : Aˣ) * t), a) ∘
        Equiv.sumAssoc (Fin 2) κ Unit =
      flatChart 1 (lastEntrySphereIndex π t) ((s, w), a) ⊕ᵥ fun _ : Unit ↦
        (-(star π)⁻¹ : Aˣ) * t := by sorry

lemma HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    (F : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m)
    (hN : π * star (π : A) = N) (h_rank : 2 ≤ card 𝔰.κ)
    {B : Matrix 𝔰.κ (Fin 2 ⊕ Fin (card 𝔰.κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    MeasurePreserving
      (fun p : A × (A × (Fin (card 𝔰.κ - 2) → A)) × skewAdjoint A ↦
        vectorOfLastEntry π p.1 (B *ᵥ flatChart 1 (lastEntrySphereIndex π p.1) p.2))
      (((P.modulus π)⁻¹ • volume).prod (volume.prod P.skewMeasure))
        (F.floorQuadricMeasure 𝔰.top) := by sorry

theorem HyperbolicBasis.integral_floorQuadricMeasure_top
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    (F : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m) (hN : π * star (π : A) = N)
    (h_rank : 2 ≤ card 𝔰.κ) {f : (𝔰.BesselIndex → A) → ℂ} (hf : Continuous f)
    (h_supp : HasCompactSupport f) :
    Integrable (fun t : A ↦ (P.modulus π)⁻¹.toReal *
        ∫ x : 𝔰.κ → A, f (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t)) ∧
      ∫ t : A, (P.modulus π)⁻¹.toReal *
          ∫ x : 𝔰.κ → A, f (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
            (lastEntrySphereIndex π t) =
        ∫ e : 𝔰.BesselIndex → A, f e ∂F.floorQuadricMeasure 𝔰.top := by sorry

end New.Floors

end
