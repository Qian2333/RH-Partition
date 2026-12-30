import Lib.DiscreteSeries.Bruhat.FourierKernels
import New.Spanning.Frames.Correlations

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {C B I : ℝ≥0∞} {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n}

namespace Gauge

lemma mem_vecsOfSize_of_floorBasis_mulVec {x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A}
    (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
    x ∈ Γ.vecsOfSize (j + 4) := by sorry

lemma exists_blocks (Γ : Gauge F) :
    ∃ blk₁ blk₂ : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk₁ ⊕ᵥ blk₂)) := by sorry

lemma exists_isSolvedIn {ρ : Measure (𝔰.BesselIndex → A)}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∃ ρ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
      ρ = ρ₀.map (F.floorBasis b *ᵥ ·) ∧
      ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ j : ℕ,
        IsSolvedIn (inr ∘ inr ∘ inl ∘ blk) ρ₀ (Γ.ofSize j) (Γ.loss ^ (F.blockRank * (j + 1))) := by sorry

lemma volume_pow_mul_le :
    volume (Γ.ofSize j) ^ (Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
        Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)) *
      Γ.loss ^ (F.blockRank * (j + 1)) ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) := by sorry

lemma setLIntegral_map_floorBasis_le
    {ρ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A)}
    (Φ : (𝔰.BesselIndex → A) → ℝ≥0∞) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Φ v ∂ρ.map (F.floorBasis b *ᵥ ·) ≤
      ∫⁻ x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A in Γ.vecsOfSize (j + 4),
        Φ (F.floorBasis b *ᵥ x) ∂ρ := by sorry

lemma setLIntegral_orthonormalPart_le {ρ : Measure (𝔰.BesselIndex → A)}
    {φ : (F.FreeIndex → A) → ℝ≥0∞}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 4), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂ρ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 6)) * B := by sorry

lemma skewMeasure_le_of_sub_mem_ofSize {S : Set (skewAdjoint A)} (u : Aˣ)
    (h_diff : ∀ β ∈ S, ∀ β' ∈ S, u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1)) :
    skewMeasure S ≤ Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2) := by sorry

seal Finset.sum in

lemma lintegral_heisenbergElem_skewMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (u : Aˣ)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ w : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) w ∧
          u⁻¹.val • w ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) :
    ∫⁻ β : skewAdjoint A, Φ (heisenbergElem a (u.val • v, β)) ∂skewMeasure ≤
      Place.modulus u.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 2) *
        (Γ.vecsOfSize j).indicator (C * Ψ ·) (inclMatrix A Subtype.val *ᵥ v)) := by sorry

lemma lintegral_heisenbergMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞} (u : Aˣ)
    (hI : ∫⁻ x : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Ψ x ∂FloorGroups.floorVolume a.succ ≤ I)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ v : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
          u⁻¹.val • v ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (hB : F.floorModulus a u * (Γ.loss ^ (j + 2) * I) ≤ B := by
      simp [floorModulus]
      ring_nf
      gcongr <;> simp)
    (hΨ : Measurable Ψ := by fun_prop) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤ C * B := by sorry

end Gauge

noncomputable def sectionPoint (a : Fin 𝔰.ϱ) (c : A) (n : T.G) : 𝔰.BesselIndex → A :=
  c • n⁻¹.val.val *ᵥ Pi.single (eStar a) 1

noncomputable def sectionMeasure (T : 𝔰.Form A) [IsHermitianUnit T.splitGram] (a : Fin 𝔰.ϱ)
    (c : A) : Measure (𝔰.BesselIndex → A) :=
  modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) •
    (heisenbergMeasure a).map (sectionPoint (T := T) a c)

omit [IsHermitianUnit T.splitGram] in
@[fun_prop]
lemma measurable_sectionPoint (c : A) : Measurable (sectionPoint (T := T) a c) := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

lemma orbitPoint_floorWeyl_inv_mul (c : Aˣ) (n : T.G) :
    orbitPoint a.castSucc ((floorWeyl a c.val)⁻¹ * n) = sectionPoint a c.val n := by sorry

lemma PlaceData.lintegral_floorQuadricMeasure_eq {f : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : 𝔰.BesselIndex → A, f y ∂F.floorQuadricMeasure a.castSucc =
      ∫⁻ c : A, ∫⁻ y : 𝔰.BesselIndex → A, f y ∂sectionMeasure T a c := by sorry

lemma exists_sectionPoint_heisenbergElem_eq (c : A)
    (t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A) :
    ∃ μ : A, sectionPoint a c (heisenbergElem (T := T) a t) =
      c • (Pi.single (eStar a) 1 - inclMatrix A Subtype.val *ᵥ t.1 + μ • Pi.single (inl a) 1) := by sorry

section

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram]

lemma sectionPoint_apply_eq_zero_of_floorOf_lt {c : A} {n : T.G} {k : 𝔰.BesselIndex}
    (hn : n ∈ floorGroup a) (hk : floorOf k < a) : sectionPoint a c n k = 0 := by sorry

lemma Size.sectionPoint_mem_vecsOfSize {S : Size T} {c : A} {n : T.G} {z : 𝔰.BesselIndex → A}
    (hn : n ∈ floorGroup a) (hz : CongrBelow a (sectionPoint a c n) z)
    (h_size : z ∈ S.vecsOfSize j) : sectionPoint a c n ∈ S.vecsOfSize j := by sorry

open BesselIndex in

lemma weylElem_mulVec_eStar {l : ℕ} (ha : a < l) (v : 𝔰.BesselIndex → A) :
    ((weylElem l p : T.G).val.val *ᵥ v) (eStar a) = p a * v (inl a) := by sorry

open BesselIndex in

lemma orbitPoint_weylElem_mul (σ : T.G) :
    orbitPoint a.castSucc (weylElem (a + 1) p * σ) =
      star (p a).val • σ⁻¹.val.val *ᵥ Pi.single (eStar a) 1 := by sorry

lemma congrBelow_sectionPoint_orbitPoint {n ν : T.G} (hn : n ∈ floorGroup a)
    (hν : ν ∈ unipotentBelow a) :
    CongrBelow a (sectionPoint a (star (p a).val) n)
      (orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν))) := by sorry

end

open BesselIndex in

lemma CongrBelow.orthonormalPart_conjTranspose_mulVec_eq {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω' = F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω := by sorry

lemma Gauge.sectionPoint_mem_vecsOfSize_of_isNear {y n ν : T.G} (hp : Γ.IsHead (a + 1) p)
    (hy : y ∈ F.boxSet) (hn : n ∈ floorUnipotent a) (hν : ν ∈ unipotentBelow a)
    (h_near : F.IsNear (a + 1) (weylElem (a + 1) p * (n * ν) * y)) :
    sectionPoint a (star (p a).val) n ∈ Γ.vecsOfSize (20 * 𝔰.n) := by sorry

lemma Gauge.setLIntegral_sectionMeasure_le {φ : (F.FreeIndex → A) → ℝ≥0∞} (c : Aˣ)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 5), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂sectionMeasure T a c ≤
      modulus c⁻¹.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B)) := by sorry

end New.Floors
