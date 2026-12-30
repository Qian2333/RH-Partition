import New.Spanning.Frames.QuadricVolumes

namespace New.Floors.Gauge

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

lemma floorMassLe_of_chart {f : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hf_inv : (partialUnitriangularGroup (b + 1)).FixesLeft f)
    (h_chart : ∀ g ∈ F.boxSet, ∃ Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞,
      ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure b ≤ C ∧
      Measurable Ψ ∧
      ∀ σ ∈ floorGroup b, f (σ * g) ≤ Ψ (orbitPoint b σ))
    (hf : Measurable f := by fun_prop) :
    F.FloorMassLe b C f := by sorry

lemma floorMassLe_one_of_le (b : Fin 𝔰.n) {M : ℝ≥0∞}
    (h_mass : ∀ β : skewAdjoint A,
      quadricMeasure (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) β (Γ.vecsOfSize 11) ≤ M) :
    F.FloorMassLe b M 1 := by sorry

lemma floorMassLe_one (b : Fin 𝔰.n) :
    F.FloorMassLe b
      (Γ.loss ^ (99 * 𝔰.n * (7 + 6)) * volume (Γ.ofSize 11) ^ Fintype.card F.FreeIndex) 1 := by sorry

lemma fourierSqNormLe_floorQuadricMeasure (ξ : Aˣ) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    FourierSqNormLe T.splitGram ξ ρ (F.floorQuadricMeasure b) (Γ.vecsOfSize i) (Γ.vecsOfSize j)
      (Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 6)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex) := by sorry

lemma correlation_support (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b := by simp) :
    ∀ᵐ σ : T.G ∂F.floorMeasure b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) ≠ 0 →
      (t : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ orbitPoint b σ ∈ Γ.vecsOfSize (j + 6) := by sorry

lemma correlation_plancherel (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b) (ξ : Aˣ)
    (v₀ : 𝔰.BesselIndex → A) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize i,
        ‖∫ σ : T.G, ψ (ξ * star (v + v₀) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint b σ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b‖ₑ ^ 2 ∂ρ ≤
      Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 12)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b := by sorry

lemma partialCorrelation_heisenbergElem_eq_integral {ξ : A} {ε : ℕ}
    (hk : F.IsPairingKernel (a + 1) k d)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-ξ * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

lemma simpleRootSum_weylRatio_conj {q : ℕ → Aˣ} {s : T.G} (hs : s ∈ floorUnipotent a)
    (hj : j ≤ a + 1) :
    simpleRootSum (weylRatio j p q * s * (weylRatio j p q)⁻¹) =
      (if a < j then (p a / q a).val else 1) * simpleRootSum s := by sorry

lemma partialCorrelation_weylRatio_heisenbergElem {q : ℕ → Aˣ} {ε : ℕ} (hε : ε ≤ 1) (hj : j ≤ a + 1)
    (hk : F.IsPairingKernel (a + 1) k (weylRatio j p q))
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-(F.levelUnit⁻¹.val * ((if a < j then (p a / q a).val else 1) - ε)) *
            star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by sorry

lemma parseval_heisenbergMeasure_le {S : Set T.G} {i : ℕ} {Φ : T.G → ℝ≥0∞} (ξ u : Aˣ) (ε : ℕ)
    (C : ℝ≥0∞) (hk : F.IsPairingKernel (a + 1) k d) (x y : T.G)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (hΦ : ∀ n ∈ floorUnipotent a, Φ n ≠ 0 →
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (a + 1) k (n ^ ε * x) (n * y)‖ₑ ^ 2)
    (h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
      ∃ q ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize i (t * q * x).val.val ∧
      ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        u⁻¹.val • v ∈ Γ.vecsOfSize j) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤
      C * ((P.kernelBound / P.modulus (ξ * u)) ^ Fintype.card F.FreeIndex * F.floorModulus a u *
        Γ.loss ^ (100 * 𝔰.n * (i + j + 31)) *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (a + 1)) := by sorry

end New.Floors.Gauge
