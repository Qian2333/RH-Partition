import New.Congruences.FirstOrder.FittingBlock

section RibetFirstOrder

namespace New.Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice

open Finsupp (linearCombination)

open MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section SetUp

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

noncomputable def polyAction (J : Type) {n : Type} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n O) :
    (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix n n (MvPolynomial J O) :=
  lift (MvPolynomial J O) (Matrix n n (MvPolynomial J O)) G
    ((Algebra.ofId O (MvPolynomial J O)).mapMatrix.toMonoidHom.comp ρ)

lemma polyAction_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (c : MvPolynomial J O) :
    polyAction J ρ (MonoidAlgebra.single g c) =
      c • (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by sorry

lemma polyAction_aeval {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (P : O[X]) :
    polyAction J ρ (aeval (MonoidAlgebra.single g (1 : MvPolynomial J O)) P) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (ρ g) P) := by sorry

noncomputable def polyChar (J : Type) (ξ : G →* O) :
    (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O :=
  lift (MvPolynomial J O) (MvPolynomial J O) G
    ((Algebra.ofId O (MvPolynomial J O)).toMonoidHom.comp ξ)

lemma polyChar_single (ξ : G →* O) (g : G) (c : MvPolynomial J O) :
    polyChar J ξ (MonoidAlgebra.single g c) = c * .C (ξ g) := by sorry

noncomputable def coordRows (J ι : Type) : (ι → O) →ₗ[O] ι → (MvPolynomial J O)[G] :=
  (LinearMap.toSpanSingleton O (MvPolynomial J O)[G]
    (MonoidAlgebra.of (MvPolynomial J O) G 1)).compLeft ι

noncomputable def polyActionAtZero (J : Type) {n : Type} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n O) :
    (MvPolynomial J O)[G] →ₐ[O] Matrix n n O :=
  (MvPolynomial.aeval (0 : J → O)).mapMatrix.comp ((polyAction J ρ).restrictScalars O)

lemma coordRows_apply {ι : Type} (m : ι → O) (i : ι) :
    coordRows J ι m i = m i • (1 : (MvPolynomial J O)[G]) := by sorry

lemma polyChar_coordRows {ι : Type} (ξ : G →* O) (m : ι → O) (j : ι) :
    polyChar J ξ (coordRows J ι m j) = MvPolynomial.C (m j) := by sorry

lemma polyActionAtZero_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (g : G) :
    polyActionAtZero J ρ (MonoidAlgebra.single g 1) = ρ g := by sorry

lemma polyActionAtZero_X_smul {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (j : J) (c : (MvPolynomial J O)[G]) :
    polyActionAtZero J ρ ((MvPolynomial.X j : MvPolynomial J O) • c) = 0 := by sorry

lemma polyActionAtZero_coordRows {n ι : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (m : ι → O) (j : ι) :
    polyActionAtZero J ρ (coordRows J ι m j) = m j • 1 := by sorry

noncomputable def rowValue (J : Type) {ι : Type} [Fintype ι] (gen : ι → G) :
    (ι → (MvPolynomial J O)[G]) →ₗ[(MvPolynomial J O)[G]] (MvPolynomial J O)[G] :=
  Fintype.linearCombination (MvPolynomial J O)[G] (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)

lemma rowValue_apply {ι : Type} [Fintype ι] (gen : ι → G) (r : ι → (MvPolynomial J O)[G]) :
    rowValue J gen r = ∑ i : ι, r i * (MonoidAlgebra.single (gen i) 1 - 1) := by sorry

noncomputable def evalRowAtChar (J : Type) (ξ : G →* O) (W' ι' : Type) :
    (W' ⊕ ι' → (MvPolynomial J O)[G]) →ₗ[MvPolynomial J O] ι' → MvPolynomial J O :=
  LinearMap.funLeft (MvPolynomial J O) (MvPolynomial J O) inr ∘ₗ
    (polyChar J ξ).toLinearMap.compLeft (W' ⊕ ι')

lemma evalRowAtChar_apply (ξ : G →* O) {W' ι' : Type} (w : W' ⊕ ι' → (MvPolynomial J O)[G])
    (i : ι') :
    evalRowAtChar J ξ W' ι' w i = polyChar J ξ (w (inr i)) := by sorry

noncomputable def traceLeftIdeal : Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  span (MvPolynomial J O)[G] {r : (MvPolynomial J O)[G] | ∀ g : G,
    (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      (polyAction J (u x) r * polyAction J (u x) (MonoidAlgebra.single g 1)).trace) ∈ 𝒥}

lemma mem_traceLeftIdeal_of_forall {r : (MvPolynomial J O)[G]}
    (h_trace : ∀ g : G, (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      (polyAction J (u x) r * polyAction J (u x) (MonoidAlgebra.single g 1)).trace) ∈ 𝒥) :
    r ∈ traceLeftIdeal u 𝒥 := by sorry

noncomputable abbrev augmentationIdeal (J : Type) :
    Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  RingHom.ker (polyChar J (1 : G →* O))

noncomputable def tieIdeal (p : O) (τ φ : J × Bool → G) (ε : J → O[X])
    (ρ₀ : (MvPolynomial J O)[G]) : Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  (⨅ x : Y, RingHom.ker (polyAction J (u x))) ⊔
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] (p • 1)) ⊔
    span (MvPolynomial J O)[G] (Set.range fun k : J × Bool ↦
      MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
        (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
          (MonoidAlgebra.single (φ k) 1 - 1))) ⊔
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] ρ₀)

lemma ker_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} :
    (⨅ x : Y, RingHom.ker (polyAction J (u x))) ≤ tieIdeal u p τ φ ε ρ₀ := by sorry

lemma map_augmentationIdeal_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}
    {ρ₀ : (MvPolynomial J O)[G]} :
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] (p • 1)) ≤
      tieIdeal u p τ φ ε ρ₀ := by sorry

lemma tie_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    (k : J × Bool) :
    MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
      (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) ∈ tieIdeal u p τ φ ε ρ₀ := by sorry

lemma mul_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    {r : (MvPolynomial J O)[G]} (hr : r ∈ augmentationIdeal (O := O) (G := G) J) :
    r * ρ₀ ∈ tieIdeal u p τ φ ε ρ₀ := by sorry

noncomputable def tiedRows {ι : Type} [Fintype ι] (gen : ι → G) (p : O) (τ φ : J × Bool → G)
    (ε : J → O[X]) (ρ₀ : (MvPolynomial J O)[G]) :
    Submodule (MvPolynomial J O)[G] (ι → (MvPolynomial J O)[G]) :=
  comap (rowValue J gen) (tieIdeal u p τ φ ε ρ₀)

lemma mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {p : O} {τ φ : J × Bool → G}
    {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]} :
    r ∈ tiedRows u gen p τ φ ε ρ₀ ↔ rowValue J gen r ∈ tieIdeal u p τ φ ε ρ₀ := by sorry

noncomputable def normaliserRow {ι : Type} (z : G → ι → O) (γ a : G) (c₁ : O) :
    ι → (MvPolynomial J O)[G] :=
  c₁ • coordRows J ι (z γ) +
    (1 - c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1)) • coordRows J ι (z a)

noncomputable def tiedNormaliser (J : Type) (γ a : G) (c₁ : O) : (MvPolynomial J O)[G] :=
  c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1) +
    (1 - c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1)) *
      (MonoidAlgebra.single a (1 : MvPolynomial J O) - 1)

lemma C_algebraMap_trace (A : Matrix σ σ O) :
    MvPolynomial.C (algebraMap O L A.trace) = algebraMap (MvPolynomial J O) (MvPolynomial J L)
      ((Algebra.ofId O (MvPolynomial J O)).mapMatrix A).trace := by sorry

abbrev ribetGenerators {W' : Type} (δ : W' → G) (s₀ s : Finset G) : W' ⊕ s₀ ⊕ s → G :=
  δ ⊕ᵥ ((↑) ⊕ᵥ (↑))

abbrev AreCoordinates {ι : Type} [Fintype ι] (gen : ι → G) (z : G → ι → O) : Prop :=
  ∀ g : G, Fintype.linearCombination O (fun (i : ι) (x : Y) ↦ u x (gen i) - 1) (z g) =
    fun x : Y ↦ u x g - 1

end SetUp

section TiedRows

variable {O Y G J σ : Type} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G]
  (u : Y → G →* Matrix σ σ O)

variable {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} {p : O} {τ φ : J × Bool → G}
  {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

lemma polyAction_rowValue_coordRows (x : Y) (m : ι → O) :
    polyAction J (u x) (rowValue J gen (coordRows J ι m)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix
        (Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1) m x) := by sorry

lemma polyAction_rowValue_coordRows_of_areCoordinates (hz : AreCoordinates u gen z) (x : Y)
    (g : G) :
    polyAction J (u x) (rowValue J gen (coordRows J ι (z g))) =
      polyAction J (u x) (MonoidAlgebra.single g 1) - 1 := by sorry

lemma rowValue_mem_augmentationIdeal (w : ι → (MvPolynomial J O)[G]) :
    rowValue J gen w ∈ augmentationIdeal (O := O) (G := G) J := by sorry

lemma mem_tiedRows_of_forall_eq_zero {r : ι → (MvPolynomial J O)[G]}
    (h_zero : ∀ x : Y, polyAction J (u x) (rowValue J gen r) = 0) :
    r ∈ tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma coordRows_cocycle_mem_tiedRows (hz : AreCoordinates u gen z) (g h : G) :
    coordRows J ι (z (g * h) - z g) -
      MonoidAlgebra.single g (1 : MvPolynomial J O) • coordRows J ι (z h) ∈
      tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma coordRows_gen_sub_single_mem_tiedRows [DecidableEq ι] (hz : AreCoordinates u gen z) (i : ι) :
    coordRows J ι (z (gen i)) - Pi.single i 1 ∈ tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma coordRows_linearCombination_mem_tiedRows (hz : AreCoordinates u gen z) (θ : G →₀ O)
    (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
    coordRows J ι (linearCombination O z θ) ∈ tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma smul_mem_tiedRows (w : ι → (MvPolynomial J O)[G]) : p • w ∈ tiedRows u gen p τ φ ε ρ₀ := by sorry

end TiedRows

section TiedRelations

variable {O L Y G J σ : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

lemma coordRows_tau_sub_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (i : J × Bool) :
    coordRows J ι (z (τ i)) - (MvPolynomial.X i.1 : MvPolynomial J O) •
      aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1) • coordRows J ι (z (φ i)) ∈
        tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma polyAction_rowValue_normaliserRow {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (x : Y) :
    polyAction J (u x) (rowValue J gen (normaliserRow z γ a c₁)) =
      polyAction J (u x) (tiedNormaliser J γ a c₁) := by sorry

lemma sub_one_smul_normaliserRow_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (g : G) :
    (MonoidAlgebra.single g (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁ ∈
      tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁) := by sorry

lemma single_mem_tiedRows {W' κ' : Type} [Fintype W'] [DecidableEq W'] [Fintype κ'] [DecidableEq κ']
    {gen : W' ⊕ κ' → G} {δ : W' → G} (h_gen : ∀ w : W', gen (inl w) = δ w)
    {o : W' → O[X]} (hδ_poly : ∀ (w : W') (x : Y), aeval (u x (δ w)) (o w * (X - 1)) = 0) (w : W') :
    Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w)) ∈
      tiedRows u gen p τ φ ε ρ₀ := by sorry

lemma smul_one_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    p • (1 : (MvPolynomial J O)[G]) ∈ traceLeftIdeal u 𝒥 := by sorry

lemma tie_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    (k : J × Bool) :
    MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
      (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) ∈ traceLeftIdeal u 𝒥 := by sorry

lemma tieIdeal_le (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    tieIdeal u p τ φ ε ρ₀ ≤ traceLeftIdeal u 𝒥 ⊔
      (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] ρ₀) := by sorry

end TiedRelations

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

lemma exists_mem_tiedRows_polyActionAtZero_eq {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] (ρ : G →* Matrix r r O) {γ : G} {y : O} (hργ : ρ γ = y • 1) {c₁ : O}
    (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) :
    ∃ t ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁), ∀ j : ι,
      polyActionAtZero J ρ (t j) = polyActionAtZero J ρ (coordRows J ι (z γ) j) := by sorry

lemma coboundary_eq_zero_of_apply_eq_zero {n B : Type} [Fintype n] [DecidableEq n]
    [AddCommGroup B] [Module O B] (ρ : G →* Matrix n n O) {γ : G} {y : O} (hργ : ρ γ = y • 1)
    (hy : IsUnit (y - 1)) {m : n → B} (hγ : ρ γ • m - m = 0) (g : G) :
    ρ g • m - m = 0 := by sorry

lemma exists_tiedRows_addVal_det_le [DVR O] [Fintype J] {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤)
    {γ : G} {y : O}
    (hργ : ρ γ = y • 1) {c₁ : O} (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀) :
    ∃ B₀ : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map (polyActionAtZero J ρ))).det ≤ b₀ := by sorry

lemma isCharacterCocycle_of_tiedRows [DVR O] {ξ : G →* O}
    [Fintype W] {δ : W → G} {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} (hξγ : ξ γ = 1) (c₁ : O) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O)
    {K : Submodule (MvPolynomial J O) (r' → MvPolynomial J O)}
    (hK : ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
      (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J ξ W ι') ≤ K) :
    ∀ c ∈ formsMod ((A ∘ₗ evalRowAtChar J ξ W ι').restrictScalars O ∘ₗ coordRows J (W ⊕ ι')) z K p,
      IsCharacterCocycle u ξ δ γ a c := by sorry

lemma mem_map_tiedRows_iff {W' ι' : Type} [Fintype W'] [Fintype ι'] {δ : W' → G} {gen' : ι' → G}
    {ρ₀ : (MvPolynomial J O)[G]} (ξ : G →* O) (b : ι' → MvPolynomial J O) :
    b ∈ ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε ρ₀).restrictScalars (MvPolynomial J O)).map
        (evalRowAtChar J ξ W' ι') ↔
      rowValue J (δ ⊕ᵥ gen') (Sum.elim 0 fun i : ι' ↦ MonoidAlgebra.single 1 (b i)) ∈
        tieIdeal u p τ φ ε ρ₀ ⊔
          (Submodule.pi Set.univ fun _ : W' ⊕ ι' ↦ RingHom.ker (polyChar J ξ)).map
            (rowValue J (δ ⊕ᵥ gen')) ⊔
          (Submodule.pi (Set.range inr) fun _ : W' ⊕ ι' ↦ ⊥).map (rowValue J (δ ⊕ᵥ gen')) := by sorry

lemma tie_mem_map_tiedRows {t : ℕ} {ξ : Fin t → G →* O} [Fintype W] {δ : W → G}
    {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} {c₁ : O} (e : Fin t) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O) (k : J × Bool)
    (hε : p ∣ (ε k.1).eval (ξ e (φ k)) - 1) :
    A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (τ k)) (inr l))) -
        (MvPolynomial.X k.1 : MvPolynomial J O) •
          A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (φ k)) (inr l))) ∈
      ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
        (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J (ξ e) W ι') := by sorry

lemma exists_mem_fittingIdeal_character [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0) {C : O} (ty : J →o Fin t)
    {b : Fin t → ℕ∞} (e : Fin t) (hε : ∀ k : J × Bool, p ∣ (ε k.1).eval (ξ e (φ k)) - 1)
    (h_cost : ∀ Z : Submodule O (G → Unit → QuotSpan p),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) :
    ∃ Γ : MvPolynomial J O,
      addVal O (constantCoeff Γ) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C ∧
      Γ * ∏ j : J with ty j = e, MvPolynomial.X j ∈ fittingIdeal
        (((tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
          (MvPolynomial J O)).map
          (vecMulLinear
            (fromRows (-of fun (i : s₀) (j : s) ↦ polyChar J (ξ e) (ν i (inr (inr j))))
              (1 : Matrix s s (MvPolynomial J O))) ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)) ⊔
        (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} • ⊤) := by sorry

lemma det_map_polyChar_tame_rows {κ : Type} [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {ξ : G →* O} {δ : W → G} (hξδ : ∀ w : W, ξ (δ w) = 1) (o : W → O[X])
    (L : κ → W ⊕ κ → (MvPolynomial J O)[G]) :
    ((of (Sum.elim (fun w : W ↦
        Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) L)).map
          (polyChar J ξ)).det =
      .C (∏ w : W, (o w).eval 1) *
        ((of fun k k' : κ ↦ L k (inr k')).map (polyChar J ξ)).det := by sorry

structure CharacterRows [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    (ξ : Fin t → G →* O) [Fintype W] [DecidableEq W] (δ : W → G) (o : W → O[X])
    (s₀ s : Finset G) (γ a : G) (c₁ C p : O) (τ φ : J × Bool → G) (ε : J → O[X]) (ty : J →o Fin t)
    (b : Fin t → ℕ∞) where

  count : Fin t → ℕ

  coeff : ∀ e : Fin t, Fin (count e) → MvPolynomial J O

  charMatrix : ∀ e : Fin t, Fin (count e) → Matrix s s (MvPolynomial J O)

  tiedMatrix : (∀ e : Fin t, Fin (count e)) → Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) (MvPolynomial J O)[G]

  multiplier : Fin t → MvPolynomial J O

  detSum : Fin t → MvPolynomial J O

  correction : Fin t → MvPolynomial J O

  tied : ∀ (i : ∀ e : Fin t, Fin (count e)) (j : W ⊕ s₀ ⊕ s),
    tiedMatrix i j ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)

  det_map : ∀ (i : ∀ e : Fin t, Fin (count e)) (e : Fin t),
    ((tiedMatrix i).map (polyChar J (ξ e))).det =
    .C ((∏ v : W, (o v).eval 1) * C ^ #s) * (charMatrix e (i e)).det

  sum_det : ∀ e : Fin t, ∑ i : Fin (count e), coeff e i * (charMatrix e i).det = detSum e

  addVal_constantCoeff_le : ∀ e : Fin t,
    addVal O (constantCoeff (multiplier e)) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C

  correction_mem_colon : ∀ e : Fin t,
    correction e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j}

  add_eq_mul_prod : ∀ e : Fin t, detSum e + correction e = multiplier e * ∏ j : J with ty j = e,
    MvPolynomial.X j

lemma exists_unit_rows_mem_tiedRows [DVR O] [DecidableEq G] {t : ℕ} {ξ : Fin t → G →* O}
    [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G} {z : G → W ⊕ s₀ ⊕ s → O}
    (hz : AreCoordinates u (ribetGenerators δ s₀ s) z) {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1)
    (c₁ : O) (hp : p ≠ 0)
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    ∃ ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G],
      (∀ i : s₀, ν i ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      ∀ (e : Fin t) (i j : s₀), polyChar J (ξ e) (ν i (inr (inl j))) = if j = i then 1 else 0 := by sorry

lemma exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar {S₀ S' : Type} [Fintype S₀]
    [DecidableEq S₀] [Fintype S'] [DecidableEq S'] (χ : G →* O)
    {N : Submodule (MvPolynomial J O)[G] (W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G])}
    {ν : S₀ → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, polyChar J χ (ν i (inr (inl j))) = if j = i then 1 else 0)
    {d : MvPolynomial J O}
    (hd : d ∈ fittingIdeal ((N.restrictScalars (MvPolynomial J O)).map
      (vecMulLinear (fromRows (-of fun (i : S₀) (j : S') ↦ polyChar J χ (ν i (inr (inr j))))
        (1 : Matrix S' S' (MvPolynomial J O))) ∘ₗ evalRowAtChar J χ W (S₀ ⊕ S')))) :
    ∃ (l : ℕ) (w : Fin l → MvPolynomial J O) (B : Fin l → Matrix S' S' (MvPolynomial J O))
      (B' : Fin l → S' → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]),
      (∀ (i : Fin l) (j : S'), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : S') (k : S₀), polyChar J χ (B' i j (inr (inl k))) = 0) ∧
      (∀ (i : Fin l) (j : S'), (fun k : S' ↦ polyChar J χ (B' i j (inr (inr k)))) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by sorry

lemma nonempty_characterRows [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]}
    (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0) {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1) {C : O}
    {q : Fin t → (MvPolynomial J O)[G]}
    (hq : ∀ e e' : Fin t, polyChar J (ξ e') (q e) = if e' = e then .C C else 0)
    (ty : J →o Fin t) {b : Fin t → ℕ∞}
    (h_cost : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    Nonempty (CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) := by sorry

end Steps

end New.Selmer

end RibetFirstOrder
