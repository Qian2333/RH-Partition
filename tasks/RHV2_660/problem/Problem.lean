import New.Congruences.LocalLoss.CrystallineCocycles

open New Matrix Period Lift Module Function Topology Submodule crysCocycles Ideal.Quotient
  NeZero LinearMap LE DistribSMul

def New.Selmer.ComesFromClass {ℓ : ℕ} [ThePrime ℓ] {R Γ d : Type} [CommRing R]
    [PadicIntegerRing R ℓ] [Group Γ] [Fintype d] [DecidableEq d] [OverGp Γ ℓ]
    (𝒬 : GalLattice R Γ → Prop) (σ : Γ →* Matrix d d R) (m : ℕ)
    (s : Γ → d → QuotSpan (ℓ ^ m : R)) : Prop :=
  ∃ Y : GalLattice R Γ, 𝒬 Y ∧ ∃ t : Y →ₗ[R] d → QuotSpan (ℓ ^ m : R),
    (∀ (g : Γ) (x : Y), t (Y.ρ g x) = σ g • t x) ∧ ∃ a ∈ crysCocycles Y.ρ, t ∘ a = s

lemma New.Selmer.ker_compLeft_mkQ_eq_pPowMultiples {ℓ : ℕ} [ThePrime ℓ] {R d : Type} [CommRing R]
    [Algebra ℤ_[ℓ] R] (m : ℕ) :
    ((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).toAddMonoidHom.ker = Period.pPowMultiples (d → R) m := by sorry

lemma New.Selmer.exists_crysCocycles_pow_smul_eq_coboundary {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type}
    [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [OverGp Γ ℓ] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L} (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m) :
    let ψ : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ q)
    ∃ c ∈ crysCocycles (Y.tensor L.tateDual).tateDual.ρ,
      ∀ g : Γ, ℓ ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by sorry

lemma New.Selmer.relLength_le_of_comesFromClass {ℓ : ℕ} [ThePrime ℓ] {R Γ d : Type} [CommRing R]
    [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype d]
    [DecidableEq d] [𝒥 : OverGp Γ ℓ] (h_emb : IsOpenEmbedding 𝒥.toGp) {σ : Γ →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hL : InClass F K U (matrixLattice σ)) {m : ℕ}
    {N : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R))}
    (hN : ∀ s ∈ N, ComesFromClass (InClass F K U) σ m s) :
    relLength N ((crysCocycles (matrixLattice σ).ρ).map
        (((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).compLeft Γ)) ≤
      dualDefect (InClass F K U) (matrixLattice σ).tateDual := by sorry

lemma New.Selmer.comesFromClass_of_mem_ribetCocycles {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type}
    [Fintype X] [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [Group G]
    [Fintype d] [DecidableEq d] [OverGp Γ ℓ] {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R} {F : Filter Γ} {K : Γ → Polynomial R → Prop}
    {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) {m : ℕ}
    {w : G → d → QuotSpan (ℓ ^ m : R)} (hw : w ∈ ribetCocycles u ρ (ℓ ^ m)) :
    ComesFromClass (InClass F K U) (ρ.comp η) m (w ∘ η) := by sorry

lemma New.Selmer.relLength_ribetCocycles_le {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type} [Fintype X]
    [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group G] [Fintype d] [DecidableEq d] [𝒥 : OverGp Γ ℓ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) (m : ℕ)
    (hL : InClass F K U (matrixLattice (ρ.comp η))) :
    relLength (ribetCocycles u ρ (ℓ ^ m))
        ((obeying (relationsOn (crysCocycles (matrixLattice (ρ.comp η)).ρ))
          (QuotSpan (ℓ ^ m : R))).comap (LinearMap.funLeft R (d → QuotSpan (ℓ ^ m : R)) η)) ≤
      dualDefect (InClass F K U) (matrixLattice (ρ.comp η)).tateDual := by sorry

