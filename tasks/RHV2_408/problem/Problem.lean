import Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity

section ProjectiveCount

open NumberField Nat NeZero Fintype AddSubgroup Finset Submodule AddMonoidHom

attribute [local instance low] Fintype.ofFinite

lemma New.IsLargeLevel.exists_linearMap_factor_of_ker_le {l : ℕ} [Fact l.Prime] {A B V : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] [Module (ZMod l) B] [Module (ZMod l) V]
    (β : A →+ B) (f : A →+ V) (h_ker_le : ∀ y : A, β y = 0 → f y = 0) :
    ∃ v : B →ₗ[ZMod l] V, ∀ y : A, v (β y) = f y := by sorry

lemma New.IsLargeLevel.exists_act_torsion_eq_nsmul {G : Type} [Group G] [TopologicalSpace G]
    [MulSemiringAction G Ω] {K : Type} [Field K] [EmbeddedNumberField K] [IsProGalois G K Ω] (l : ℕ)
    [NeZero l] {N : ℕ} {U : OpenNormalSubgroup G} (z : G) {y : fixedSUnits N U × ℤ}
    (hy : y ∈ torsion ℤ (fixedSUnits N U × ℤ)) :
    ∃ a : ℕ, (cyclotomicCharMod Ω l z).val = a ∧
      ((fixedSUnitsRep N U).prod (Representation.trivial ℤ (G ⧸ (U.toOpenSubgroup : Subgroup G)) ℤ))
        z y = a • y := by sorry

lemma Representation.apply_sum_trace_eq_add {Δ X V : Type} [Group Δ] [Fintype Δ] [MulAction Δ X]
    [AddCommGroup V] (W : Representation ℤ Δ V) (τ : V →+ V)
    (hτ : ∀ a : V, ∑ δ : Δ, W δ (τ (W δ⁻¹ a)) = a) (F : X → V) (x₀ : X) (g : Δ) (c : V)
    (hF : ∀ x : X, W g (F x) = F (g • x) + c) :
    W g (∑ δ : Δ, W δ (τ (W δ⁻¹ (F (δ • x₀))))) = ∑ δ : Δ, W δ (τ (W δ⁻¹ (F (δ • x₀)))) + c := by sorry

section SymbolMaps

namespace New.IsLargeLevel

private lemma exists_act_sub_nsmul_eq_nsmul_of_symbol_eq_zero {G K : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {l N : ℕ} [Fact l.Prime] {U : OpenNormalSubgroup G} {ι : Type}
    (frob : ι → G) (b : fixedSUnits N U →+ ι → ZMod l)
    (hb : ∀ (y : fixedSUnits N U) (r : DiscreteUnits Ω), l • r = ↑y → ∀ i : ι,
      (rootPowHom Ω l).val (b y i) = unitsRep (frob i) r - r)
    {z : G} {n : ℕ}
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (frob i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    (y : fixedSUnits N U) (hy : ∀ i : ι, b y i = 0) :
    ∃ c : fixedSUnits N U, fixedSUnitsRep N U z y - n • y = l • c := by sorry

private noncomputable def symbolIntertwiningMap {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] [NeZero N] {ι : Type} [Fintype ι]
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (b : fixedSUnits N U →+ ι → ZMod l) :
    (ι → V) × (coboundaryMap V.ρ).toAddMonoidHom.ker →+
      ((fixedSUnitsRep N U).prod
        (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)).IntertwiningMap W :=
  let β : fixedSUnits N U →+ ι × (G ⧸ U.toOpenSubgroup.toSubgroup) → ZMod l :=
    mk' (fun y (i, δ) ↦ b (fixedSUnitsRep N U δ y) i) (by simp [funext_iff])
  mk' (fun (a, c) ↦
      ⟨.coprod (∑ θ : ι × G ⧸ (U.toOpenSubgroup : Subgroup G),
        .smulRight (.proj θ ∘ₗ β.toIntLinearMap) (W θ.2⁻¹ (a θ.1))) (.smulRight .id c),
        fun δ ↦ by

          have hc_fixed (g : G) : (c : V) = W g c :=
            (eq_of_sub_eq_zero (congrFun c.prop g)).symm.trans (congrFun (hW g) c)
          ext y
          · simpa [β, ZMod.map_smul] using sum_equiv (.prodCongr 1 (.mulRight δ)) _ _ (by simp)
          · simpa using δ.ind' hc_fixed⟩)
    fun _ _ ↦ by ext <;> simp [sum_add_distrib]

private lemma mem_range_symbolIntertwiningMap {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] [NeZero N] {ι : Type} [Fintype ι]
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (h_tors : ∀ a : V, l • a = 0) {z : G} {n : ℕ} (h_inj_sub : Function.Injective ⇑(V.ρ z - n))
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), W δ (τ (W δ⁻¹ a)) = a)
    (frob : ι → G) (b : fixedSUnits N U →+ ι → ZMod l)
    (hb : ∀ (y : fixedSUnits N U) (r : DiscreteUnits Ω), l • r = ↑y → ∀ i : ι,
      (rootPowHom Ω l).val (b y i) = unitsRep (frob i) r - r)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (frob i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    (x : ((fixedSUnitsRep N U).prod
      (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)).IntertwiningMap W) :
    x ∈ (symbolIntertwiningMap W hW b).range := by sorry

private lemma torsion_le_ker_of_map_act_eq {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] {z : G} {n : ℕ}
    (h_inj_sub : Function.Injective ⇑(V.ρ z - n)) (h_cyc : (cyclotomicCharMod Ω l z).val = n)
    (x : fixedSUnits N U × ℤ →ₗ[ℤ] V)
    (hx : ∀ y : fixedSUnits N U × ℤ, x (((fixedSUnitsRep N U).prod
      (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)) z y) = V.ρ z (x y)) :
    torsion ℤ (fixedSUnits N U × ℤ) ≤ LinearMap.ker x := by sorry

private lemma exists_mem_trivialisedCocycles_of_mem_ker {G K R : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G}
    {U : OpenNormalSubgroup G} [Module (ZMod l) V] [NeZero N] [Finite V] {ι : Type}
    [Fintype ι] {I : Set G}
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), W δ (τ (W δ⁻¹ a)) = a)
    (b : fixedSUnits N U →+ ι → ZMod l) (γ : ι → G)
    (h_conv : ∀ f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod l,
      (∀ y : fixedSUnits N U, ∑ θ : ι × G ⧸ (U.toOpenSubgroup : Subgroup G),
        b (fixedSUnitsRep N U θ.2 y) θ.1 * f θ = 0) →
      ∀ a : V, ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I,
        ∀ i : ι, P.2 (γ i) = ∑ δ : G ⧸ U.toOpenSubgroup.toSubgroup, V.ρ δ.out (f (i, δ) • a))
    {a : ι → V} {c : (coboundaryMap V.ρ).toAddMonoidHom.ker}
    (h_ker : (a, c) ∈ (symbolIntertwiningMap W hW b).ker) :
    c = 0 ∧ ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι, P.2 (γ i) = a i := by sorry

end New.IsLargeLevel

end SymbolMaps

lemma AddMonoidHom.card_eq_card_ker_mul_card_mul_card_range {T J D : Type} [AddCommGroup T]
    [AddCommGroup J] [AddCommGroup D] (r : T →+ J) (p : r.ker →+ D) (hp : p.range = ⊤) :
    Nat.card T = Nat.card p.ker * Nat.card D * Nat.card r.range := by sorry

lemma AddMonoidHom.card_pow_succ_eq_card_mul_card_range_mul_card_ker {ι A B H : Type} [Fintype ι]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H] (d : A →+ B) (j : (ι → A) × d.ker →+ H)
    (hj : Function.Surjective j) :
    Nat.card A ^ (Fintype.card ι + 1) = Nat.card H * Nat.card d.range * Nat.card j.ker := by sorry

lemma New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
    {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
    (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :

    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) ∧

    ((cyclotomicCharMod Ω l z).val = n → IsTotallyComplex K →
      Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) =
        Nat.card V ^ (Fintype.card ι + 1)) := by sorry

lemma New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_isHigmanProjective {G K R ι : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
    {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
    (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U →
      (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) := by sorry

lemma New.IsLargeLevel.SplitPlaces.card_trivialisedCocycles_eq_of_isHigmanProjective
    {G K R ι : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
    [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N]
    {V : DiscreteModule R G} {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι)
    [Fintype ι] {z : G} {n : ℕ} (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U →
      (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    [IsTotallyComplex K] (hz : (cyclotomicCharMod Ω l z).val = n) :
    Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) = Nat.card V ^ (Fintype.card ι + 1) := by sorry

end ProjectiveCount

section GreenbergWilesBound

open NumberField Function Set Nat New.DiscreteModule trivialisedCocycles Quotient Subgroup
  commutatorElement

attribute [local instance low] Fintype.ofFinite

lemma New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots {K ι : Type} [Field K]
    [EmbeddedNumberField K] {l m N : ℕ} [NeZero l] [NeZero m] {I : Set Gal(Ω/K)}
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (G := Gal(Ω/K)) (K := K) m N I U ι)
    (hlm : l ∣ m) (hdetect : s.FrobeniiDetectRoots) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).val = (1 : ℕ)) (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (x : DiscreteUnits Ω) (hx : l • x ∈ fixedSUnits N U) (hφ : ∀ i : ι, unitsRep (s.φ i) x = x)
    (g : Gal(Ω/K)) (hg : unitsRep g (l • x) = l • x) :
    unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x := by sorry

private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_restrict_of_isHigmanProjective
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    {B : OpenSubgroup Gal(Ω/K)} (hUB : U.toOpenSubgroup.toSubgroup ≤ B) (hzB : z ∈ B)
    (Q : OpenNormalSubgroup B.toSubgroup) (hUQ : U.toOpenSubgroup.toSubgroup.subgroupOf B ≤ Q)
    (hQ : ∀ g ∈ Q, cyclotomicCharMod Ω l g = 1) {W : DiscreteModule R B.toSubgroup}
    (hW : W.FiniteKilledFixedInj l Q ⟨z, hzB⟩ 1)
    (hhig : W.IsHigmanProjective Q.toOpenSubgroup.toSubgroup) :
    W.HasFewCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I) (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) ∧
      Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I)) =
        Nat.card W ^ (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) := by sorry

private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_eq_of_map_range_eq_top
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    (hlift : ∀ {W₁ W W₂ : DiscreteModule R Gal(Ω/K)} {j : W₁.Hom W} {π : W.Hom W₂},
      IsShortExact j π → W.FiniteKilledFixedInj l U z 1 → (map (PlaceAboveLevel N) I π).range = ⊤)
    (W : DiscreteModule R Gal(Ω/K)) (hW : W.FiniteKilledFixedInj l U z 1) :
    Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) I) = Nat.card W ^ (Fintype.card ι + 1) := by sorry

private lemma New.DiscreteModule.trivialisedCocycles.fst_injective {R G X : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [MulAction G X] [Nonempty X] {I : Set G}
    (W : DiscreteModule R G) :
    Injective fun p : W.trivialisedCocycles X I ↦ (p : (X → W) × (G → W)).fst := by sorry

private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_hasFewCocycles
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MulAction G X] {I : Set G} {l k : ℕ} [Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_upper : ∀ F : DiscreteModule R G,
      F.FiniteKilledFixedInj l U z 1 → F.HasFewCocycles X I k)
    (h_proj : ∀ F : DiscreteModule R G, F.FiniteKilledFixedInj l U z 1 → F.IsHigmanProjective U →
      Nat.card F ^ k ≤ Nat.card (F.trivialisedCocycles X I))
    {W₁ W W₂ : DiscreteModule R G} {j : W₁.Hom W} {π : W.Hom W₂} (hses : IsShortExact j π)
    (hW : W.FiniteKilledFixedInj l U z 1) :
    (map X I π).range = ⊤ := by sorry

private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_restrictTo
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [Nonempty X] {I : Set G} {B : OpenSubgroup G} [Fintype (G ⧸ B.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ B ∧ ∀ t : G, t⁻¹ * g * t ∈ I) {l : ℕ} (hcop : l.Coprime B.toSubgroup.index)
    {W W₂ : DiscreteModule R G} {π : W.Hom W₂} (hπ_surj : Surjective π)
    (h_fix : ∀ g ∈ I, ∀ m : W, W.ρ g m = m) (h_kill : ∀ u : W₂, l • u = 0)
    {πB : (W.restrictTo B).Hom (W₂.restrictTo B)} (hπB : ∀ m : W, πB m = π m)
    (h_lift : (map X ((↑) ⁻¹' I) πB).range = ⊤) :
    (map X I π).range = ⊤ := by sorry

private lemma OpenSubgroup.exists_le_normal_mem_coprime_index {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (P : OpenSubgroup G) {l : ℕ}
    (hcop : l.Coprime P.toSubgroup.index) {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ P) :
    ∃ B : OpenSubgroup G,
      P ≤ B ∧
      (P.toSubgroup.subgroupOf B).Normal ∧
      z ∈ B ∧
      l.Coprime (P.toSubgroup.subgroupOf B).index ∧
      l.Coprime B.toSubgroup.index := by sorry

theorem New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central {K R ι : Type} [Field K]
    [EmbeddedNumberField K] [CommRing R] {l r N : ℕ} [Fact l.Prime] [NeZero N] {I : Set Gal(Ω/K)}
    {V : DiscreteModule R Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (l ^ r) N I U ι) (hr : r ≠ 0) {z : Gal(Ω/K)}
    (hV : V.FiniteKilledFixedInj (l ^ r) U z 1) (hcyc : cyclotomicChar Ω l z = 1)
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U) (hdetect : s.FrobeniiDetectRoots) :
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) := by sorry

end GreenbergWilesBound
