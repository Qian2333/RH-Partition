import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity

namespace New.selmerZ1

open NumberField Function Finset QuotientGroup InfinitePlace DiscreteModule Fintype
  IsLargeLevel Submodule Filter Set Pi NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

lemma exists_trivialisation_of_mem (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    {L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M)}
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m N : ℕ} [NeZero m] [NeZero N]
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {ι : Type} (s : SplitPlaces m N I U ι)
    (hT : ∀ v ∈ S, ↑N ∈ v.1) {y : Gal(Ω/K) → M} (hy : y ∈ selmerZ1 M S A L (range s.v))
    (a : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ⊕ InfinitePlace K → M)
    (h_dec : ∀ (v : FinPlace K) (hv : ↑N ∈ v.1), ∀ g ∈ decompGroup Gal(Ω/K) (A v),
      y g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩)) :
    ∃ f : PlaceAboveLevel N → M, (f, y) ∈ M.trivialisedCocycles (PlaceAboveLevel N) I ∧
      ∀ i : ↑{v : FinPlace K | ↑N ∈ v.asIdeal} ⊕ InfinitePlace K, f (Sum.map
        (fun v : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ↦
          ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.2⟩)
        (surjInv (comap_surjective (k := K))) i) = a i := by sorry

theorem card_mul_pow_le (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {k N : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero N] (s : SplitPlaces m N I U ι)
    (hk : M.HasFewCocycles (PlaceAboveLevel N) I k) (hT : ∀ v ∈ S, ↑N ∈ v.1) :
    Nat.card (selmerZ1 M S A L (range s.v)) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ k *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by sorry

lemma _root_.New.natCast_notMem_of_coprime {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    {p q : ℕ} (hqp : q.Coprime p) (hq : ↑q ∈ v.1) : ↑p ∉ v.1 := by sorry

lemma exists_dvd_coprime_sup_idelesUnitOff_eq_top (U : OpenNormalSubgroup Gal(Ω/K))
    (S : Finset (FinPlace K)) (m : ℕ)
    [NeZero m] {p : ℕ} [NeZero p] (hm : m.Coprime p) (hS : ∀ v ∈ S, ↑p ∉ v.1)
    (hU : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, NeZero q ∧ m ∣ q ∧ q.Coprime p ∧ (∀ v ∈ S, ↑q ∈ v.1) ∧
      (∀ {v : FinPlace K} {B : ClosurePlace}, ↑q ∉ v.1 → IsPlaceOver B v →
        inertiaGroup Gal(Ω/K) B ≤ U) ∧
      ∀ (F : IntermediateField K Ω) [NumberField F], F ≤ fixedFieldOf U.1.1 →
        (principalIdele (K := F)).range ⊔ idelesUnitOff {w : FinPlace F | ↑q ∈ w.1} = ⊤ := by sorry

lemma exists_fix_roots_of_units {m : ℕ} [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) (q : ℕ)
    [NeZero q] :
    ∃ O : OpenNormalSubgroup Gal(Ω/K), ∀ g h : Gal(Ω/K),
      (g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U → unitsRep h y = unitsRep g y := by sorry

lemma exists_splitPlaces_frob_mem_coset {m : ℕ} [NeZero m] {U : OpenNormalSubgroup Gal(Ω/K)}
    (hU : ∀ g ∈ U, cyclotomicCharMod Ω m g = 1)
    (S : Finset (FinPlace K)) {p : ℕ} [NeZero p] (hmp : m.Coprime p) (hSp : ∀ v ∈ S, ↑p ∉ v.1)
    (hUp : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, ∃ _ : NeZero q, q.Coprime p ∧
      (∀ v ∈ S, ↑q ∈ v.asIdeal) ∧
      ∀ O : OpenNormalSubgroup Gal(Ω/K), ∃ I : Set Gal(Ω/K),
        ∃ s : SplitPlaces m q I U (Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup),
        (∀ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ↑p ∉ (s.v i).1) ∧
        ∀ g ∈ U, (s.φ g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = g := by sorry

lemma exists_three_values {m : ℕ} [NeZero m] [Module (ZMod m) M] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {J : Type} [NeZero q] [Fintype J]
    [DecidableEq J] (s : SplitPlaces m q I U J)
    {γ : J → Gal(Ω/K)} (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    (hU : M.TrivialOn U.1.1) (hc : ∀ {c : Gal(Ω/K)}, IsComplexConj c → c ∉ U) {i j k : J}
    {g : Gal(Ω/K)} (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I, ∀ n : J, P.2 (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g).1 • M.ρ g⁻¹ a else 0 := by sorry

lemma trivialised_mem_selmer (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I U J) (hS : ∀ v ∈ S, ↑q ∈ v.1)
    {P : (PlaceAboveLevel q → M) × (Gal(Ω/K) → M)}
    (hP : P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I) :
      P.2 ∈ selmerZ1 M S A L (range s.v) := by sorry

lemma card_relations_ge (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {q : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero q] [Fintype ι] (s : SplitPlaces m q I U ι) (γ : ι → Gal(Ω/K))
    (hS : ∀ v ∈ S, ↑q ∈ v.1) (h_few : M.HasFewCocycles (PlaceAboveLevel q) I (card ι + 1))
    (h_le : selmerZ1 M S A L ∅ ≤ selmerZ1 M S A L (range s.v))
    (h_zero : ∀ x ∈ selmerZ1 M S A L ∅, ∀ i : ι, x (γ i) = 0) :
    Nat.card (selmerZ1 M S A L ∅) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card {n : ι → M →+ QZ | ∀ x ∈ selmerZ1 M S A L (range s.v), ∑ i : ι, n i (x (γ i)) = 0} *
        Nat.card M *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by sorry

end New.selmerZ1
