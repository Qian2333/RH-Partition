import Lib.ClassField.GreenbergWiles.CocycleCounts
import Lib.ClassField.GreenbergWiles.SelmerRelations

noncomputable section

namespace New

open NumberField Function Finset DiscreteModule Fintype commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

structure SplitPrime (m : ℕ) [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) where

  prime : FinPlace K

  place : ClosurePlace

  isPlaceOver : IsPlaceOver place prime

  frob : Gal(Ω/K)

  isFrob : IsFrob place prime.q frob

  frob_mem : frob ∈ U

  tameGenerator : Gal(Ω/K)

  isTameGeneratorFor : IsTameGeneratorFor (K := K) m place tameGenerator

structure RelationSetting (M : DiscreteModule R Gal(Ω/K)) (m : ℕ) [NeZero m] where

  nsmul_eq_zero (a : M) : m • a = 0

  subgroup : OpenNormalSubgroup Gal(Ω/K)

  apply_eq_of_mem : ∀ g ∈ subgroup, ∀ a : M, M.ρ g a = a

  cyclotomicCharMod_eq_one : ∀ g ∈ subgroup, cyclotomicCharMod Ω m g = 1

  notMem_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → c ∉ subgroup

  ρ_eq_one_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → M.ρ c = 1

  localPrimes : Finset (FinPlace K)

  unramified : ∀ g ∈ inertiaAbove (localPrimes : Set (FinPlace K))ᶜ, M.ρ g = 1

  place : FinPlace K → ClosurePlace

  isPlaceOver (v : FinPlace K) : IsPlaceOver (place v) v

  allowed (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (place v) → M)

  coboundary_le : ∀ v ∈ localPrimes, (coboundaryMap
    (M.restrictTo (decompGroup Gal(Ω/K) (place v))).ρ).range ≤ allowed v

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

abbrev cocycles (P : Set (FinPlace K)) : Submodule R (Gal(Ω/K) → M) :=
  selmerZ1 M D.localPrimes D.place D.allowed P

abbrev localCocycles (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (D.place v) → M) :=
  D.allowed v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ

structure IsRelation (T : Finset (FinPlace K)) (y : Gal(Ω/K) → CharacterModule M) : Prop where

  isLocallyConstant : IsLocallyConstant y

  eq_zero_of_notMem : ∀ g ∉ D.subgroup, y g = 0

  map_mul : ∀ a ∈ D.subgroup, ∀ b ∈ D.subgroup, y (a * b) = y a + y b

  map_conj (g : Gal(Ω/K)) : ∀ u ∈ D.subgroup, ∀ a : M,
    y (g * u * g⁻¹) a = (cyclotomicCharMod Ω m g : ZMod m).val • y u (M.ρ g⁻¹ a)

  unramified : ∀ τ ∈ inertiaAbove (T : Set (FinPlace K))ᶜ, y τ = 0

  sum_eq_zero {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup) :
    Injective (fun j : J ↦ (p j).prime) → (∀ j : J, (p j).prime ∉ T) →
    ∀ z ∈ D.cocycles (Set.range fun j : J ↦ (p j).prime),
      ∑ j : J, y (p j).frob (z (p j).tameGenerator) = 0

def relations (T : Finset (FinPlace K)) : Submodule R (Gal(Ω/K) → CharacterModule M) where
  carrier := {y : Gal(Ω/K) → CharacterModule M.V | D.IsRelation T y}
  zero_mem' :=
    { isLocallyConstant := .const 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      map_mul := fun _ _ _ _ ↦ (add_zero _).symm
      map_conj := fun _ _ _ _ ↦ (nsmul_zero _).symm
      unramified := fun _ _ ↦ rfl
      sum_eq_zero := fun _ _ _ _ _ ↦ sum_const_zero }
  add_mem' {y y'} hy hy' :=
    { isLocallyConstant := hy.isLocallyConstant.add hy'.isLocallyConstant
      eq_zero_of_notMem := fun g hg ↦ by
        simp [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by
        simp [hy.map_mul a ha b hb, hy'.map_mul a ha b hb, add_add_add_comm]
      map_conj := fun g u hu a ↦ by
        change y (g * u * g⁻¹) a + y' (g * u * g⁻¹) a =
          (cyclotomicCharMod Ω m g : ZMod m).val • (y u (M.ρ g⁻¹ a) + y' u (M.ρ g⁻¹ a))
        rw [hy.map_conj g u hu, hy'.map_conj g u hu, nsmul_add]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ, hy'.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        change ∑ j, (y (p j).frob (z (p j).tameGenerator) + y' (p j).frob (z (p j).tameGenerator)) =
          0
        simp [sum_add_distrib, hy.sum_eq_zero p hp hT z hz, hy'.sum_eq_zero p hp hT z hz] }
  smul_mem' r y hy :=
    { isLocallyConstant := hy.isLocallyConstant.comp (r • ·)
      eq_zero_of_notMem := fun g hg ↦ by simp [hy.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by simp [hy.map_mul a ha b hb]
      map_conj := fun g u hu a ↦ by simp [hy.map_conj g u hu]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        simpa using hy.sum_eq_zero p hp hT (r • z) (Submodule.smul_mem _ r hz) }

@[simp] lemma mem_relations {T : Finset (FinPlace K)} {y : Gal(Ω/K) → CharacterModule M} :
    y ∈ D.relations T ↔ D.IsRelation T y := by sorry

instance finite_relations [Finite M] (T : Finset (FinPlace K)) : Finite (D.relations T) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "R", "inst._@.Lib.ClassField.GreenbergWiles.Relations.313192333._hygCtx._hyg.4", "inst._@.Lib.ClassField.GreenbergWiles.Relations.313192333._hygCtx._hyg.7", "inst._@.Lib.ClassField.GreenbergWiles.Relations.313192333._hygCtx._hyg.10", "M", "m", "inst._@.Lib.ClassField.GreenbergWiles.Relations.313192333._hygCtx._hyg.26", "D", "inst._@.Lib.ClassField.GreenbergWiles.Relations.313192333._hygCtx._hyg.32", "T"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma cocycles_mono : Monotone D.cocycles := by sorry

include D in
lemma val_one_nsmul (a : M) : (1 : ZMod m).val • a = a := by sorry

section Family

open IsLargeLevel Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

lemma apply_eq_zero_of_notMem (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I D.subgroup J) {i : J} {γ : Gal(Ω/K)}
    (hγ : IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ) {P : Set (FinPlace K)}
    {z : Gal(Ω/K) → M} (hz : z ∈ D.cocycles P) (hi : s.v i ∉ P) : z γ = 0 := by sorry

lemma exists_cocycle_three_values (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} [Fintype J] [DecidableEq J] (s : SplitPlaces m q I D.subgroup J) {γ : J → Gal(Ω/K)}
    (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) {i j k : J}
    {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ z ∈ D.cocycles (range s.v), ∀ n : J, z (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g : ZMod m).val • M.ρ g⁻¹ a else 0 := by sorry

lemma form_eq_add (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {i j k : Gal(Ω/K) ⧸ O.toSubgroup} {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ν i a = ν j a + (cyclotomicCharMod Ω m g : ZMod m).val • ν k (M.ρ g⁻¹ a) := by sorry

lemma form_one_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (a : M) : ν 1 a = 0 := by sorry

lemma form_eq_zero_of_mem_inertiaGroup (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {v : FinPlace K} (hv : ↑q ∉ v.asIdeal) {A : ClosurePlace} (hA : IsPlaceOver A v)
    {τ : Gal(Ω/K)} (hτ : τ ∈ inertiaGroup Gal(Ω/K) A) (a : M) : ν τ a = 0 := by sorry

lemma form_sum_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup)
    (p_inj : Injective fun j : J ↦ (p j).prime) (p_notMem : ∀ j : J, ↑q ∉ (p j).prime.asIdeal)
    (p_ne : ∀ (i : Gal(Ω/K) ⧸ O.toSubgroup) (j : J), s.v i ≠ (p j).prime) {x : Gal(Ω/K) → M}
    (hx : x ∈ D.cocycles (range fun j : J ↦ (p j).prime)) : ∑ j : J,
      ν (p j).frob (x (p j).tameGenerator) = 0 := by sorry

lemma isRelation_ite_form (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    [DecidablePred (· ∈ D.subgroup)] {T : Finset (FinPlace K)}
    (hqT : ∀ v : FinPlace K, ↑q ∈ v.asIdeal → v ∈ T)
    (hsT : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, s.v i ∈ T) :
    D.IsRelation T fun g : Gal(Ω/K) ↦ if g ∈ D.subgroup then ν g else 0 := by sorry

lemma form_frobenius_eq (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (i : Gal(Ω/K) ⧸ O.toSubgroup) : ν (s.φ i) = ν i := by sorry

end Family

structure Avoids (p : ℕ) : Prop where

  coprime : m.Coprime p

  notMem : ∀ v ∈ D.localPrimes, ↑p ∉ v.asIdeal

  inertiaGroup_le (v : FinPlace K) (hv : ↑p ∈ v.asIdeal) (B : ClosurePlace)
    (hB : IsPlaceOver B v) : inertiaGroup Gal(Ω/K) B ≤ D.subgroup

lemma avoids_one : D.Avoids 1 := by sorry

open IsLargeLevel in

theorem exists_splitPlaces_forall_exists_mem_relations {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ (q : ℕ) (_ : NeZero q) (ι : Type) (_ : Fintype ι) (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup ι) (γ : ι → Gal(Ω/K)) (T : Finset (FinPlace K)),

      (∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) ∧

      D.localPrimes ⊆ T ∧

      (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧

      s.FrobeniiDetectRoots ∧

      (∀ i : ι, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) ∧

      ∀ ν : ι → CharacterModule M,
        (∀ z ∈ D.cocycles (Set.range s.v), ∑ i : ι, ν i (z (γ i)) = 0) →
        ∃ y ∈ D.relations T, ∀ i : ι, y (s.φ i) = ν i := by sorry

theorem exists_card_cocycles_le {ℓ r : ℕ} [Fact ℓ.Prime] [IsTotallyComplex K] [Finite M]
    (D : RelationSetting M (ℓ ^ r)) (hr : r ≠ 0) {σ : Gal(Ω/K)} (hσ_cyc : cyclotomicChar Ω ℓ σ = 1)
    (hσ_comm : ∀ g : Gal(Ω/K), ⁅σ, g⁆ ∈ D.subgroup) (hσ_fix : ∀ a : M, M.ρ σ a = a → a = 0)
    {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧ (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
      Nat.card (D.cocycles ∅) * Nat.card M ^ (#D.localPrimes + card (InfinitePlace K)) ≤
        Nat.card (D.relations T) * Nat.card M * ∏ v ∈ D.localPrimes,
          Nat.card (D.localCocycles v) := by sorry

end RelationSetting

end New

end
