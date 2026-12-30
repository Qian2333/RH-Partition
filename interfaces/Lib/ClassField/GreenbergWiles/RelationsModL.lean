import Lib.ClassField.GreenbergWiles.Relations

noncomputable section

namespace New

open NumberField Function Finset DiscreteModule Fintype Subgroup IsLargeLevel

lemma card_torsionBy_le_of_surjective {Y B : Type} [AddCommGroup Y] [AddCommGroup B] [Finite Y]
    (ℓ : ℕ) {p : Y →+ B} (hp : Surjective p) :
    Nat.card (Submodule.torsionBy ℕ B ℓ) ≤ Nat.card (Submodule.torsionBy ℕ Y ℓ) := by sorry

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

def reductions (ℓ : ℕ) (T : Finset (FinPlace K)) :
    Submodule R (Gal(Ω/K) → QuotSMulTop (ℓ : R) (CharacterModule M)) :=
  (D.relations T).map ((Submodule.mkQ _).compLeft Gal(Ω/K))

instance finite_reductions [Finite M] (ℓ : ℕ) (T : Finset (FinPlace K)) :
    Finite (D.reductions ℓ T) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "R", "inst._@.Lib.ClassField.GreenbergWiles.RelationsModL.3992171997._hygCtx._hyg.4", "inst._@.Lib.ClassField.GreenbergWiles.RelationsModL.3992171997._hygCtx._hyg.7", "inst._@.Lib.ClassField.GreenbergWiles.RelationsModL.3992171997._hygCtx._hyg.10", "M", "m", "inst._@.Lib.ClassField.GreenbergWiles.RelationsModL.3992171997._hygCtx._hyg.26", "D", "inst._@.Lib.ClassField.GreenbergWiles.RelationsModL.3992171997._hygCtx._hyg.32", "ℓ", "T"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma apply_eq_of_mkQ_eq {ℓ : ℕ} {χ χ' : CharacterModule M}
    (h_mk : (Submodule.Quotient.mk χ : QuotSMulTop (ℓ : R) (CharacterModule M)) =
      Submodule.Quotient.mk χ') {a : M} (ha : ℓ • a = 0) : χ a = χ' a := by sorry

lemma pow_le_card_reductions_mul [Finite M] (ℓ : ℕ) {ι : Type} [Fintype ι]
    {φ γ : ι → Gal(Ω/K)} {P : Set (FinPlace K)} (hP : P.Finite) {T : Finset (FinPlace K)}
    (h_forms : ∀ ν : ι → CharacterModule M, (∀ z ∈ D.cocycles P, ∑ i : ι, ν i (z (γ i)) = 0) →
      ∃ y ∈ D.relations T, ∀ i : ι, y (φ i) = ν i) :
    Nat.card {a : M // ℓ • a = 0} ^ card ι ≤
      Nat.card (D.reductions ℓ T) * Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) := by sorry

end RelationSetting
namespace IsLargeLevel.SplitPlaces

variable {K ι : Type} [Field K] [EmbeddedNumberField K] {ℓ m N : ℕ} [NeZero m]
  {U O : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}

lemma exists_add_two_primes [NeZero ℓ] [NeZero N]
    [Finite ι] (s : SplitPlaces (K := K) m N I U ι) (hm : ℓ ∣ m)
    (hUO : U.toSubgroup ≤ O.toSubgroup) (hO : ∀ g ∈ O, cyclotomicCharMod Ω ℓ g = 1) (x : Bool → O) :
    ∃ (I' : Set Gal(Ω/K)) (s' : SplitPlaces (K := K) ℓ N I' O (ι ⊕ Bool)),
      (∀ i : ι, s'.v (.inl i) = s.v i) ∧
      (∀ i : ι, s'.φ (.inl i) = s.φ i) ∧
      ∀ j : Bool, (x j).1 * s'.φ (.inr j) ∈ U := by sorry

lemma le_stabilizer (s : SplitPlaces (K := K) m N I U ι) (h_detect : s.FrobeniiDetectRoots)
    (hm : ℓ ∣ m) (hUO : U.toSubgroup ≤ O.toSubgroup) {y : DiscreteUnits Ω}
    (hy : ℓ • y ∈ fixedSUnits N O) (h_frob : ∀ i : ι, unitsRep (s.φ i) y = y) :
    U.toSubgroup ≤ MulAction.stabilizer Gal(Ω/K) y.toMul := by sorry

end IsLargeLevel.SplitPlaces

abbrev DiscreteModule.torsion {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (M : DiscreteModule R G) (ℓ : ℕ) : DiscreteModule R G :=
  M.submodule (ℓ • LinearMap.id).ker fun g a (h : ℓ • a = 0) ↦
    show ℓ • M.ρ g a = 0 by rw [← map_nsmul, h, map_zero]

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)
  {ℓ : ℕ} [Fact ℓ.Prime]

variable (M ℓ) in

def torsionAction : Gal(Ω/K) →* Multiplicative (AddAut (M.torsion ℓ)) × (ZMod ℓ)ˣ :=
  ((DistribMulAction.toAddAut _ (M.torsion ℓ)).comp (M.torsion ℓ).ρ.asGroupHom).prod
    (cyclotomicCharMod Ω ℓ)

lemma cyclotomicCharMod_eq_one_of_mem_ker_torsionAction {g : Gal(Ω/K)}
    (hg : g ∈ (torsionAction M ℓ).ker) : cyclotomicCharMod Ω ℓ g = 1 := by sorry

lemma trivialOn_ker_torsionAction : (M.torsion ℓ).TrivialOn (torsionAction M ℓ).ker := by sorry

lemma le_ker_torsionAction (hm : ℓ ∣ m) : D.subgroup.toSubgroup ≤ (torsionAction M ℓ).ker := by sorry

lemma coprime_index_ker_torsionAction [Finite M] (h_card : Nat.card (M.torsion ℓ) = ℓ) :
    ℓ.Coprime (torsionAction M ℓ).ker.index := by sorry

variable (ℓ) in

def allowedTorsion (v : FinPlace K) :
    Submodule R (decompGroup Gal(Ω/K) (D.place v) → M.torsion ℓ) :=
  (D.allowed v).comap ((Submodule.subtype _).compLeft _)

omit [Fact ℓ.Prime] in

lemma card_torsionBy_cocycles_le [Finite M] {P P' : Set (FinPlace K)} (hP : P ⊆ P')
    (hP' : P'.Finite) : Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) ≤
      Nat.card (selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P') := by sorry

section Procyclic

variable {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ}

lemma exists_generator_mod_ker (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    (H : Subgroup Gal(Ω/K)) (hH : IsClosed (H : Set Gal(Ω/K))) :
    ∃ γ : H, ∀ F ≥ (κ.domRestrict H).ker, F.IsOpen → γ ∈ F → ∀ g : H, g ∈ F := by sorry

open Classical in

lemma card_allowedTorsion_le (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    [Finite M] (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    (v : FinPlace K) :
    Nat.card ↥(D.allowedTorsion ℓ v ⊓
      Z1 ((M.torsion ℓ).restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ) ≤
      if ↑ℓ ∉ v.1 then 1 else Nat.card (M.torsion ℓ) := by sorry

lemma exists_hasFewCocycles_torsion (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    ∃ (O : OpenNormalSubgroup Gal(Ω/K)) (I' : Set Gal(Ω/K))
      (s' : SplitPlaces (K := K) ℓ q I' O (ι ⊕ Bool)), Set.range s.v ⊆ Set.range s'.v ∧
      (M.torsion ℓ).HasFewCocycles (PlaceAboveLevel q) I' (card ι + 3) := by sorry

open Classical in

lemma card_torsionBy_cocycles_mul_pow_le (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    {q : ℕ} [NeZero q] (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.1) {ι : Type} [Fintype ι]
      {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ) *
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ ℓ ^ card ι := by sorry

end Procyclic

theorem exists_pow_le_card_reductions [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ} (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
    (h_card : Nat.card {a : M // ℓ • a = 0} = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥) :
    open Classical in
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ Nat.card (D.reductions ℓ T) := by sorry

end RelationSetting

end New

end
