import Lib.ClassField.GreenbergWiles.Relations
import New.Congruences.Selmer.SelmerData

noncomputable section

namespace New.Selmer.SelmerDatum

open Module Matrix.Module Finset commutatorElement

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

lemma smul_eq_self_of_reduceModPow_eq_one (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)}
    (hg : reduceModPow ℓ M T.ρ g = 1) (b : n → QuotSpan a) : T.ρ g • b = b := by sorry

lemma isLocallyConstant_smul (ha : a ∣ ℓ ^ M) (b : n → QuotSpan a) :
    IsLocallyConstant fun g : Gal(Ω/E) ↦ T.ρ g • b := by sorry

abbrev reductionModule (ha : a ∣ ℓ ^ M) : DiscreteModule O Gal(Ω/E) :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  .of (actionRep O (n → QuotSpan a) T.ρ)
    (continuous_prod_of_discrete_right.2 fun b ↦ (T.isLocallyConstant_smul ha b).continuous)

def reductionKer (M N : ℕ) : OpenNormalSubgroup Gal(Ω/E) where
  toSubgroup := (reduceModPow ℓ M T.ρ).ker ⊓ (cyclotomicCharMod Ω (ℓ ^ N)).ker
  isOpen' := .inter (T.isLocallyConstant M {1}) isOpen_ker_cyclotomicCharMod.1
  isNormal' := inferInstanceAs (Subgroup.Normal (_ ⊓ _))

lemma mem_reductionKer {g : Gal(Ω/E)} :
    g ∈ T.reductionKer M N ↔ reduceModPow ℓ M T.ρ g = 1 ∧ cyclotomicCharMod Ω (ℓ ^ N) g = 1 := by sorry

lemma smul_eq_self_of_mem_reductionKer (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)} (hg : g ∈ T.reductionKer M N)
    (b : n → QuotSpan a) : T.ρ g • b = b := by sorry

lemma mem_reductionKer_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    h ∈ T.reductionKer M N := by sorry

lemma mem_reductionKer_of_mem_inertiaAbove {g : Gal(Ω/E)}
    (hg : g ∈ inertiaAbove (T.places : Set (FinPlace E))ᶜ) : g ∈ T.reductionKer M N := by sorry

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

lemma mem_obeying_tieRelations_iff {q : ℕ} {x : FinPlace E → AuxPrimeData E q × (ι → O)}
    {c : Gal(Ω/E) → n → QuotSpan a} :
    c ∈ obeying (tieRelations J x i) (QuotSpan a) ↔ ∀ v ∈ J, ∀ side : Bool,
      c (idOrConjInv side (x v).1.tameGenerator) =
        (x v).2 i • c (idOrConjInv side (x v).1.frob) := by sorry

lemma coboundary_mem_obeying_tieRelations (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (tieRelations J x i) (QuotSpan a) := by sorry

lemma coboundary_mem_selmerModule (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈
      selmerModule T.ρ T.places (T.localRelations ∪ tieRelations J x i) (QuotSpan a) := by sorry

lemma apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a)
    (side : Bool) :
    z (idOrConjInv side (x P₀).1.tameGenerator) = 0 := by sorry

open scoped Classical in

lemma mem_selmerModule_erase (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) :
    z ∈ selmerModule T.ρ (unionWithConj T.places (R.erase P₀))
      (T.classRelations ∪ tieRelations J x i) (QuotSpan a) := by sorry

open scoped Classical in

def tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    RelationSetting (T.reductionModule ha) (ℓ ^ N) where
  nsmul_eq_zero b := funext fun j ↦ nsmul_quot_eq_zero (ha.trans (pow_dvd_pow _ hN.le)) (b j)
  subgroup := T.reductionKer M N
  apply_eq_of_mem _ hg := T.smul_eq_self_of_mem_reductionKer ha hg
  cyclotomicCharMod_eq_one _ hg := (T.mem_reductionKer.1 hg).2
  notMem_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  ρ_eq_one_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  localPrimes := unionWithConj T.places (J.erase P₀)
  unramified g := fun ⟨v, hv, h_inertia⟩ ↦ LinearMap.ext fun b ↦ by
    change T.ρ g • b = b
    rw [T.unramified g ⟨v, fun h ↦ hv (mem_union_left _ h), h_inertia⟩, one_smul]
  place v := A v
  isPlaceOver v := (A v).property
  allowed v := localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)
  coboundary_le := by
    rintro v - z ⟨b, hb⟩
    exact ⟨fun g ↦ T.ρ g • b - b, mem_selmerModule_of_subset
      (T.coboundary_mem_selmerModule hp hV ha b) .rfl (Set.subset_univ _), hb⟩

open scoped Classical in

lemma mem_cocycles_tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v})
    {S P : Set (FinPlace E)} {K : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {c : Gal(Ω/E) → n → QuotSpan a} (hc : c ∈ selmerModule T.ρ S K (QuotSpan a))
    (hK : T.localRelations ∪ tieRelations J x i ⊆ K)
    (hS : S ⊆ unionWithConj T.places (J.erase P₀) ∪ P) :
    c ∈ (T.tiedSetting hp hV hN ha A).cocycles P := by sorry

lemma tiedSetting_avoids (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    (T.tiedSetting hp hV hN ha A).Avoids P₀.q := by sorry

open scoped Classical in

abbrev dualSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)) :
    Submodule O (Gal(Ω/E) → CharacterModule (n → QuotSpan a)) :=
  (T.tiedSetting hp hV hN ha A).relations (R \ {P₀, star P₀})

lemma exists_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {v : FinPlace E} (hv : v ∈ unionWithConj T.places J) (hvS : v ∉ T.places) :
    ∃ B : ClosurePlace, IsPlaceOver B v ∧
      length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a)) ≤
        length O (n → QuotSpan a) := by sorry

lemma length_add_length_tiedSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    length O (n → QuotSpan a) + length O (T.tiedSelmer J J x i a) ≤
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) := by sorry

open scoped Classical in

lemma exists_length_cocycles_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    ∃ R : Finset (FinPlace E),
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) +
          (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) •
            length O (n → QuotSpan a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + length O (n → QuotSpan a) +
          ∑ v ∈ unionWithConj T.places (J.erase P₀),
            length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v)
              (QuotSpan a)) := by sorry

lemma sum_length_localCocycles_placesDividing_le (a : O) :
    ∑ w : placesDividing E ℓ, length O (localCocycles T.ρ T.localRelations (placeOver w.1)
      (QuotSpan a)) ≤
      (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) • length O (n → QuotSpan a) := by sorry

lemma sum_length_localCocycles_placeOver_le (ha : a ≠ 0) :
    ∑ v ∈ T.places, length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a)) ≤
      (#T.places + Core.numInfPlaces E) • length O (n → QuotSpan a) + T.placesTerm := by sorry

open scoped Classical in

lemma exists_sum_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (ha : a ∣ ℓ ^ M) :
    ∃ A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v},
      ∑ v ∈ unionWithConj T.places (J.erase P₀),
          length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)) ≤
        (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) • length O (n → QuotSpan a) +
          T.placesTerm := by sorry

theorem exists_length_tiedSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M) :
    ∃ (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)),
      length O (T.tiedSelmer J J x i a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + T.placesTerm := by sorry

end New.Selmer.SelmerDatum

end
