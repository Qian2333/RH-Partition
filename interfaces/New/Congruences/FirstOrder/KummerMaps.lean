import Lib.ClassField.GreenbergWiles.RelationsModL
import Lib.GaloisRep.Main.Defs
import New.Congruences.FirstOrder.EvenClasses

noncomputable section

namespace New.Selmer

open NumberField Cohomology IsCMField Function Fintype PadicInt Subgroup Finset DiscreteModule QZ

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [CMFieldWithRoot5040 E]

def IsNuSplitPlace (ν : ℕ) (x : FrobeniusDatum E) : Prop :=
  (ℓ : 𝓞 E) ∉ x.place.asIdeal ∧ cyclotomicCharMod Ω (ℓ ^ ν) x.frob = 1

abbrev primeBelowPlus (w : FinPlace E) : FinPlace (maximalRealSubfield E) :=
  w.below (maximalRealSubfield E)

lemma primeBelowPlus_star (w : FinPlace E) : primeBelowPlus (star w) = primeBelowPlus w := by sorry

lemma q_primeBelowPlus (x : FrobeniusDatum E) : (primeBelowPlus x.place).q = x.place.q := by sorry

variable (E) in

def toGalPlus : Gal(Ω/E) →* Gal(Ω/maximalRealSubfield E) :=
  AlgEquiv.restrictScalarsHom (maximalRealSubfield E)

variable (E) in

def conjPlus : Gal(Ω/maximalRealSubfield E) :=
  { cmConj with
    commutes' x := by
      change cmConj (algebraMap E Ω x) = algebraMap E Ω x
      rw [cmConj_algebraMap, mem_maximalRealSubfield_iff_star_eq.1 x.property] }

lemma isOpenEmbedding_toGalPlus : Topology.IsOpenEmbedding (toGalPlus E) := by sorry

lemma index_range_toGalPlus : (toGalPlus E).range.index = 2 := by sorry

lemma isComplexConj_conjPlus : IsComplexConj (conjPlus E) := by sorry

lemma conjPlus_mul_self : conjPlus E * conjPlus E = 1 := by sorry

lemma isFrob_toGalPlus_iff {A : ClosurePlace} {q : ℕ} {g : Gal(Ω/E)} :
    IsFrob A q (toGalPlus E g) ↔ IsFrob A q g := by sorry

lemma toGalPlus_mem_inertiaGroup_iff {A : ClosurePlace} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) A ↔ g ∈ inertiaGroup Gal(Ω/E) A := by sorry

lemma cyclotomicChar_toGalPlus (g : Gal(Ω/E)) :
    cyclotomicChar Ω ℓ (toGalPlus E g) = cyclotomicChar Ω ℓ g := by sorry

lemma toGalPlus_conjGal (g : Gal(Ω/E)) :
    toGalPlus E (conjGal g) = conjPlus E * toGalPlus E g * conjPlus E := by sorry

lemma notMem_range_toGalPlus {c : Gal(Ω/maximalRealSubfield E)} (hc : IsComplexConj c) :
    c ∉ (toGalPlus E).range := by sorry

open Classical in

lemma exists_toGalPlus_eq_ite (σ : Gal(Ω/maximalRealSubfield E)) :
    ∃ g : Gal(Ω/E), toGalPlus E g = if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E := by sorry

def ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) : Gal(Ω/E) := (exists_toGalPlus_eq_ite σ).choose

open Classical in
lemma toGalPlus_ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) :
    toGalPlus E (ofGalPlus σ) = if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E := by sorry

lemma toGalPlus_ofGalPlus_of_mem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∈ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ := by sorry

lemma toGalPlus_ofGalPlus_of_notMem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∉ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ * conjPlus E := by sorry

@[simp] lemma ofGalPlus_toGalPlus (g : Gal(Ω/E)) : ofGalPlus (toGalPlus E g) = g := by sorry

lemma continuous_ofGalPlus : Continuous (ofGalPlus (E := E)) := by sorry

lemma ofGalPlus_mul_eq_or (g h : Gal(Ω/maximalRealSubfield E)) :
    ofGalPlus (g * h) = ofGalPlus g * ofGalPlus h ∨
      ofGalPlus (g * h) = ofGalPlus g * conjGal (ofGalPlus h) := by sorry

lemma inertiaGroup_le_range_toGalPlus (A : ClosurePlace) {v : FinPlace (maximalRealSubfield E)}
    (hA : IsPlaceOver A v) :
    inertiaGroup Gal(Ω/maximalRealSubfield E) A ≤ (toGalPlus E).range := by sorry

lemma ofGalPlus_mem_inertiaAbove {W : Set (FinPlace (maximalRealSubfield E))}
    {g : Gal(Ω/maximalRealSubfield E)} (hg : g ∈ inertiaAbove W) :
    ofGalPlus g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := by sorry

variable (ℓ E) in

def cyclotomicPlus : Gal(Ω/maximalRealSubfield E) →* ℤ_[ℓ]ˣ :=
  .mk' (fun g : Gal(Ω/maximalRealSubfield E) ↦ cyclotomicChar Ω ℓ (ofGalPlus g)) fun g h ↦ by
    rcases ofGalPlus_mul_eq_or g h with h_mul | h_mul <;> simp [h_mul]

lemma cyclotomicPlus_apply (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlus ℓ E g = cyclotomicChar Ω ℓ (ofGalPlus g) := by sorry

lemma continuous_cyclotomicPlus : Continuous (cyclotomicPlus ℓ E) := by sorry

lemma cyclotomicPlus_eq_one_of_mem_inertiaAbove {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ inertiaAbove (placesDividing (maximalRealSubfield E) ℓ)ᶜ) :
    cyclotomicPlus ℓ E g = 1 := by sorry

lemma cyclotomicPlus_eq_one_of_isComplexConj {c : Gal(Ω/maximalRealSubfield E)}
    (hc : IsComplexConj c) : cyclotomicPlus ℓ E c = 1 := by sorry

variable (ℓ E) in

def cyclotomicKerPlus (ν : ℕ) : OpenNormalSubgroup Gal(Ω/maximalRealSubfield E) :=
  haveI : (toGalPlus E).range.Normal := normal_of_index_eq_two index_range_toGalPlus
  .mk ⟨(toGalPlus E).range ⊓ (cyclotomicCharMod Ω (ℓ ^ ν)).ker,
    isOpenEmbedding_toGalPlus.isOpen_range.inter isOpen_ker_cyclotomicCharMod.out⟩

@[simp] lemma toGalPlus_mem_cyclotomicKerPlus_iff {ν : ℕ} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ cyclotomicKerPlus ℓ E ν ↔ cyclotomicCharMod Ω (ℓ ^ ν) g = 1 := by sorry

variable (ℓ E) in

def cyclotomicPlusMod (ν : ℕ) : Gal(Ω/maximalRealSubfield E) →* (ZMod (ℓ ^ ν))ˣ :=
  (Units.map (toZModPow ν).toMonoidHom).comp (cyclotomicPlus ℓ E)

lemma cyclotomicPlusMod_apply (ν : ℕ) (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlusMod ℓ E ν g = cyclotomicCharMod Ω (ℓ ^ ν) (ofGalPlus g) := by sorry

lemma cyclotomicKerPlus_le_ker (ν : ℕ) :
    (cyclotomicKerPlus ℓ E ν).toSubgroup ≤ (cyclotomicPlusMod ℓ E ν).ker := by sorry

lemma isOpen_ker_cyclotomicPlusMod (ν : ℕ) :
    IsOpen ((cyclotomicPlusMod ℓ E ν).ker : Set Gal(Ω/maximalRealSubfield E)) := by sorry

variable (ℓ E) in

abbrev tateTwistPlus (ν e : ℕ) : DiscreteModule (ZMod (ℓ ^ ν)) Gal(Ω/maximalRealSubfield E) :=
  .of (charRep (ZMod (ℓ ^ ν)) (cyclotomicPlusMod ℓ E ν ^ e)⁻¹)
    (((Continuous.of_isOpen_ker _ (isOpen_ker_cyclotomicPlusMod ν)).pow e).inv.fst'.smul
      continuous_snd)

lemma tateTwistPlus_ρ (ν e : ℕ) (g : Gal(Ω/maximalRealSubfield E)) (a : ZMod (ℓ ^ ν)) :
    (tateTwistPlus ℓ E ν e).ρ g a = ((cyclotomicPlusMod ℓ E ν g ^ e)⁻¹).val * a := by sorry

lemma tateTwistPlus_ρ_eq_one {ν : ℕ} (e : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlusMod ℓ E ν g = 1) : (tateTwistPlus ℓ E ν e).ρ g = 1 := by sorry

lemma cyclotomicPlusMod_eq_one (ν : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlus ℓ E g = 1) : cyclotomicPlusMod ℓ E ν g = 1 := by sorry

section Kummer

variable {ν : ℕ} (e : ℕ) {I : Type}

open Classical in

def familyPlace (x : I → FrobeniusDatum E) (u : FinPlace (maximalRealSubfield E)) : ClosurePlace :=
  if h : ∃ i : I, primeBelowPlus (x i).place = u then (x h.choose).valuationSubring else placeOver u

lemma exists_familyPlace_eq {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, primeBelowPlus (x i).place = u ∧ familyPlace x u = (x i).valuationSubring := by sorry

lemma isPlaceOver_familyPlace {x : I → FrobeniusDatum E} (u : FinPlace (maximalRealSubfield E)) :
    IsPlaceOver (familyPlace x u) u := by sorry

lemma exists_isFrob_familyPlace {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, IsFrob (familyPlace x u) u.q (toGalPlus E (x i).frob⁻¹) := by sorry

variable (ℓ) in

def familyPrimes [Finite I] (x : I → FrobeniusDatum E) :
    Finset (FinPlace (maximalRealSubfield E)) :=
  (Set.toFinite (placesDividing (maximalRealSubfield E) ℓ ∪
    Set.range fun i : I ↦ primeBelowPlus (x i).place)).toFinset

lemma mem_familyPrimes [Finite I] {x : I → FrobeniusDatum E}
    {u : FinPlace (maximalRealSubfield E)} :
    u ∈ familyPrimes ℓ x ↔
      (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal ∨ ∃ i : I, primeBelowPlus (x i).place = u := by sorry

lemma cyclotomicPlusMod_eq_one_of_mem_decompGroup [Finite I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u)
    (hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u)) :
    cyclotomicPlusMod ℓ E ν g = 1 := by sorry

def kummerSetting [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i)) :
    RelationSetting (tateTwistPlus ℓ E ν e) (ℓ ^ ν) where
  nsmul_eq_zero a := by simp [CharP.cast_eq_zero]
  subgroup := cyclotomicKerPlus ℓ E ν
  apply_eq_of_mem g hg a := LinearMap.congr_fun
    (tateTwistPlus_ρ_eq_one e (cyclotomicKerPlus_le_ker ν hg)) a
  cyclotomicCharMod_eq_one _ hg := (mem_inf.1 hg).right
  notMem_of_isComplexConj hc hc_mem := notMem_range_toGalPlus hc (mem_inf.1 hc_mem).left
  ρ_eq_one_of_isComplexConj hc :=
    tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_isComplexConj hc))
  localPrimes := familyPrimes ℓ x
  unramified := by
    rintro g ⟨u, hu, hg⟩
    exact tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_mem_inertiaAbove
      ⟨u, fun hℓ ↦ hu (mem_familyPrimes.2 (.inl hℓ)), hg⟩))
  place := familyPlace x
  isPlaceOver := isPlaceOver_familyPlace
  allowed u := .pi {g | (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal → cyclotomicPlus ℓ E g = 1} ⊥
  coboundary_le u hu := by
    rintro _ ⟨a, rfl⟩ g hg
    have g_triv : cyclotomicPlusMod ℓ E ν g = 1 := by
      by_cases hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal
      exacts [cyclotomicPlusMod_eq_one ν (hg hℓ), cyclotomicPlusMod_eq_one_of_mem_decompGroup hx
        ((mem_familyPrimes.1 hu).resolve_left hℓ) hℓ g.property]
    change (tateTwistPlus ℓ E ν e).ρ g a - a = 0
    simp [tateTwistPlus_ρ_eq_one e g_triv]

def IsKummerMap [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop :=
  ∃ y ∈ (kummerSetting e hx).relations T,
    ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)), y (toGalPlus E g) a = ofZMod (ℓ ^ ν) (a * ψ g)

end Kummer

structure HasKummerType (ν e : ℕ) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop where

  isLocallyConstant : IsLocallyConstant ψ

  map_mul {a b : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → cyclotomicCharMod Ω (ℓ ^ ν) b = 1 →
    ψ (a * b) = ψ a + ψ b

  map_conjGal {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → ψ (conjGal a) = -ψ a

  map_conj (g : Gal(Ω/E)) {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 →
    ψ (g * a * g⁻¹) = cyclotomicCharMod Ω (ℓ ^ ν) g ^ (e + 1) * ψ a

namespace HasKummerType

lemma map_one {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) : ψ 1 = 0 := by sorry

lemma map_inv {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (ℓ ^ ν) a = 1) : ψ a⁻¹ = -ψ a := by sorry

lemma map_pow {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (ℓ ^ ν) a = 1) (n : ℕ) : ψ (a ^ n) = n * ψ a := by sorry

end HasKummerType

theorem IsKummerMap.hasKummerType {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) : HasKummerType ν e ψ := by sorry

lemma comp_ofGalPlus_mem_Z1 {ν e : ℕ} {z : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) :
    z ∘ ofGalPlus ∈ Z1 (tateTwistPlus ℓ E ν e).ρ := by sorry

lemma two_nsmul_comp_ofGalPlus_mem_cocycles {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {z : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) {P : Set (FinPlace (maximalRealSubfield E))}
    (hP : ∀ u ∈ familyPrimes ℓ x, u ∉ P)
    (h_unr : ∀ g ∈ inertiaAbove (primeBelowPlus ⁻¹'
      (placesDividing (maximalRealSubfield E) ℓ ∪ P)ᶜ), z g = 0)
    (h_loc : ∀ g ∈ shaLocalSet ℓ E 1, z g = 0) (h_frob : ∀ i : I, z (x i).frob = 0) :
    2 • (z ∘ ofGalPlus) ∈ (kummerSetting e hx).cocycles P := by sorry

omit [ThePrime ℓ] in

lemma primeBelowPlus_mem_of_mem_conjClosure {J : Type} {w : J → FrobeniusDatum E} {t : FinPlace E}
    (ht : t ∈ placesDividing E ℓ ∪ Set.conjClosure (Set.range fun j : J ↦ (w j).place)) :
    primeBelowPlus t ∈ placesDividing (maximalRealSubfield E) ℓ ∪
      Set.range fun j : J ↦ primeBelowPlus (w j).place := by sorry

theorem IsKummerMap.sum_eq_zero {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : familyPrimes ℓ x ⊆ T)
    {J : Type} [Fintype J] {w : J → FrobeniusDatum E} (hw : ∀ j : J, IsNuSplitPlace ν (w j))
    (w_inj : Injective fun j : J ↦ primeBelowPlus (w j).place)
    (w_notMem : ∀ j : J, primeBelowPlus (w j).place ∉ T) {γ : J → Gal(Ω/E)}
    (hγ : ∀ j : J, IsTameGeneratorFor (K := maximalRealSubfield E) (ℓ ^ ν) (w j).valuationSubring
      (toGalPlus E (γ j)))
    {O : CoeffRing ℓ} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun j : J ↦ (w j).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0) :
    ∑ j : J, (ψ (w j).frob).val • 2 • z (γ j) = 0 := by sorry

lemma exists_isTameGeneratorFor_toGalPlus (m : ℕ) [NeZero m] (w : FrobeniusDatum E) :
    ∃ γ : Gal(Ω/E),
      IsTameGeneratorFor (K := maximalRealSubfield E) m w.valuationSubring (toGalPlus E γ) := by sorry

lemma exists_apply_eq_nsmul_of_mem_evenClasses {ν e : ℕ} {w : FrobeniusDatum E}
    (hℓ : (ℓ : 𝓞 E) ∉ w.place.asIdeal) {γ τ : Gal(Ω/E)}
    (hγ : IsTameGeneratorFor (K := maximalRealSubfield E) (ℓ ^ ν) w.valuationSubring
      (toGalPlus E γ))
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) w.valuationSubring) {O : CoeffRing ℓ} {S : Set (FinPlace E)}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (hz : z ∈ evenClasses O S ν e) :
    ∃ n : ℕ, z τ = n • z γ := by sorry

theorem IsKummerMap.nsmul_apply_tameGenerator_eq_zero {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)}
    {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : familyPrimes ℓ x ⊆ T)
    {J : Type} [Fintype J] {w : J → FrobeniusDatum E} (hw : ∀ i : J, IsNuSplitPlace ν (w i))
    (w_inj : Injective fun i : J ↦ primeBelowPlus (w i).place)
    (w_notMem : ∀ i : J, primeBelowPlus (w i).place ∉ T)
    {j : J} (h_zero : ∀ i : J, i ≠ j → ψ (w i).frob = 0)
    {O : CoeffRing ℓ} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (w i).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0)
    {n : ℕ} (hn : 2 * ψ (w j).frob ∣ n) : n • z (w j).isPlaceOver.tameGenerator = 0 := by sorry

def reductionModL {ν : ℕ} (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν))
    (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker) : ZMod ℓ :=
  (ψ g).cast

def kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) (T : Finset (FinPlace (maximalRealSubfield E))) :
    Submodule (ZMod ℓ) ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) (reductionModL '' {ψ | IsKummerMap e hx T ψ})

lemma natCast_dvd_sub_of_cast_eq {ν : ℕ} {a b : ZMod (ℓ ^ ν)}
    (h : (a.cast : ZMod ℓ) = b.cast) : (ℓ : ZMod (ℓ ^ ν)) ∣ a - b := by sorry

lemma exists_apply_toGalPlus_eq_ofZMod {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (y : (kummerSetting e hx).relations T) :
    ∃ ψ : Gal(Ω/E) → ZMod (ℓ ^ ν), ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)),
      y.val (toGalPlus E g) a = ofZMod (ℓ ^ ν) (a * ψ g) := by sorry

lemma finite_kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) : Finite (kummerReductions e hx T) := by sorry

lemma card_reductions_le {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) :
    Nat.card ((kummerSetting e hx).reductions ℓ T) ≤ Nat.card (kummerReductions e hx T) := by sorry

theorem exists_card_lt_finrank_kummerReductions {ν : ℕ} (hν : 0 < ν) (e : ℕ)
    (h_places : 4 ≤ card (InfinitePlace E)) {I : Type} [Fintype I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (x_inj : Injective fun i : I ↦ primeBelowPlus (x i).place) :
    ∃ T : Finset (FinPlace (maximalRealSubfield E)), familyPrimes ℓ x ⊆ T ∧
      card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) := by sorry

end New.Selmer

end
