import Lib.ClassField.GreenbergWiles.SelmerLevels

section TrivialisedCocycles

open Function QuotientGroup MulAction Quotient Set Nat AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

def trivialisedCocycles : AddSubgroup ((X → V) × (G → V)) :=
  AddSubgroup.ofSub
    {p : (X → V.V) × (G → V.V) | Continuous p.2 ∧
      (∀ (g : G) (x : X), V.ρ g (p.1 x) = p.1 (g • x) + p.2 g) ∧ ∀ g ∈ I, p.2 g = 0}
    ⟨0, continuous_zero, by simp, by simp⟩ <| by
    rintro p ⟨hp, hp_triv, hp_zero⟩ q ⟨hq, hq_triv, hq_zero⟩
    refine ⟨hp.add hq.neg, fun g x ↦ ?_, fun g hg ↦ by simp [hp_zero g hg, hq_zero g hg]⟩
    simp [hp_triv, hq_triv]
    abel

variable {X I V} in

lemma mem_trivialisedCocycles {f : X → V} {z : G → V} :
    (f, z) ∈ V.trivialisedCocycles X I ↔
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 := by sorry

abbrev HasFewCocycles (k : ℕ) : Prop :=
  Nat.card (V.trivialisedCocycles X I) ∈ Ioc 0 (Nat.card V ^ k)

namespace trivialisedCocycles

def map (u : A.Hom B) : A.trivialisedCocycles X I →+ B.trivialisedCocycles X I :=
  AddMonoidHom.mk'
    (fun p ↦ ⟨p.1.map (Function.comp u) (Function.comp u), by
      obtain ⟨⟨f, z⟩, h_cont, h_triv, h_zero⟩ := p
      refine ⟨by fun_prop, fun g x ↦ ?_, fun g hg ↦ ?_⟩
      · simpa [u.isIntertwining] using congrArg u (h_triv g x)
      · simpa using congrArg u (h_zero g hg)⟩)
    (by simp)

lemma card_eq_of_isShortExact (h_ses : A.IsShortExact ι π) :
    Nat.card (B.trivialisedCocycles X I) =
      Nat.card (A.trivialisedCocycles X I) * Nat.card (map X I π).range := by sorry

variable {X I V} {k : ℕ}

lemma snd_mem_Z1 [Nonempty X] {p : (X → V) × (G → V)} (hp : p ∈ V.trivialisedCocycles X I) :
    p.2 ∈ Z1 V.ρ := by sorry

lemma exists_mem_of_orbit_reps {κ : Sort*} {x : κ → X}
    (hx : Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → V} (hz : z ∈ Z1 V.ρ)
    (hI : ∀ g ∈ I, z g = 0) (m : κ → V)
    (h_stab : ∀ (i : κ) (g : G), g • x i = x i → z g = V.ρ g (m i) - m i) :
    ∃ f : X → V, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i : κ, f (x i) = m i := by sorry

omit [TopologicalSpace G] in

lemma out_inv_mul_mul_out_mem (H : Subgroup G) (g : G) (x : G ⧸ H) :
    x.out⁻¹ * g * (g⁻¹ • x).out ∈ H := by sorry

lemma corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸ P.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s : G, s⁻¹ * g * s ∈ I)
    {f : X → V} {c : P.toSubgroup → V}
    (h_mem : (f, c) ∈ (V.restrictTo P).trivialisedCocycles X (Subtype.val ⁻¹' I)) :
    (fun y : X ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out (f (x.out⁻¹ • y)),
      fun g : G ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out
        (c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩)) ∈
      V.trivialisedCocycles X I := by sorry

lemma hasFewCocycles_of_isShortExact (h_ses : A.IsShortExact ι π) (hA : A.HasFewCocycles X I k)
    (hC : C.HasFewCocycles X I k) :
    B.HasFewCocycles X I k ∧
      (Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I) →
        (map X I π).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I)) := by sorry

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open NumberField DiscreteModule trivialisedCocycles Cohomology DiscreteUnits NeZero Subgroup
  QuotientGroup InfinitePlace QZChar QZ ZModModule

attribute [local instance low] Fintype.ofFinite

omit [IsProGalois G K Ω] in

lemma eq_one_or_isComplexConj {L : Type} [Field L] [Algebra L Ω] [hG : IsProGalois G L Ω]
    {g : G} {u : InfinitePlace Ω} (h_smul : MulSemiringAction.toAlgAut G ℚ Ω g • u = u) :
    g = 1 ∨ IsComplexConj g := by sorry

lemma IsTameGeneratorFor.exists_apply_eq_nsmul (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) {γ τ : G}
    (hγ : IsTameGeneratorFor m A γ) (hτ : τ ∈ inertiaGroup G A) {V : Type*} [AddCommGroup V]
    [Module (ZMod m) V] (f : G → V) (hf : IsLocallyConstant f)
    (h_add : ∀ g ∈ inertiaGroup G A, ∀ k ∈ inertiaGroup G A, f (g * k) = f g + f k) :
    ∃ c : ℕ, f τ = c • f γ := by sorry

open Pointwise in

lemma IsLargeLevel.SplitPlaces.apply_inertia_eq_zero (hA : IsPlaceOver A v) {i : ι} {γ τ : G}
    (hv : s.v i = v) (hγ : IsTameGeneratorFor m (s.valuationSubring i) γ) (z : Z1 V.ρ)
    (hU : V.TrivialOn U.toOpenSubgroup.toSubgroup) (hz : z.val γ = 0) (hτ : τ ∈ inertiaGroup G A) :
    z.val τ = 0 := by sorry

lemma kummer_eq_zero_of_mem_inertiaGroup {κ : (unitsModule G).H0 →+ Z1 (Representation.trivial ℤ G
  (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule G).H0) (r : DiscreteUnits Ω), m • r = ↑x → ∀ g : G,
      (rootPowHom Ω m).val ((κ x).val g) = unitsRep g r - r)
    (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) (x : ↥(unitsModule G).H0)
    (hx : A x.val.toMul.val = 1) {g : G} (hg : g ∈ inertiaGroup G A) :
    (κ x).val g = 0 := by sorry

open Pointwise in

lemma IsTameGeneratorFor.kummer_apply_conj {γ : G} (hγ : IsTameGeneratorFor m A γ)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
      ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r)
    (h : IsPlaceOver A v) (g : G) {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup)}
    (hu : IsPlaceOver (g • A) u) (hm : ↑m ∉ u.asIdeal)
    (h_dec : decompGroup G (g • A) ≤ U.toOpenSubgroup.toSubgroup)
    (h_mem : g * γ * g⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (DiscreteUnits.ofBase U.toOpenSubgroup.toSubgroup Ω (Additive.ofMul x))).val
        ⟨g * γ * g⁻¹, h_mem⟩ =
      cyclotomicCharMod Ω m g *
        ↑(-(u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log) := by sorry

lemma exists_kummer_root (h_cyc : ∀ g : G, cyclotomicCharMod Ω m g = 1) (χ : G → ZMod m)
    (hχ : Continuous χ) (h_add : ∀ g k : G, χ (g * k) = χ g + χ k) :
    ∃ (r : DiscreteUnits Ω) (x : Additive Kˣ),
      m • r = DiscreteUnits.ofBase G Ω x ∧
      ∀ g : G, (rootPowHom Ω m).val (χ g) = unitsRep g r - r := by sorry

private def IsKummerMap (κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))) : Prop :=
  ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
    ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r

private noncomputable abbrev liftToFixedField :
    IsLargeLevel.SplitPlaces m N ((↑) ⁻¹' I : Set U.toOpenSubgroup.toSubgroup) ⟨⊤, normal_top⟩
      (ι × G ⧸ U.toOpenSubgroup.toSubgroup) :=
  s.liftToSubgroup U.1 ⟨⊤, normal_top⟩ le_rfl le_top (fun g _ ↦ s.cyclotomicCharMod_eq_one _ g.2) _
    out_eq'

private lemma kummer_conj_liftToFixedField {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : IsKummerMap κ) (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup)
    (h_mem : θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul x))).val ⟨_, h_mem⟩ =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ *
        ↑(-(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
          x.val).log) := by sorry

private lemma IsLargeLevel.SplitPlaces.kummer_frob_liftToFixedField
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (hx : x.val ∈ sUnits N)
    (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup) :
    (κ x).val ((liftToFixedField s).φ θ) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨x.val, hx, x.prop⟩)
        θ.fst := by sorry

private lemma snd_trivialisedCocycles_eq_zero_of_smul_eq
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : PlaceAboveLevel N) (q : U.toOpenSubgroup.toSubgroup) (h_fix : (q : G) • y = y) :
    P.snd q = 0 := by sorry

private lemma snd_trivialisedCocycles_eq_zero_of_isComplexConj
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (q : U.toOpenSubgroup.toSubgroup) (h_cc : IsComplexConj q) :
    P.snd q = 0 := by sorry

private lemma snd_eq_zero_of_mem_decompGroup (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (u : FinPlace (fixedFieldOf (K := K) U.toOpenSubgroup.toSubgroup)) (hu : ↑N ∈ u.asIdeal)
    (q : U.toOpenSubgroup.toSubgroup)
    (hq : q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u)) :
    P.snd q = 0 := by sorry

private lemma IsLargeLevel.SplitPlaces.snd_eq_zero_of_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (h_zero : ∀ i : ι, P.snd (γ i) = 0) (g : G) (hg : g ∈ U) :
    P.snd g = 0 := by sorry

private lemma IsLargeLevel.SplitPlaces.sum_ord_smul_kummer_frob_eq_zero [Fintype ι]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (y : DiscreteUnits Ω) (y_unit : y ∈ sUnits N)
    (y_fix : y ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω)
    (x : Additive (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx : m • r = ofBase U.toOpenSubgroup.toSubgroup Ω x)
    (h_cc : ∀ q : U.toOpenSubgroup.toSubgroup, IsComplexConj q → unitsRep q r = r)
    (h_dec : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∈ u.asIdeal →
      ∀ q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u), unitsRep q r = r)
    (h_I : ∀ q : U.toOpenSubgroup.toSubgroup, ↑q ∈ I → unitsRep q r = r) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      -(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
        x.toMul.val).log •
        (ofZModCocycle m (κ ⟨y, y_fix⟩)).val ((liftToFixedField s).φ θ) = 0 := by sorry

private lemma IsLargeLevel.SplitPlaces.sum_symbol_smul_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : ↥(fixedSUnits N U)) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0 := by sorry

variable [NeZero N]

private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_valuation {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m) (a : V.V)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx_pow : ∀ u ∈ {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal},
      ideleAt u (principalIdele x) ∈ (powMonoidHom m).range)
    (hx_unit : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∉ u.asIdeal →
      u ∉ Set.range (liftToFixedField s).v →
        u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x = 1)
    (hx_ord : ∀ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      (((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log =
        -((cyclotomicCharMod Ω m θ.snd.out * f θ).val : ℤ)) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by sorry

private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_sum_symbol_mul_eq_zero
    {γ : ι → G} (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (h_idele : ∀ α : (𝔸f (fixedFieldOf U.toOpenSubgroup.toSubgroup))ˣ,
      (∀ u : Set.unit {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal}
          (fixedFieldOf U.toOpenSubgroup.toSubgroup),
        abelianLift (ofZModCocycle m (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul u.val))))
          (artinMap U.toOpenSubgroup.toSubgroup α) = 1) →
      α ∈ principalIdele.range ⊔
        idelesPowAt {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal} m ⊓
          idelesUnitOff {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal})
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m)
    (hf : ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0)
    (a : V.V) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by sorry

structure IsLargeLevel.SplitPlaces.PowerResidueSymbols [Fintype ι] (γ : ι → G)
    (b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m) : Prop where

  rootPowHom_apply (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω) (hr : m • r = ↑y) (i : ι) :
    (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r

  snd_eq_zero_of_forall_snd_eq_zero (P : (PlaceAboveLevel N → V) × (G → V))
    (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I) (h_zero : ∀ i : ι, P.snd (γ i) = 0)
    (g : G) (hg : g ∈ U) : P.snd g = 0

  sum_smul_eq_zero (P : (PlaceAboveLevel N → V) × (G → V))
    (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I) (y : ↥(fixedSUnits N U)) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0

  exists_mem_trivialisedCocycles
    (h_complex : IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup))
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m)
    (hf : ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0) (a : V.V) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a)

theorem IsLargeLevel.SplitPlaces.exists_powerResidueSymbols (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m, s.PowerResidueSymbols (V := V) γ b := by sorry

lemma IsLargeLevel.SplitPlaces.power_residue_reciprocity (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m,

      (∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
        (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r) ∧
      (∀ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I,

        ((∀ i : ι, P.snd (γ i) = 0) → ∀ g ∈ U, P.snd g = 0) ∧

        ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
          b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0) ∧

      (IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup) →
        ∀ f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m,
          (∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
            b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0) →
          ∀ a : V.V, ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
            P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a)) := by sorry

end New
