import Lib.ClassField.Global.ExistenceTheorem

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open NeZero NumberField Pointwise MulSemiringAction Set QuotientGroup

def IsTameGeneratorFor (A : ClosurePlace) (γ : G) : Prop :=
  γ ∈ inertiaGroup G A ∧
  ∃ (π : Kˣ) (y : DiscreteUnits Ω),

    IsUniformiser A π.1 ∧
    m • y = ↑(DiscreteUnits.ofBase G Ω (Additive.ofMul π)) ∧
    unitsRep γ y - y = (rootPowHom Ω m).1 1

variable (G) in

lemma exists_isTameGeneratorFor (h : IsPlaceOver B v) : ∃ γ : G, IsTameGeneratorFor m B γ := by sorry

def PlaceAboveLevel : Type := {B : ClosurePlace // B N < 1} ⊕ InfinitePlace Ω
  deriving Nonempty

instance : MulAction G (PlaceAboveLevel N) :=
  @Sum.instMulAction G {B : ClosurePlace // B N < 1} (InfinitePlace Ω) _

    (SubMulAction.mk _ fun g _ hB ↦ by simpa using! (smul_apply_smul_lt_one_iff g).mpr hB).mulAction

    (.compHom _ (toAlgAut G ℚ Ω))

instance (Q : Subgroup G) [Q.Normal] : MulAction (G ⧸ Q) (MulAction.orbitRel.Quotient Q X) where

  smul :=
    .map₂ (· • ·) fun a b hab x y ⟨q, hq⟩ ↦
      ⟨⟨a * q * b⁻¹, by simp [← eq_one_iff, Quotient.sound hab]⟩,
        by simp [← hq, mul_smul, Q.smul_def]⟩
  one_smul := Quotient.ind fun x ↦ congrArg _ (one_smul G x)
  mul_smul := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩
    exact congrArg _ (mul_smul a b x)

lemma DiscreteModule.Z1.eq_zero_on_decompGroup {M : DiscreteModule R G} (x : Z1 M.ρ)
    {v : FinPlace K} {B : ClosurePlace} {φ : G} (h : IsPlaceOver B v) (hφ : IsFrob B v.q φ)
    (h_ine : ∀ g ∈ inertiaGroup G B, x.val g = 0) (h_frob : x.val φ = 0) :
    ∀ g ∈ decompGroup G B, x.val g = 0 := by sorry

def selmerZ1 (S : Set (FinPlace K)) (A : FinPlace K → ClosurePlace)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → V)) (P : Set (FinPlace K)) :
    Submodule R (Gal(Ω/K) → V) :=
  Z1 V.ρ ⊓

    Submodule.pi (inertiaAbove (S ∪ P)ᶜ) ⊥ ⊓

    (Submodule.comap
        (LinearMap.pi fun v ↦ LinearMap.funLeft R V (decompGroup Gal(Ω/K) (A v)).subtype)
        (Submodule.pi S L) ⊓

      Submodule.pi {c : Gal(Ω/K) | IsComplexConj c} ⊥)

theorem finite_cocycles_unramified_outside (V : DiscreteModule R G) [Finite V]
    {S : Set (FinPlace K)} (hS : S.Finite) :
    {z ∈ Z1 V.ρ | ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g ∈ inertiaGroup G A, z g = 0}.Finite := by sorry

lemma selmerZ1.finite_unramified_cocycles (V : DiscreteModule R Gal(Ω/K)) [Finite V]
    {S : Set (FinPlace K)} (hS : S.Finite) :
    (Z1 V.ρ ⊓ Submodule.pi (inertiaAbove Sᶜ) ⊥).carrier.Finite := by sorry

namespace IsLargeLevel

def sUnits : Submodule ℤ (DiscreteUnits Ω) :=

  Submodule.comap (LinearMap.const (R := ℤ) (M₂ := DiscreteUnits Ω) (ι := ClosurePlace))
    (Submodule.pi {B : ClosurePlace | B N = 1} fun B ↦ B.unitGroup.toAddSubgroup.toIntSubmodule)

variable {N} in
lemma mem_sUnits_iff {x : DiscreteUnits Ω} :
    x ∈ sUnits N ↔ ∀ B : ClosurePlace, B N = 1 → B (x.toMul : Ω) = 1 := by sorry

abbrev fixedSUnits : Submodule ℤ (DiscreteUnits Ω) := sUnits N ⊓ (unitsModule U.1.1).H0

abbrev fixedSUnitsRep : Representation ℤ (G ⧸ U.1.1) (fixedSUnits N U) :=
  lift U.1.1
    (unitsRep.subrepresentation (fixedSUnits N U) fun g x ⟨hx_unit, hx_fix⟩ ↦
      ⟨mem_sUnits_iff.2 fun B hB ↦ isEquiv_comap.eq_one_iff_eq_one.1 <|

        mem_sUnits_iff.1 hx_unit (B.comap (toRingHom G Ω g))
          (isEquiv_comap.eq_one_iff_eq_one.2 (by simpa using hB)),
        unitsRep.le_comap_invariants U.1.1 g hx_fix⟩)
    fun u hu ↦ LinearMap.ext fun ⟨x, _, hx_fix⟩ ↦ Subtype.ext (hx_fix ⟨u, hu⟩)

structure SplitPlaces (ι : Type) where

  cyclotomicCharMod_eq_one : ∀ g ∈ U, cyclotomicCharMod Ω m g = 1

  dvd_level : m ∣ N

  v : ι → FinPlace K

  v_injective : v.Injective

  level_notMem (i : ι) : ↑N ∉ (v i).1

  valuationSubring : ι → ClosurePlace

  isPlaceOver (i : ι) : IsPlaceOver (valuationSubring i) (v i)

  φ : ι → G

  isFrob (i : ι) : IsFrob (valuationSubring i) (v i).q (φ i) ∧ φ i ∈ U

  mem_inertia_iff (g : G) :
      g ∈ I ↔ ∃ w : FinPlace K,
        ↑N ∉ w.1 ∧ w ∉ range v ∧ ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup G B

  inertiaGroup_le {v : FinPlace K} {B : ClosurePlace} :
      ↑N ∉ v.1 → IsPlaceOver B v → inertiaGroup G B ≤ U

  principal_sup_idelesUnitOff (F : IntermediateField K Ω) [NumberField F] :
      F ≤ fixedFieldOf U.1.1 →
      (principalIdele (K := F)).range ⊔ idelesUnitOff {w : FinPlace F | ↑N ∈ w.1} = ⊤

variable {m N I U} {ι : Type} (s : SplitPlaces m N I U ι)

lemma ofBase_mem_sUnits {N : ℕ} {x : Kˣ} :
    (DiscreteUnits.ofBase G Ω (Additive.ofMul x)).val ∈ sUnits N ↔
      x ∈ unit {w : FinPlace K | ↑N ∈ w.asIdeal} K := by sorry

abbrev SplitPlaces.FrobeniiDetectRoots : Prop :=
  ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits N U →
    (∀ i : ι, unitsRep (s.φ i) y = y) → ∀ g ∈ U, unitsRep g y = y

lemma mem_sUnits_of_nsmul_mem {r : DiscreteUnits Ω} {y : fixedSUnits N U} (hr : m • r = y.val) :
    r ∈ sUnits N := by sorry

lemma SplitPlaces.decompGroup_le (s : SplitPlaces m N I U ι) {i : ι}
    (h : IsPlaceOver B (s.v i)) : decompGroup G B ≤ U := by sorry

def SplitPlaces.liftToSubgroup (B : OpenSubgroup G) (Q : OpenNormalSubgroup B.1) (hUB : U.1.1 ≤ B)
    (hUQ : U.1.1.subgroupOf B ≤ Q) (h_fix : ∀ g ∈ Q, cyclotomicCharMod Ω m g = 1) (σ : G ⧸ B.1 → G)
    (hσ : ∀ x : G ⧸ (B : Subgroup G), σ x = x) :
    SplitPlaces m N ((↑) ⁻¹' I) Q (ι × G ⧸ B.1) := by

  have h_over (θ : ι × G ⧸ B.1) : IsPlaceOver ((σ θ.2)⁻¹ • s.valuationSubring θ.1) (s.v θ.1) :=
    (s.isPlaceOver θ.1).smul (σ θ.2)⁻¹

  choose w hw h_below using fun θ ↦ (h_over θ).exists_above (L := fixedFieldOf B.1)
  have h_conj (θ : ι × G ⧸ B.1) : (σ θ.2)⁻¹ * s.φ θ.1 * (σ θ.2)⁻¹⁻¹ ∈ U := U.2.1 _ (s.isFrob _).2 _
  refine
    { cyclotomicCharMod_eq_one := h_fix
      dvd_level := s.dvd_level
      v := w
      v_injective := fun ⟨i, x⟩ ⟨j, y⟩ h_eq ↦ ?_
      level_notMem θ := s.level_notMem θ.1 ∘ by simp [← h_below]
      valuationSubring θ := (σ θ.2)⁻¹ • s.valuationSubring θ.1
      isPlaceOver := hw
      φ θ := ⟨_, hUB (h_conj θ)⟩
      isFrob θ := ⟨?_, hUQ (h_conj θ)⟩
      mem_inertia_iff g := (s.mem_inertia_iff g).trans ⟨?_, ?_⟩
      inertiaGroup_le hN hC _ hg := hUQ (s.inertiaGroup_le (by simpa) hC.isPlaceOver_below hg)
      principal_sup_idelesUnitOff F hF h_le :=
        have : NumberField (F.restrictScalars K) := hF
        s.principal_sup_idelesUnitOff (F.restrictScalars K) fun _ ha ⟨g, hg⟩ ↦
          h_le ha ⟨⟨g, hUB hg⟩, hUQ hg⟩ }
  ·

    obtain rfl : i = j :=
      s.v_injective (by simpa [h_below] using congrArg (FinPlace.below K) h_eq)
    obtain ⟨t, ht⟩ := (h_eq ▸ hw (i, x) : IsPlaceOver _ (w (i, y))).exists_smul B.1 (hw (i, y))
    have h_dec : t * ((σ x)⁻¹ * σ y) ∈ decompGroup G ((σ y)⁻¹ • s.valuationSubring i) := by
      simpa [mul_smul]
    rw [← hσ x, ← hσ y, QuotientGroup.eq.2
      ((mul_mem_cancel_left t.2).1 (hUB (s.decompGroup_le (h_over (i, y)) h_dec)))]
  ·
    have h_card : (w θ).q = (s.v θ.1).q :=
      (((h_over θ).ramification_in_tower _ (hw θ)).1 ((s.decompGroup_le (h_over θ)).trans hUB)).1
    exact h_card ▸ (s.isFrob _).1.conj _
  ·
    rintro ⟨v, hN, hv, C, hC, hg⟩
    obtain ⟨v', hC', rfl⟩ := hC.exists_above (L := fixedFieldOf B.1)
    exact ⟨v', hN ∘ by simp, fun ⟨θ, hθ⟩ ↦ hv (by simp [← hθ, h_below]), C, hC', hg⟩
  ·

    rintro ⟨v, hN, hv, C, hC, hg⟩
    refine ⟨_, by simpa, fun ⟨i, hi⟩ ↦ ?_, C, hC.isPlaceOver_below, hg⟩
    obtain ⟨a, ha⟩ := hC.isPlaceOver_below.exists_smul G (hi ▸ s.isPlaceOver i)

    exact hv ⟨(i, a), (hw _).unique
      (by simpa [smul_smul, ← ha] using! hC.smul (⟨_, QuotientGroup.eq.1 (hσ a)⟩ : B.1))⟩

lemma SplitPlaces.mem_and_conj_mem (s : SplitPlaces m N I U ι) (g : G) (hg : g ∈ I) :
    g ∈ U ∧ ∀ t : G, t⁻¹ * g * t ∈ I := by sorry

end IsLargeLevel

end New

section EquivariantUnits

open Quot NumberField Pointwise MulAction InfinitePlace Units Matrix NeZero Function Module
  LinearMap Set Ideal

namespace New

variable (G : Type)
  {K : Type} [Group G] [TopologicalSpace G] [Field K] [NumberField K] (N : ℕ) [NeZero N]

lemma finrank_prod_int_le_of_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] {f : A →ₗ[ℤ] B} (hf : Surjective f) :
    finrank ℤ (B × ℤ) ≤ finrank ℤ A + 1 := by sorry

lemma linearIndependent_sUnit_log {S : Set (FinPlace K)} [Fintype S]
    {M : S ⊕ InfinitePlace K → S.unit K × ℤ → ℝ}
    (h_fin : ∀ (v : S) (u : S.unit K × ℤ), M (Sum.inl v) u = 0 ↔ v.val.valuation K u.1.val = 1)
    (h_inf : ∀ (w : InfinitePlace K) (u : S.unit K × ℤ),
      M (Sum.inr w) u = Real.log (w u.1.val) + u.2) :
    LinearIndependent ℝ M := by sorry

variable [Algebra K Ω] [MulSemiringAction G Ω] [IsProGalois G K Ω]

lemma PlaceAboveLevel.bijective_orbits (G : Type) {K : Type} [Group G] [TopologicalSpace G]
    [Field K] [NumberField K] (N : ℕ) [NeZero N] [Algebra K Ω] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {A : FinPlace K → ClosurePlace}
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v) :
    let liftFinite (v : {v : FinPlace K | (N : 𝓞 K) ∈ v.asIdeal}) :
        {B : ClosurePlace // B.valuation N < 1} :=
      ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.property⟩
    let liftInfinite : InfinitePlace K → InfinitePlace Ω := surjInv comap_surjective
    Bijective
      (Quotient.mk (orbitRel G (PlaceAboveLevel N)) ∘ Sum.map liftFinite liftInfinite) := by sorry

omit [NeZero N] in

lemma exists_surjective_sUnit_to_fixedSUnits (Q : OpenNormalSubgroup G) :
    let F : IntermediateField K Ω := fixedFieldOf Q.1.1
    let S : Set (FinPlace F) := {v : FinPlace F | ↑N ∈ v.asIdeal}
    ∃ ε : Additive (S.unit F) →+ IsLargeLevel.fixedSUnits N Q,
      Surjective ε ∧ ∀ x : Additive (S.unit F),
        (ε x).1 = (DiscreteUnits.ofBase Q.1.1 Ω (.ofMul x.toMul.1)).1 := by sorry

include K

lemma ordRat_inv_smul {B : ValuationSubring Ω} (hB : B.valuation N < 1) (g : G)
    (y : DiscreteUnits Ω) : ordRat K B (unitsRep g⁻¹ y) = ordRat K (g • B) y := by sorry

lemma IsLargeLevel.dirichlet_fixedSUnits (Q : OpenNormalSubgroup G) :
    let X := orbitRel.Quotient Q.toOpenSubgroup.toSubgroup (PlaceAboveLevel N)
    Module.Finite ℤ (fixedSUnits N Q) ∧
    ∃ Λ : X → fixedSUnits N Q × ℤ →ₗ[ℤ] ℝ,

      (∀ (g : G ⧸ Q.toOpenSubgroup.toSubgroup) (z : X) (y : fixedSUnits N Q × ℤ),
        Λ z
            ((fixedSUnitsRep N Q).prod
              (Representation.trivial ℤ (G ⧸ Q.toOpenSubgroup.toSubgroup) ℤ) g⁻¹ y) =
          Λ (g • z) y) ∧

      LinearIndependent ℝ Λ ∧

      finrank ℤ (fixedSUnits N Q × ℤ) ≤ Nat.card X := by sorry

end New

end EquivariantUnits

end
