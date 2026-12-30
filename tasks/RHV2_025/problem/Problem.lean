import Lib.ClassField.Places.GaloisDefs

noncomputable section

namespace New

open Submodule DistribMulAction

variable {R G M H N : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)
  [Group H] [TopologicalSpace H] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] {ρ' : Representation R H N} (φ : H →ₜ* G) (u : M →ₗ[R] N)
  (h : ∀ (g : H) (m : M), u (ρ (φ g) m) = ρ' g (u m) := by bound)

instance (priority := 100) : ContinuousConstSMul R M := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "M", "inst._@.Lib.ClassField.GaloisCohomology.ContinuousCocycles.2327770464._hygCtx._hyg.7", "inst._@.Lib.ClassField.GaloisCohomology.ContinuousCocycles.2327770464._hygCtx._hyg.16", "inst._@.Lib.ClassField.GaloisCohomology.ContinuousCocycles.2327770464._hygCtx._hyg.19", "inst._@.Lib.ClassField.GaloisCohomology.ContinuousCocycles.2327770464._hygCtx._hyg.23", "inst._@.Lib.ClassField.GaloisCohomology.ContinuousCocycles.2327770464._hygCtx._hyg.26"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def Z1 : Submodule R (G → M) :=
  Submodule.mk (R := R)
    { carrier := {f : G → M | Continuous f ∧ ∀ g h : G, f (g * h) = f g + ρ g (f h)}
      add_mem' := fun ⟨hf, hf_mul⟩ ⟨hf', hf'_mul⟩ ↦
        ⟨hf.add hf', by simp [hf_mul, hf'_mul, add_add_add_comm]⟩
      zero_mem' := ⟨continuous_zero, by simp⟩ }
    fun c f ⟨hf, hf_mul⟩ ↦ ⟨hf.const_smul c, by simp [hf_mul]⟩

abbrev coboundaryMap : M →ₗ[R] G → M := LinearMap.pi fun g ↦ ρ g - LinearMap.id

def Z2 : Submodule R (G × G → M) :=
  ofLinearComb (R := R)
    {f : G × G → M | Continuous f ∧
      ∀ g h k : G, f (g * h, k) = f (g, h * k) - f (g, h) + ρ g (f (h, k))}
    ⟨0, continuous_zero, by simp⟩
    fun f ⟨hf, hf_eq⟩ f' ⟨hf', hf'_eq⟩ a b ↦ ⟨by fun_prop, fun g h k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hf_eq, hf'_eq, map_add, map_smul]
      module⟩

def B2 : Submodule R (G × G → M) :=
  ofLinearComb
    {f : G × G → M | ∃ c : G → M,
      Continuous c ∧ ∀ g h : G, f (g, h) = ρ g (c h) - c (g * h) + c g}
    ⟨0, 0, continuous_zero, by simp⟩
    fun f ⟨c, hc, hf⟩ f' ⟨c', hc', hf'⟩ a b ↦ ⟨a • c + b • c', by fun_prop, fun g h ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hf, hf', map_add, map_smul]
      module⟩

@[instance_reducible]
def H2 : Type _ := Z2 ρ ⧸ (B2 ρ).comap (Z2 ρ).subtype
  deriving AddCommGroup, Module R

variable {ρ}

abbrev pairMapZ1 : Z1 ρ →+ Z1 ρ' where
  toFun f := ⟨fun g ↦ u (f.1 (φ.1 g)), f.2.imp (by continuity) (by aesop)⟩
  map_zero' := by bound
  map_add' := by bound

def pairMapH2 : H2 ρ →ₗ[R] H2 ρ' :=
  mapQ (comap (Z2 ρ).subtype (B2 ρ)) (comap (Z2 ρ').subtype (B2 ρ'))
    { toFun f :=
        ⟨fun p ↦ u (f.1 (p.map φ φ)), by have := f.2.1; fun_prop, fun g g' g'' ↦ by simp [f.2.2, h]⟩
      map_add' f f' := Subtype.ext (funext (by simp))
      map_smul' a f := Subtype.ext (funext (by simp)) }

    fun f ⟨c, hc, hf⟩ ↦ ⟨u ∘ c ∘ φ, by fun_prop, by simp_all⟩

variable (R) in

abbrev actionRep (M : Type*) [AddCommMonoid M] [Module R M] {G S : Type*} [Monoid G] [Monoid S]
    [DistribMulAction S M] [SMulCommClass S R M] (χ : G →* S) : Representation R G M :=
  (toModuleEnd R M).comp χ

def charRep (M : Type*) [AddCommGroup M] [Module R M] (χ : G →* Rˣ) : Representation R G M :=
  actionRep R M ((Units.coeHom R).comp χ)

end New

section CyclicClass

open Int QuotientAddGroup

namespace New

def QZ : Type := AddCircle (1 : ℚ)
  deriving AddCommGroup, DivisibleBy _ ℤ

instance : TopologicalSpace QZ := ⊥

instance : DiscreteTopology QZ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #[]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def QZ.mk : ℚ →+ QZ := mk' (AddSubgroup.zmultiples 1)

def QZ.fracRep (a : QZ) : ℚ := (a.equivIco 1 0 : ℚ)

def QZ.carry (a b : QZ) : ℤ := ⌊fracRep a + fracRep b⌋

@[simp]
lemma QZ.mk_fracRep (a : QZ) : mk a.fracRep = a := by sorry

lemma QZ.fracRep_mk (r : ℚ) : fracRep (mk r) = fract r := by sorry

lemma QZ.fracRep_add (a b : QZ) : fracRep (a + b) = fract (fracRep a + fracRep b) := by sorry

@[push_cast]
lemma QZ.cast_carry (a b : QZ) : carry a b = fracRep a + fracRep b - fracRep (a + b) := by sorry

lemma QZ.carry_add_add_carry (a b c : QZ) :
    carry (a + b) c + carry a b = carry a (b + c) + carry b c := by sorry

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

variable (G) in

abbrev QZChar : Submodule ℤ (G → QZ) := Z1 (Representation.trivial ℤ G QZ)

lemma QZChar.apply_mul (χ : QZChar G) (g h : G) :
    (χ : G → QZ) (g * h) = (χ : G → QZ) g + (χ : G → QZ) h := by sorry

lemma carry_smul_mem_Z2 (χ : QZChar G) (w : ρ.invariants) :
    (fun p : G × G ↦ ((χ : G → QZ) p.fst).carry ((χ : G → QZ) p.snd) • (w : M)) ∈ Z2 ρ := by sorry

def cyclicClass : QZChar G →+ ρ.invariants →+ H2 ρ :=
  AddMonoidHom.mk'
    (fun χ ↦
      AddMonoidHom.mk' (fun w ↦ ⟦⟨fun p ↦ (χ.1 p.1).carry (χ.1 p.2) • w, carry_smul_mem_Z2 ρ χ w⟩⟧)
        (fun w w' ↦ by aesop))
    (fun ⟨χ, hχ_cont, hχ⟩ ⟨ψ, hψ_cont, hψ⟩ ↦ by

      refine AddMonoidHom.ext fun w ↦ (Submodule.Quotient.eq _).mpr
        ⟨fun g ↦ (χ g).carry (ψ g) • -w, by fun_prop, fun g h ↦ ?_⟩
      have hw_inv : ρ g (w : M) = w := w.prop g
      show (χ g + ψ g).carry (χ h + ψ h) • (w : M) -
          ((χ g).carry (χ h) • (w : M) + (ψ g).carry (ψ h) • (w : M)) =
        ρ g ((χ h).carry (ψ h) • -(w : M)) - (χ (g * h)).carry (ψ (g * h)) • -(w : M) +
          (χ g).carry (ψ g) • -(w : M)
      simp only [hχ, hψ, Representation.trivial_apply, map_zsmul, map_neg, hw_inv]

      match_scalars
      qify
      grind)

end New

end CyclicClass

section LocalDefs

open NumberField Units
open scoped Classical

namespace New

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ]

def IsUniformiser (π : K) : Prop :=
  ∀ x : K, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H

variable (Ω) (χ : QZChar Γ)

def cyclotomicCharMod (N : ℕ) [NeZero N] [HasEnoughRootsOfUnity Ω N] : Γ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp
    (MulSemiringAction.toRingAut Γ Ω)

def QZChar.toHom : Γ →* Multiplicative QZ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd ((χ : Γ → QZ) g)) (by simp [QZChar.apply_mul])

abbrev QZChar.ker : Subgroup Γ := (toHom χ).ker

lemma QZChar.toHom_apply (g : Γ) : toHom χ g = Multiplicative.ofAdd ((χ : Γ → QZ) g) := by sorry

lemma QZChar.mem_ker_iff {g : Γ} : g ∈ QZChar.ker χ ↔ (χ : Γ → QZ) g = 0 := by sorry

lemma QZChar.isClosed_ker : IsClosed (QZChar.ker χ : Set Γ) := by sorry

def QZChar.abelianLift [IsTopologicalGroup Γ] (χ : QZChar Γ) :
    TopologicalAbelianization Γ →* Multiplicative QZ :=

  QuotientGroup.lift (commutator Γ).topologicalClosure (toHom χ)
    (closure_minimal (Abelianization.commutator_subset_ker (toHom χ)) (QZChar.isClosed_ker χ))

variable (Γ)

def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] :
    Additive Kˣ →+ (unitsRep (Γ := Γ) (Ω := Ω)).invariants :=
  (map (algebraMap K Ω)).toAdditive.codRestrict unitsRep.invariants
    fun x g ↦ ext (smul_algebraMap g (x.toMul : K))

end New

namespace New

variable (Γ K : Type*) {Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (A : ValuationSubring Ω) [TopologicalSpace Γ]

section

variable [IsTopologicalGroup Γ]

abbrev residueCard : ℕ := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))

def ordRat : DiscreteUnits Ω →+ ℚ :=
  Classical.epsilon fun f : DiscreteUnits Ω →+ ℚ ↦
    ∀ π : Kˣ, IsUniformiser A (π : K) → ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
      A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

lemma valuation_pow_eq_iff_mul_ordRat_eq_of_exists
    (h_exists : ∃ f : DiscreteUnits Ω →+ ℚ, ∀ π : Kˣ, IsUniformiser A (π : K) →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a)
    (π : Kˣ) (hπ : IsUniformiser A (π : K)) (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * ordRat K A x = a := by sorry

def IsClassOfInvariant (b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω))) : Prop :=
  Function.Injective b ∧
  ∀ χ : QZChar Γ,
    (∀ g ∈ inertiaGroup Γ A, (χ : Γ → QZ) g = 0) →
    ∀ φ : Γ, IsFrob A (residueCard K A) φ →
    ∀ (w : (unitsRep (Γ := Γ) (Ω := Ω)).invariants) (n : ℤ),
      ordRat K A (w : DiscreteUnits Ω) = n →
      cyclicClass unitsRep χ w = n • b ((χ : Γ → QZ) φ)

def Cohomology.classOfInvariant : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)) :=
  Classical.epsilon (IsClassOfInvariant Γ K A)

omit [IsTopologicalGroup Γ] in

lemma Cohomology.isClassOfInvariant_classOfInvariant_of_exists
    (h_exists : ∃ b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)), IsClassOfInvariant Γ K A b) :
    IsClassOfInvariant Γ K A (Cohomology.classOfInvariant Γ K A) := by sorry

def IsLocalArtin {L : Type*} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω]
    (f : Lˣ →* TopologicalAbelianization Γ) : Prop :=
  ∀ (χ : QZChar Γ) (x : Lˣ),
    Cohomology.classOfInvariant Γ K A (QZChar.abelianLift χ (f x)).toAdd =
      -cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))

end

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

def localArtin : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) :=
  Classical.epsilon fun f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) ↦
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))

lemma isLocalArtin_localArtin_comp_of_exists
    (h_exists : ∃ f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A),
      IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      ((localArtin Γ A v).comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom)) := by sorry

def placeOver [Algebra K New.Ω] : ClosurePlace := Classical.epsilon fun A ↦ IsPlaceOver A v

omit [NumberField K] in

lemma isPlaceOver_placeOver_of_exists [Algebra K New.Ω]
    (h_exists : ∃ B : ClosurePlace, IsPlaceOver B v) :
    IsPlaceOver (placeOver v) v := by sorry

end New

end LocalDefs

section DiscreteModule

variable (R Γ : Type)
  {G : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

structure New.DiscreteModule where of ::

  {V : Type}

  [addCommGroup : AddCommGroup V]

  [moduleR : Module R V]

  [topologicalSpace : TopologicalSpace V]

  [discrete : DiscreteTopology V]

  ρ : Representation R Γ V

  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]
    fun_prop

def New.subgroupIncl (U : Subgroup G) : U →ₜ* G := ContinuousMonoidHom.mk U.subtype

end DiscreteModule

namespace New.DiscreteModule

attribute [instance] addCommGroup moduleR topologicalSpace discrete

attribute [fun_prop] continuous

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

instance : CoeSort (DiscreteModule R Γ) Type := ⟨V⟩

abbrev Hom : Type := M.ρ.IntertwiningMap A.ρ

variable {M} {N P : DiscreteModule R Γ} (ι : M.Hom N) (π : N.Hom P) (φ : G →ₜ* Γ)

abbrev coboundary : A.V →ₗ[R] Z1 A.ρ :=
  (coboundaryMap A.ρ).codRestrict (Z1 A.ρ) (by
    simp [Z1, LinearMap.pi]
    fun_prop)

abbrev H0 : Submodule R A.V := A.ρ.invariants

abbrev H2 : Type := New.H2 A.ρ

abbrev restrictAlong : DiscreteModule R G := of (A.ρ.comp φ.toMonoidHom)

abbrev restrictTo (U : Subgroup Γ) : DiscreteModule R U := A.restrictAlong (subgroupIncl U)

abbrev resH2 (U : Subgroup Γ) : A.H2 →ₗ[R] (A.restrictTo U).H2 :=
  pairMapH2 (subgroupIncl U) LinearMap.id

abbrev Hom.mapH2 : New.H2 M.ρ →ₗ[R] New.H2 N.ρ :=
  pairMapH2 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

def IsShortExact : Prop := (⇑ι).Injective ∧ (⇑ι).Exact π ∧ (⇑π).Surjective

variable {ι π} (W : Submodule R A.V) (h : ∀ (g : Γ), W ≤ Submodule.comap (A.ρ g) W)

lemma IsShortExact.restrictAlong (h_exact : IsShortExact ι π) :
    (M.restrictAlong φ).IsShortExact (N := N.restrictAlong φ) (P := P.restrictAlong φ)
      ⟨ι.toLinearMap, fun g : G ↦ ι.isIntertwining' (φ g)⟩
      ⟨π.toLinearMap, fun g : G ↦ π.isIntertwining' (φ g)⟩ := by sorry

abbrev submodule : DiscreteModule R Γ := of (A.ρ.subrepresentation W h)

private lemma discreteTopology_quotient : DiscreteTopology (A.V ⧸ W) := by sorry

abbrev quotient : DiscreteModule R Γ :=
  of (A.ρ.quotient W h)

    ((IsOpenQuotientMap.id.prodMap W.isOpenQuotientMap_mkQ).continuous_comp_iff.mp
      (W.mkQL.cont.comp A.continuous))
    (discrete := discreteTopology_quotient A W)

lemma isShortExact_submodule (W : Submodule R A.V)
    (hW_stable : ∀ g : Γ, W ≤ Submodule.comap (A.ρ g) W) :
    (A.submodule W hW_stable).IsShortExact (P := A.quotient W hW_stable)
      ⟨W.subtype, fun _ : Γ ↦ rfl⟩ ⟨W.mkQ, fun _ : Γ ↦ rfl⟩ := by sorry

end New.DiscreteModule

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (A : DiscreteModule R Γ)
  [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

abbrev funModule : DiscreteModule R Γ :=
  of
    { toFun g := LinearMap.pi fun x : Γ ⧸ U ↦ A.ρ g ∘ₗ LinearMap.proj (g⁻¹ • x)
      map_one' := by aesop
      map_mul' := by aesop (add simp mul_smul) }

def const : A.Hom (A.funModule U) := ⟨LinearMap.const, fun _ : Γ ↦ rfl⟩

attribute [local instance low] Fintype.ofFinite in

def sum : (A.funModule U).Hom A :=
  ⟨∑ x : Γ ⧸ U, LinearMap.proj x, by

    simp [DFunLike.ext_iff, ← map_sum, (MulAction.bijective _).sum_comp]⟩

end New.DiscreteModule

section CocycleCounts

open Function Set AddSubgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {M N P : DiscreteModule R Γ} (ι : M.Hom N) {π : N.Hom P}

abbrev Hom.mapZ1 : New.Z1 M.ρ →+ New.Z1 N.ρ :=
  pairMapZ1 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

lemma card_eq_mul_of_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B)
    (g : B →+ C) (hf : Injective f) (h_exact : Exact f g) (W : AddSubgroup B) :
    Nat.card W = Nat.card (comap f W) * Nat.card (map g W) := by sorry

lemma IsShortExact.card_eq_card_mul_card {ι : M.Hom N} (h : M.IsShortExact ι π) :
    Nat.card N = Nat.card M * Nat.card P := by sorry

private lemma mem_Z1_of_injective_of_comp_mem_Z1 (hι : Injective ι) (f : Γ → M)
    (hf : ⇑ι ∘ f ∈ New.Z1 N.ρ) : f ∈ New.Z1 M.ρ := by sorry

lemma Hom.card_eq_card_comap_mul_card_map (hι : Injective ι) (h_exact : Exact ι π)
    (W : AddSubgroup (New.Z1 N.ρ)) :
    Nat.card W = Nat.card (comap ι.mapZ1 W) * Nat.card (map π.mapZ1 W) := by sorry

end New.DiscreteModule

end CocycleCounts

end
