import Lib.ClassField.Places.DecompositionCompletion
import Lib.PadicHodge.PeriodRings.DeRhamPeriods

noncomputable section

namespace New.Period

section Defs

open TensorProduct Module DistribSMul RingHomClass

class OverGp (Γ : Type*) (p : outParam ℕ) [Fact p.Prime] [Group Γ] where

  toGp : Γ →* Gp p

  isOpen_range : Fact (IsOpen (SetLike.coe toGp.range))

class GroupOverGp (p : outParam ℕ) [Fact p.Prime] where

  G : Type

  [group : Group G]

  [overGp : OverGp G p]

attribute [instance] OverGp.isOpen_range
attribute [instance_reducible, instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

instance : CoeSort (GroupOverGp p) Type := ⟨(·.G)⟩

def tensorAction {M : Type*} [Monoid M] [MulSemiringAction M B] [SMulCommClass M ℤ_[p] B] (m : M)
    (f : End R T) : End ℤ_[p] (B ⊗[ℤ_[p]] T) :=
  map (toLinearMap ℤ_[p] B m) f

def fixedPeriods [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] (F : Filter Γ) :
    Set (B ⊗[ℤ_[p]] T) :=
  {x : B ⊗[ℤ_[p]] T | ∀ᶠ g : Γ in F, tensorAction B (toGp g) (ρ g) x = x}

def IsAdmissible (F : Filter Γ) : Prop := Submodule.span Bmax (fixedPeriods ρ Bmax F) = ⊤

abbrev IsCrystalline : Prop := IsAdmissible ρ ⊤

def crysCocycles : Submodule R (Γ → T) where
  carrier := {c : Γ → T |
    ∃ y : Bmax ⊗[ℤ_[p]] T, ∀ g : Γ, 1 ⊗ₜ c g = tensorAction Bmax (toGp g) (ρ g) y - y}
  add_mem' := by
    rintro c d ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y + z, fun g ↦ ?_⟩
    rw [Pi.add_apply, tmul_add, hy, hz, map_add, sub_add_sub_comm]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a c ⟨y, hy⟩

    let A : End ℤ_[p] (Bmax ⊗[ℤ_[p]] T) := map 1 (a • LinearMap.id)
    refine ⟨A y, fun g ↦ ?_⟩
    have h_comm :
        A (tensorAction Bmax (toGp g) (ρ g) y) = tensorAction Bmax (toGp g) (ρ g) (A y) := by
      simp [A, tensorAction, map_map, LinearMap.comp]
    have h_tmul : A (1 ⊗ₜ c g) = 1 ⊗ₜ (a • c) g := by simp [A]
    rw [← h_tmul, hy, map_sub, h_comm]

def IsWeilPair (s : Gp p) (m : ℕ) : Prop := IsFrob (intQpBar p) (p ^ m) s⁻¹

lemma isWeilPair_zero_iff {s : Gp p} : IsWeilPair s 0 ↔ s ∈ inertiaGroup (Gp p) (intQpBar p) := by sorry

abbrev χ : Γ →* ℤ_[p]ˣ := cyclotomicGp.comp 𝒥.toGp

variable (Γ) in

def nearOne : Filter Γ := (nhds 1).comap 𝒥.toGp

variable (Γ) in

lemma eventually_nearOne_apply_eq (c : PadicAlgCl p) : ∀ᶠ g : Γ in nearOne Γ, toGp g c = c := by sorry

abbrev Dpcris : Set (Bmax ⊗[ℤ_[p]] T) := fixedPeriods ρ Bmax (nearOne Γ)

abbrev IsPotentiallyCrystalline : Prop := IsAdmissible ρ (nearOne Γ)

def _root_.New.HasHodgeTateWeight (y : ℂ_[p] ⊗[ℤ_[p]] T) : Prop :=
  ∀ g : Γ,
    tensorAction ℂ_[p] (toGp g) (ρ g) y = ((cyclotomicGp (toGp g) ^ (-u) : ℤ_[p]ˣ) : ℤ_[p]) • y

abbrev matrixRep {n : Type _} [Fintype n] [DecidableEq n] (r : Γ →* GL n R) :
    Representation R Γ (n → R) :=
  actionRep R (n → R) ((Units.coeHom (Matrix n n R)).comp r)

end Defs

section Frobenius

open TensorProduct Module DistribSMul RingHomClass

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ)

def hodgeTateMaps : Submodule (PadicAlgCl p) (T →ₛₗ[toRingHom γ] ℂ_[p]) where
  carrier := {f : T →ₛₗ[toRingHom γ] ℂ_[p] |
    ∀ x : T, ∀ᶠ g : Γ in nearOne Γ, f (ρ g x) = ((χ g ^ (-u) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • f x}
  add_mem' hf hf' x := by
    filter_upwards [hf x, hf' x] with g hg hg'
    simp [hg, hg']
  zero_mem' := by simp
  smul_mem' c f hf x := by

    filter_upwards [hf x, eventually_nearOne_apply_eq Γ c] with g hg h_fix
    simp [hg, h_fix, Algebra.smul_def c, ← PadicComplex.coe_eq, smul_coe_Cp]

def jump : ℕ := finrank (PadicAlgCl p) (hodgeTateMaps ρ γ u)

def HasJumps (J : Multiset ℤ) : Prop := ∀ u : ℤ, jump ρ γ u = Multiset.count u J

def linearFrob (s : Γ) (m : ℕ) : End Bmax (Bmax ⊗[ℤ_[p]] T) :=
  Classical.epsilon fun β : End Bmax (Bmax ⊗[ℤ_[p]] T) ↦ ∀ d ∈ Dpcris ρ,
    β d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d

lemma linearFrob_eq_tensorAction_of_exists (s : Γ) (m : ℕ)
    (h_exists : ∃ β : End Bmax (Bmax ⊗[ℤ_[p]] T), ∀ d ∈ Dpcris ρ,
      β d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d) :
    ∀ d ∈ Dpcris ρ, linearFrob ρ s m d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d := by sorry

lemma IsPotentiallyCrystalline.linearFrob_eq {ρ : Representation R Γ T}
    (h_potCrys : IsPotentiallyCrystalline ρ) {s : Γ} {m : ℕ} {β : End Bmax (Bmax ⊗[ℤ_[p]] T)}
    (hβ : ∀ d ∈ Dpcris ρ, β d = tensorAction Bmax (⟨.ofAdd m, toGp s⟩ : FrobGal) (ρ s) d) :
    linearFrob ρ s m = β := by sorry

variable (R T) in

def coeffEnd : R →+* End Bmax (Bmax ⊗[ℤ_[p]] T) :=
  toRingHom ((End.baseChangeHom ℤ_[p] Bmax T).comp (Algebra.lsmul (A := R) ℤ_[p] ℤ_[p] T))

def IsKilledBy (s : Γ) (m : ℕ) (P : Polynomial R) : Prop :=
  IsPotentiallyCrystalline ρ ∧ Polynomial.eval₂ (coeffEnd R T) (linearFrob ρ s m) P = 0

lemma isKilledBy_iff {ρ : Representation R Γ T} {s : Γ} {m : ℕ} {P : Polynomial R} :
    IsKilledBy ρ s m P ↔
      IsPotentiallyCrystalline ρ ∧ Polynomial.eval₂ (coeffEnd R T) (linearFrob ρ s m) P = 0 := by sorry

lemma IsKilledBy.isPotentiallyCrystalline {ρ : Representation R Γ T} {s : Γ} {m : ℕ}
    {P : Polynomial R} (h_killed : IsKilledBy ρ s m P) : IsPotentiallyCrystalline ρ := by sorry

lemma IsKilledBy.eval₂_eq_zero {ρ : Representation R Γ T} {s : Γ} {m : ℕ} {P : Polynomial R}
    (h_killed : IsKilledBy ρ s m P) : Polynomial.eval₂ (coeffEnd R T) (linearFrob ρ s m) P = 0 := by sorry

end Frobenius

section NearOne

open Module Filter Topology nonZeroDivisors AlgHom

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

instance flat_padicInt_of_algebra_padic {B : Type*} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
    [IsScalarTower ℤ_[p] ℚ_[p] B] : Flat ℤ_[p] B := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.Basic.460801610._hygCtx._hyg.5", "B", "inst._@.Lib.PadicHodge.Crystalline.Basic.460801610._hygCtx._hyg.16", "inst._@.Lib.PadicHodge.Crystalline.Basic.460801610._hygCtx._hyg.19", "inst._@.Lib.PadicHodge.Crystalline.Basic.460801610._hygCtx._hyg.26", "inst._@.Lib.PadicHodge.Crystalline.Basic.460801610._hygCtx._hyg.33"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma nearOne_eq_nhds_one [TopologicalSpace Γ] (hj : IsOpenEmbedding 𝒥.toGp) :
    nearOne Γ = 𝓝 1 := by sorry

variable (Γ) in

noncomputable abbrev localFieldOf : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  fixedFieldOf 𝒥.toGp.range

lemma mem_localFieldOf {x : PadicAlgCl p} : x ∈ localFieldOf Γ ↔ ∀ g : Γ, 𝒥.toGp g x = x := by sorry

lemma exists_gp_eq_algHom (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ s : Gp p, ∀ x : PadicAlgCl p, γ x = s x := by sorry

variable (Γ) in

lemma nhds_one_le_map_nearOne : 𝓝 1 ≤ map toGp (nearOne Γ) := by sorry

end NearOne

end New.Period

namespace New.Lift

open Period TensorProduct LinearMap

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

open scoped Classical in

noncomputable instance : LinearOrder (Ideal OFlat) := by infer_instance

noncomputable def baseChangePairing : A ⊗[ℤ_[p]] T →ₗ[A] A ⊗[ℤ_[p]] T' →ₗ[A] A ⊗[ℤ_[p]] T'' :=
  (baseChangeHom ℤ_[p] A T' T'' ∘ₗ b).liftBaseChange A

lemma baseChangePairing_map_of_map_mul {ψ : A →ₗ[ℤ_[p]] A'} {f : T →ₗ[ℤ_[p]] T}
    {f' : T' →ₗ[ℤ_[p]] T'} {f'' : T'' →ₗ[ℤ_[p]] T''}
    (h_equiv : ∀ (t : T) (t' : T'), b (f t) (f' t') = f'' (b t t'))
    (hψ_mul : ∀ a a' : A, ψ (a * a') = ψ a * ψ a') (x : A ⊗[ℤ_[p]] T) (y : A ⊗[ℤ_[p]] T') :
    baseChangePairing b (map ψ f x) (map ψ f' y) = map ψ f'' (baseChangePairing b x y) := by sorry

lemma baseChangePairing_map {ψ : A →ₗ[ℤ_[p]] A'} {f : T →ₗ[ℤ_[p]] T} {f' : T' →ₗ[ℤ_[p]] T'}
    {f'' : T'' →ₗ[ℤ_[p]] T''} (h_equiv : ∀ (t : T) (t' : T'), b (f t) (f' t') = f'' (b t t'))
    (x : A ⊗[ℤ_[p]] T) (y : A ⊗[ℤ_[p]] T')
    (hψ_mul : ∀ a a' : A, ψ (a * a') = ψ a * ψ a' := by simp) :
    baseChangePairing b (map ψ f x) (map ψ f' y) = map ψ f'' (baseChangePairing b x y) := by sorry

end New.Lift

namespace New.Period

section Admissible

open TensorProduct Filter Submodule Module Function Set Multiplicative AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

variable (ρ) in

noncomputable abbrev overZp : Representation ℤ_[p] Γ T := actionRep ℤ_[p] T ρ

instance : IsTorsionFree Bmax (Bmax ⊗[ℤ_[p]] T) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.Basic.3144832277._hygCtx._hyg.5", "T", "inst._@.Lib.PadicHodge.Crystalline.Basic.3144832277._hygCtx._hyg.19", "inst._@.Lib.PadicHodge.Crystalline.Basic.3144832277._hygCtx._hyg.33"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (B B' f) in

noncomputable def periodTensorMap : B ⊗[ℤ_[p]] T →ₗ[B] B' ⊗[ℤ_[p]] T' :=
  AlgebraTensorModule.map (Algebra.linearMap B B') f

lemma baseChange_eq_periodTensorMap : f.baseChange B = periodTensorMap B B f := by sorry

lemma tensorAction_smul (b : B) (x : B ⊗[ℤ_[p]] T) :
    tensorAction B m g (b • x) = (m • b) • tensorAction B m g x := by sorry

lemma tensorAction_periodTensorMap {g : End R T} {g' : End R' T'}
    (hf : ∀ x : T, f (g x) = g' (f x)) (m : M) (x : B ⊗[ℤ_[p]] T) :
    tensorAction B' m g' (periodTensorMap B B' f x) =
      periodTensorMap B B' f (tensorAction B m g x) := by sorry

lemma tensorAction_tensorAction (x : B ⊗[ℤ_[p]] T) :
    tensorAction B m g (tensorAction B n k x) = tensorAction B (m * n) (g * k) x := by sorry

lemma mem_fixedPeriods_iff [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B]
    {x : B ⊗[ℤ_[p]] T} :
    x ∈ fixedPeriods ρ B F ↔ ∀ᶠ g : Γ in F, tensorAction B (toGp g) (ρ g) x = x := by sorry

lemma isAdmissible_of_one_tmul_mem_span
    (h_mem : ∀ x : T, (1 : Bmax) ⊗ₜ[ℤ_[p]] x ∈ span Bmax (fixedPeriods ρ Bmax F)) :
    IsAdmissible ρ F := by sorry

lemma fixedPeriods.periodTensorMap_mem (hf : ∀ᶠ g : Γ in F, ∀ x : T, f (ρ g x) = ρ' g (f x))
    [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B]
    [Algebra B Bmax] [IsScalarTower ℤ_[p] B Bmax] [SMulDistribClass (Gp p) B Bmax]
    {x : B ⊗[ℤ_[p]] T} (hx : x ∈ fixedPeriods ρ B F) :
    periodTensorMap B Bmax f x ∈ fixedPeriods ρ' Bmax F := by sorry

noncomputable def Bmax.pUnit : Bmaxˣ := (BPlus.isUnit_p.map (algebraMap BPlus Bmax)).unit

lemma Bmax.coe_pUnit : (Bmax.pUnit : Bmax) = p := by sorry

lemma exists_tate_twist_unit (c : ℤ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    ∃ t : Bmaxˣ, ∀ (n : ℕ) (g : Γ) (y : Bmax ⊗[ℤ_[p]] T),
      tensorAction Bmax (ofAdd n, toGp g) (σ g) ((t : Bmax) • y) =
        ((t * Bmax.pUnit ^ (n * -c) : Bmaxˣ) : Bmax) •
          tensorAction Bmax (ofAdd n, toGp g) (ρ g) y := by sorry

private lemma tensorAction_mk_one (g : Gp p) (f : End R T) :
    tensorAction Bmax ((1, g) : FrobGal) f = tensorAction Bmax g f := by sorry

lemma IsAdmissible.tate_twist (h_adm : IsAdmissible ρ F) (c : ℤ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    IsAdmissible σ F := by sorry

lemma IsAdmissible.mono (h_adm : IsAdmissible ρ F) (h_le : F' ≤ F) : IsAdmissible ρ F' := by sorry

lemma IsAdmissible.periodTensorMap_mem_span_fixedPeriods (h_adm : IsAdmissible ρ F)
    {f : T →ₗ[ℤ_[p]] T'} (hf : ∀ᶠ g : Γ in F, ∀ x : T, f (ρ g x) = ρ' g (f x))
    (x : Bmax ⊗[ℤ_[p]] T) :
    periodTensorMap Bmax Bmax f x ∈ span Bmax (fixedPeriods ρ' Bmax F) := by sorry

lemma IsCrystalline.isPotentiallyCrystalline (h_crys : IsCrystalline ρ) :
    IsPotentiallyCrystalline ρ := by sorry

lemma isAdmissible_of_cyclotomicGp_zpow (c : ℤ)
    (h_act : ∀ (g : Γ) (x : T), ρ g x = ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) : IsAdmissible ρ F := by sorry

lemma isAdmissible_comp_iff (h_open : Fact (IsOpen ((𝒥.toGp.comp φ).range : Set (Gp p))))
    {F : Filter Γ'} :
    IsAdmissible (𝒥 := ⟨toGp.comp φ, h_open⟩) (ρ.comp φ) F ↔ IsAdmissible ρ (F.map φ) := by sorry

lemma map_nearOne (h_inj : Injective 𝒥.toGp)
    (h_open : Fact (IsOpen ((𝒥.toGp.comp φ).range : Set (Gp p)))) :
    (nearOne Γ' (𝒥 := ⟨toGp.comp φ, h_open⟩)).map φ = nearOne Γ := by sorry

lemma IsPotentiallyCrystalline.comp {h_open : Fact (IsOpen ((𝒥.toGp.comp φ).range : Set (Gp p)))}
    (h_crys : IsPotentiallyCrystalline ρ) :
    IsPotentiallyCrystalline (𝒥 := ⟨toGp.comp φ, h_open⟩) (ρ.comp φ) := by sorry

end Admissible

section PeriodCoordinates

open Algebra Module Matrix LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ ι B R T : Type _} [Group Γ] [Fintype ι] [DecidableEq ι] [OverGp Γ p] [CommRing B]
  [Algebra ℤ_[p] B] [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [CommRing R]
  [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T) (e : Basis ι ℤ_[p] T)

noncomputable def repMatrix : Γ →* Matrix ι ι ℤ_[p] :=
  (toMatrixAlgEquiv e).toMonoidHom.comp (overZp ρ)

noncomputable def coordAction : Representation ℤ_[p] Γ (ι → B) where
  toFun g := ((repMatrix ρ e g).map (algebraMap ℤ_[p] B)).mulVecLin ∘ₗ
    actionRep ℤ_[p] (ι → B) toGp g
  map_one' := by aesop

  map_mul' := by simp [LinearMap.ext_iff, mul_smul, mulVec_eq_sum, Finset.smul_sum]

lemma equivFun_tensorAction (g : Γ) (y : TensorProduct ℤ_[p] B T) :
    (e.baseChange B).equivFun (tensorAction B (toGp g) (ρ g) y) =
      coordAction ρ e g ((e.baseChange B).equivFun y) := by sorry

end PeriodCoordinates

end New.Period

end
