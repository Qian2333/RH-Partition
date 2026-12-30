import Lib.Adelic.Hecke.ClassSums
import Lib.ClassField.GaloisCohomology.ShapiroCorestriction
import Lib.ClassField.Places.LocalFields

noncomputable section

namespace New.DiscreteUnits

variable {Ω Γ K : Type*} [Field Ω] (x : DiscreteUnits Ω)
  (a : Ω) [Group Γ] [Field K] [Algebra K Ω] [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω]

@[ext]
lemma ext {x y : DiscreteUnits Ω} (h : x.toMul.val = y.toMul.val) : x = y := by sorry

def ofNeZero (ha : a ≠ 0) : DiscreteUnits Ω := Units.mk0 a ha

@[simp]
theorem val_ofNeZero (ha : a ≠ 0) : ((ofNeZero a ha).toMul : Ω) = a := by sorry

@[simp]
lemma val_unitsRep (g : Γ) : (unitsRep g x).toMul.val = g • x.toMul := by sorry

@[simp]
lemma val_ofBase (a : Additive Kˣ) :
    ((ofBase Γ Ω a : DiscreteUnits Ω).toMul : Ω) = algebraMap K Ω (a.toMul : K) := by sorry

lemma exists_nsmul (x : DiscreteUnits Ω) [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) :
    ∃ y : DiscreteUnits Ω, n • y = x := by sorry

end New.DiscreteUnits

namespace New

open Function AddSubgroup QuotientAddGroup AddMonoidHom DFunLike Nat DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev unitsModule : DiscreteModule ℤ Γ :=
  of (unitsRep (Γ := Γ) (Ω := Ω)) <|

    continuous_prod_of_discrete_right.2 fun x ↦
      ((isLocallyConstant_smul x.1).desc (fun g ↦ unitsRep g x) Units.val
        Units.val_injective).continuous

instance [Finite A] : Finite (A →+ DiscreteUnits Ω) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Ω", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2919101652._hygCtx._hyg.26", "A", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2919101652._hygCtx._hyg.48", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2919101652._hygCtx._hyg.57"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : DivisibleBy (DiscreteUnits Ω) ℤ :=
  @AddGroup.divisibleByIntOfDivisibleByNat _ _
    (divisibleByOfSMulRightSurj _ _ (swap (·.exists_nsmul)))

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

def pairingAnnihilator (L : AddSubgroup A) : AddSubgroup B :=
  (b.comp (AddSubgroup.subtype L)).flip.ker.copy {y : B | ∀ x ∈ L,
    b x y = 0} (by aesop (add simp ext_iff))

lemma index_ker_flip_dvd (e : QZ ≃+ C) (β : A →+ B →+ C) : β.flip.ker.index ∣ β.ker.index := by sorry

lemma card_pairingAnnihilator_mul_card (b : A →+ B →+ C) (e : QZ ≃+ C) (L : AddSubgroup A) :
    Nat.card (pairingAnnihilator b L) * Nat.card L = Nat.card B * Nat.card ↥(b.ker ⊓ L) := by sorry

instance : TopologicalSpace (A →+ B) := ⊥

instance : DiscreteTopology (A →+ B) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "B", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2139606353._hygCtx._hyg.48", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2139606353._hygCtx._hyg.51"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev DiscreteModule.cartierDual [Finite M] : DiscreteModule ℤ Γ :=
  let W : DiscreteModule ℤ Γ := unitsModule Γ
  of (V := M →+ W)

      { toFun g :=
          toIntLinearMap
            (AddMonoidHom.mk'
              (fun f : M →+ W ↦ AddMonoidHom.comp (W.ρ g) (AddMonoidHom.comp f (M.ρ g⁻¹)))
              (by simp [ext_iff]))
        map_one' := by simp [ext_iff]
        map_mul' := by simp [ext_iff] } <| by

    refine .congr ?_ fun _ ↦ leftInverse_invFun coe_injective _
    simp [continuous_prod_of_discrete_right]
    fun_prop

variable (b : M →+ N →+ W)
  (e : ∀ (g : Γ) (x : M.V) (y : N.V), b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

def cupProduct : Z1 M.ρ →+ Z1 N.ρ →+ W.H2 :=
  (AddMonoidHom.mk'
      (fun x : Z1 M.ρ ↦
        AddMonoidHom.mk'
          (fun y : Z1 N.ρ ↦
            (⟨fun p ↦ b (x.1 p.1) (N.ρ p.1 (y.1 p.2)), by
              obtain ⟨hx_cont, hx⟩ := x.2
              obtain ⟨hy_cont, hy⟩ := y.2

              exact ⟨by fun_prop, fun g h k ↦ by simp [hx, hy, ← e]⟩⟩ : Z2 W.ρ))
          (by simp [funext_iff]))
      (by simp [ext_iff, funext_iff])).compr₂ (QuotientAddGroup.mk' _)

abbrev DiscreteModule.evalCup [Finite M] :
    ↥(Z1 M.cartierDual.ρ) →+ ↥(Z1 M.ρ) →+ (unitsModule Γ).H2 :=
  cupProduct (unitsModule Γ) M.cartierDual M (AddMonoidHom.id M.cartierDual.V) (by simp)

lemma cupProduct_flip {R R' S Γ : Type} [CommRing R] [CommRing R'] [CommRing S] [Group Γ]
    [TopologicalSpace Γ] {W : DiscreteModule S Γ} {M : DiscreteModule R Γ}
    {N : DiscreteModule R' Γ} (b : M →+ N →+ W)
    (h_equivariant : ∀ (g : Γ) (m : M.V) (n : N.V), b (M.ρ g m) (N.ρ g n) = W.ρ g (b m n))
    (x : Z1 M.ρ) (y : Z1 N.ρ) :
    cupProduct W N M b.flip (fun (g : Γ) (n : N.V) (m : M.V) ↦ h_equivariant g m n) y x =
      -cupProduct W M N b h_equivariant x y := by sorry

end New

section GaloisDescentSpan

open Submodule Subgroup FixedPoints QuotientGroup Quotient MulDistribMulAction MulAction Pi

lemma New.Period.mem_span_fixed {G Γ A V R : Type*} [Group G] [Group Γ] [Field A]
    [AddCommGroup V] [Module A V] [MulSemiringAction G A] [Semiring R] [Module R V] (j : Γ →* G)
    {U : Subgroup G} [Finite (G ⧸ U)] (τ : Representation R Γ V)
    (h_semilin : ∀ (g : Γ) (a : A) (x : V), τ g (a • x) = (j g • a) • τ g x) {y : V}
    (hy : ∀ g : Γ, j g ∈ U → τ g y = y) (h_fixer : fixingSubgroup G (fixedPoints U A) ≤ U) :
    y ∈ span A {x : V | ∀ g : Γ, τ g x = x} := by sorry

end GaloisDescentSpan

namespace New

open DFunLike Set Submodule DistribSMul Function QZ DiscreteUnits QZChar IntermediateField Period
  DiscreteModule NeZero

variable {Γ K Ω : Type _} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (f : Z1 (unitsRep (Γ := Γ) (Ω := Ω)))

instance isGalois_fixedFieldOf (U : Subgroup Γ) [U.Normal] : IsGalois K (fixedFieldOf U) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "K", "Ω", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.5", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.8", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.11", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.14", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.17", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.21", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.25", "U", "inst._@.Lib.ClassField.GaloisCohomology.KummerCyclicClasses.2988000970._hygCtx._hyg.38"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma mk_eq_neg_cyclicClass_ofZModCocycle {n : ℕ} [NeZero n]
    {w : ↥(unitsRep (Γ := Γ) (Ω := Ω)).invariants} {a : DiscreteUnits Ω} (ha : n • a = ↑w)
    (ξ : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))) (z : Z2 (unitsRep (Γ := Γ) (Ω := Ω)))
    (hz : ∀ g h : Γ, z.val (g, h) = (ξ.val h).val • (unitsRep g a - a)) :
    ⟦z⟧ = -cyclicClass (unitsRep (Γ := Γ) (Ω := Ω)) (ofZModCocycle n ξ) w := by sorry

include K

lemma hilbert90_unitsRep : ∃ m : DiscreteUnits Ω, ∀ g : Γ, f.val g = unitsRep g m - m := by sorry

lemma exists_kummer_cocycle [IsAlgClosed Ω] [CharZero Ω] {n : ℕ} [NeZero n]
    (h_cyc : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (x : (unitsModule Γ).H0) :
    ∃ᵉ (a : (unitsModule Γ).V) (f : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))),
      n • a = x.val ∧
      ∀ b : (unitsModule Γ).V, n • b = x.val → ∀ g : Γ,
        (rootPowHom Ω n).val (f.val g) = unitsRep g b - b := by sorry

end New

section CyclicNorm

namespace New

open QZChar DiscreteUnits DiscreteModule Algebra IsGalois Function Quotient QuotientGroup
  MulSemiringAction

variable {Γ K Ω L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Field L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω]

include K in

lemma IsProGalois.of_fixingSubgroup_eq {U : Subgroup Γ}
    (hU : fixingSubgroup Γ (Set.range (algebraMap L Ω)) = U) [IsClosed (U : Set Γ)] :
    IsProGalois U L Ω := by sorry

open LinearMap Mathlib.Tactic.LinearCombination QZ Submodule Group

attribute [local instance low] Fintype.ofFinite

lemma exists_carry_eq_one_sub_ite {Q : Type*} [Group Q] [Finite Q] [DecidableEq Q]
    (f : Q →* Multiplicative QZ) (hf : Injective f) :
    ∃ γ : Q, ∀ q : Q, carry (f q).toAdd (f γ).toAdd = 1 - if q = 1 then 1 else 0 := by sorry

include K in

private lemma hilbert90_funModule (U : OpenSubgroup Γ)
    (F : Z1 ((unitsModule Γ).funModule U.toSubgroup).ρ) :
    ∃ n : ((unitsModule Γ).funModule U.toSubgroup).V,
      ∀ g : Γ, F.val g = ((unitsModule Γ).funModule U.toSubgroup).ρ g n - n := by sorry

lemma QZChar.exists_eq_cyclicClass_of_resH2_eq_zero (χ : ↥(QZChar Γ)) (x : (unitsModule Γ).H2)
    (hx : (unitsModule Γ).resH2 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) x = 0) :
    ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w)) := by sorry

include K in

lemma QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero (χ : ↥(QZChar Γ))
    (w : (unitsModule Γ).H0) (hw : cyclicClass (unitsModule Γ).ρ χ w = 0) :
    ∃ y : ↥((unitsModule Γ).restrictTo (OpenSubgroup.mk (ker χ) (isOpen_ker χ))).H0,
      corestrictH0 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) y = w.val := by sorry

lemma QZChar.cyclicClass_spec (χ : ↥(QZChar Γ)) :
    let U := OpenSubgroup.mk (ker χ) (isOpen_ker χ)

    (∀ x : (unitsModule Γ).H2,
      (unitsModule Γ).resH2 U x = 0 ↔
        ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w))) ∧

    ∀ w : (unitsModule Γ).H0,
      cyclicClass (unitsModule Γ).ρ χ w = 0 ↔
        ∃ y : ↥((unitsModule Γ).restrictTo U).H0, corestrictH0 U y = w.val := by sorry

variable [IsAlgClosed Ω] [Module.Finite K L] [Algebra.IsSeparable K L]

lemma corestrictH0_ofBase_eq_norm (U : OpenSubgroup Γ) [IsProGalois U.toSubgroup L Ω] (y : Lˣ) :
    (unitsModule Γ).corestrictH0 U (DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul y)) =
      DiscreteUnits.ofBase Γ Ω (Additive.ofMul (y.map (Algebra.norm K))) := by sorry

lemma cyclicClass_eq_zero_iff_norm {χ : QZChar Γ} [J : IsProGalois (ker χ) L Ω] (x : Kˣ) :
    cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x)) = 0 ↔
      ∃ z : Lˣ, z.map (Algebra.norm K) = x := by sorry

end New

end CyclicNorm

end
