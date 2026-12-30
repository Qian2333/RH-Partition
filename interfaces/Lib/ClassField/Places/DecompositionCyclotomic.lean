import Lib.ClassField.Places.ProfiniteGalois
import Lib.General.Topology

noncomputable section

section DecompositionInertia

open MulSemiringAction Set

namespace New

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {σ : Γ}
  {K : Type*} [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω]

include K

instance isClosed_decompGroup : IsClosed (decompGroup Γ A : Set Γ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "Ω", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.4", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.7", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.10", "A", "K", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.18", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.21", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.25", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.3554694203._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma decompGroup.val_smul (hσ : σ ∈ decompGroup Γ A) (x : Ω) :
    A.valuation (σ • x) = A.valuation x := by sorry

instance isClosed_inertiaGroup : IsClosed (inertiaGroup Γ A : Set Γ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "Ω", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.4", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.7", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.10", "A", "K", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.18", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.21", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.25", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.808084880._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end DecompositionInertia

namespace New

open Function NeZero ZMod HasEnoughRootsOfUnity PadicInt Units rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

section

lemma eq_of_pow_eq_one_of_val_sub_lt {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_val_lt : A.valuation (x - y) < A.valuation N) : x = y := by sorry

lemma eq_of_val_sub_lt_one (hN : A N = 1) {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_lt : A (x - y) < 1) : x = y := by sorry

end

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

lemma smul_eq_pow_cyclotomicCharMod (g : Γ) (hζ : ζ ^ N = 1) :
    g • ζ = ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val := by sorry

lemma cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ N) (hg : g • ζ = ζ ^ a) :
    (cyclotomicCharMod Ω N g).val = a := by sorry

lemma cyclotomicCharMod_eq_iff :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a := by sorry

lemma cyclotomicCharMod_eq_of_dvd (h_dvd : M ∣ N) (h_val : (cyclotomicCharMod Ω N g).val = a) :
    (cyclotomicCharMod Ω M g).val = a := by sorry

lemma cyclotomicCharMod_eq_one_of_dvd (h_dvd : M ∣ N) (h_one : cyclotomicCharMod Ω N g = 1) :
    cyclotomicCharMod Ω M g = 1 := by sorry

lemma cyclotomicCharMod_eq_iff_unitsRep :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ⦃u : DiscreteUnits Ω⦄,
      N • u = 0 → unitsRep g u = a • u := by sorry

lemma cyclotomicCharMod_eq_one_iff :
    cyclotomicCharMod Ω N g = 1 ↔ ∀ y : DiscreteUnits Ω, N • y = 0 → unitsRep g y = y := by sorry

section

include h_frob hN

lemma IsFrob.cyclotomicCharMod_eq : (cyclotomicCharMod Ω N σ).val = q := by sorry

lemma IsFrob.mem_ker_cyclotomicCharMod_iff :
    σ ∈ (New.cyclotomicCharMod Ω N).ker ↔ q ≡ 1 [MOD N] := by sorry

end

lemma cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hN : A N = 1) :
    cyclotomicCharMod Ω N σ = 1 := by sorry

lemma zmod_eq_natCast_val {g : ZMod N} : g = g.val := by sorry

lemma map_cyclotomicCharMod_mul (μ : ZMod N →+ DiscreteUnits Ω) (g : Γ) (a : ZMod N) :
    μ ((cyclotomicCharMod Ω N g).val * a) = unitsRep g (μ a) := by sorry

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

lemma cyclotomicCharMod_prime_pow_eq (r : ℕ) :
    cyclotomicCharMod (Γ := Γ) Ω (l ^ r) =
      (map (toZModPow r).toMonoidHom).comp (cyclotomicChar Ω l) := by sorry

lemma pow_dvd_cyclotomicChar_sub_iff (r : ℕ) :
    l.cast ^ r ∣ (cyclotomicChar Ω l σ).val - q ↔ (cyclotomicCharMod Ω (l ^ r) σ).val = q := by sorry

lemma map_cyclotomicChar_smul {A B : Type*} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by sorry

variable (l)

lemma IsFrob.cyclotomicChar_eq (h_frob : IsFrob A q σ) (hl : A l = 1) :
    (cyclotomicChar Ω l σ).val = q := by sorry

lemma cyclotomicChar_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hl : A l = 1) :
    cyclotomicChar Ω l σ = 1 := by sorry

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

lemma cyclotomicCharMod_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicCharMod Ω N g = cyclotomicCharMod Ω' N g' := by sorry

lemma cyclotomicChar_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicChar Ω l g = cyclotomicChar Ω' l g' := by sorry

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

include G in
omit [IsAlgClosed Ω] [CharZero Ω] in

lemma continuous_cyclotomicChar : Continuous (cyclotomicChar (Γ := Γ) Ω l) := by sorry

open IntermediateField Subgroup MonoidHom IsCyclotomicExtension

instance isOpen_ker_cyclotomicCharMod : Fact (cyclotomicCharMod (Γ := Γ) Ω N).ker.IsOpen := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "Ω", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.4", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.7", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.10", "N", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.36", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.39", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.42", "K", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.64", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.67", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.1385608576._hygCtx._hyg.95", "G"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (Ω N)

def rootPowHom :
    {f : ZMod N →+ DiscreteUnits Ω //
      Injective f ∧ ∀ y : DiscreteUnits Ω, y ∈ f.range ↔ N • y = 0} :=
  have hζ : IsPrimitiveRoot (IsUnit.unit _) N := (prim (M := Ω)).choose_spec.isUnit_unit out
  ⟨ZMod.lift N ⟨zmultiplesHom (DiscreteUnits Ω) (IsUnit.unit _), hζ.zpow_eq_one⟩,
    Subtype.val_injective.comp hζ.zmodEquivZPowers.injective,

    by simpa [intCast_surjective.exists, SetLike.ext_iff] using! hζ.zpowers_eq⟩

lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).val 1).toMul N := by sorry

abbrev cycloGalGroup : Subgroup Gal(New.Ω/ℚ) := (cyclotomicCharMod New.Ω N).ker

abbrev cycloField : IntermediateField ℚ New.Ω := fixedFieldOf (cycloGalGroup N)

instance : IsCyclotomicExtension {N} ℚ (cycloField N) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["N", "inst._@.Lib.ClassField.Places.DecompositionCyclotomic.4232612854._hygCtx._hyg.42"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma cyclotomicCharMod_surjective :
    Surjective (cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N) := by sorry

end New

end
