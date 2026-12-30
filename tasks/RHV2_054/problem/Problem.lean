import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Lib.General.Topology

noncomputable section

section RatModInt

open Nat Function QuotientAddGroup AddCircle CharacterModule ZMod NeZero AddMonoidHom AddMonoid

variable {n : ℕ}
  {G H A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

lemma Continuous.of_isOpen_ker (f : G →* H) (h_open : f.ker.IsOpen) : Continuous f := by sorry

namespace New.QZ

lemma isAddTorsion : IsAddTorsion QZ := by sorry

lemma addOrderOf_mk_inv (hn : 0 < n) : addOrderOf (mk (n : ℚ)⁻¹) = n := by sorry

lemma mk_surjective : Surjective mk := by sorry

lemma mk_eq_zero_iff {x : ℚ} : mk x = 0 ↔ ∃ k : ℤ, x = k := by sorry

def expUnit : Multiplicative QZ →* ℂˣ :=
  Circle.toUnits.comp
    (toCircle_addChar.compAddMonoidHom
      (map (AddSubgroup.zmultiples 1) (AddSubgroup.zmultiples 1) (Rat.castHom ℝ)
        (by simp))).toMonoidHom

lemma coe_expUnit_ofAdd_mk (x : ℚ) :
    (expUnit (.ofAdd (mk x)) : ℂ) = Complex.exp (x * (2 * Real.pi * Complex.I)) := by sorry

lemma expUnit_eq_one_iff {a : Multiplicative QZ} : expUnit a = 1 ↔ a = 1 := by sorry

lemma exists_extend [DivisibleBy W ℤ] (f : A →+ B) (u : A →+ W) (h_ker : f.ker ≤ u.ker) :
    ∃ v : B →+ W, ∀ a : A, v (f a) = u a := by sorry

lemma eq_zero_of_forall_hom_eq_zero {a : A} (h_eval : ∀ u : A →+ QZ, u a = 0) : a = 0 := by sorry

def ofZMod (n : ℕ) [NeZero n] : ZMod n →+ QZ :=
  ZMod.lift n ⟨zmultiplesHom QZ (mk (n : ℚ)⁻¹), int.divByNat_self n⟩

variable [NeZero n]

lemma ofZMod_apply (b : ZMod n) : ofZMod n b = mk (b.val / n) := by sorry

@[simp]
lemma ofZMod_injective : Injective (ofZMod n) := by sorry

lemma exists_ofZMod {a : QZ} (ha : n • a = 0) : ∃ b : ZMod n, ofZMod n b = a := by sorry

lemma bijective_ofZMod_comp (h_exp : ∀ a : A, n • a = 0) :
    Bijective ((ofZMod n).comp (M := A)) := by sorry

end QZ

variable (A) [Finite A]

@[simp]
lemma card_hom_QZ : Nat.card (A →+ QZ) = Nat.card A := by sorry

instance : Finite (A →+ QZ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.General.Groups.ProfiniteCharacters.862052500._hygCtx._hyg.28", "inst._@.Lib.General.Groups.ProfiniteCharacters.862052500._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end RatModInt

namespace New

open Nat Subgroup Fact QuotientGroup MonoidHom QZ DFunLike

variable {G C : Type*} [Group G] [CommGroup C] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

noncomputable abbrev ofZModCocycle (n : ℕ) [NeZero n] :
    Z1 (Representation.trivial ℤ G (ZMod n)) →+ QZChar G :=
  pairMapZ1 (ContinuousMonoidHom.id G) (ofZMod n).toIntLinearMap

omit [IsTopologicalGroup G] in
lemma continuous_val (χ : QZChar G) : Continuous χ.val := by sorry

instance (χ : QZChar G) : Fact (toHom χ).ker.IsOpen := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.General.Groups.ProfiniteCharacters.1481180726._hygCtx._hyg.4", "inst._@.Lib.General.Groups.ProfiniteCharacters.1481180726._hygCtx._hyg.10", "χ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
theorem abelianLift_mk (χ : QZChar G) (g : G) :
    abelianLift χ g = Multiplicative.ofAdd (χ.val g) := by sorry

@[fun_prop]
lemma continuous_abelianLift (χ : QZChar G) : Continuous (abelianLift χ) := by sorry

omit [IsTopologicalGroup G] in

lemma isOpen_ker (χ : QZChar G) : (ker χ).IsOpen := by sorry

omit [IsTopologicalGroup G] in

lemma exists_apply_ne_zero_of_notMem_ker [NonarchimedeanGroup G] (f : G →* C) (σ : G)
    (hf : IsClosed (f.ker : Set G)) (hσ : σ ∉ f.ker) :
    ∃ χ : QZChar G, (∀ g ∈ f.ker, χ.val g = 0) ∧ χ.val σ ≠ 0 := by sorry

variable [CompactSpace G]

lemma isOfFinAddOrder_of_compactSpace (χ : QZChar G) : IsOfFinAddOrder χ := by sorry

lemma exists_eval_eq_on_finset (t : QZChar G →+ QZ) (S : Finset (QZChar G)) :
    ∃ g : G, ∀ χ ∈ S, χ.val g = t χ := by sorry

lemma exists_eval_eq (t : QZChar G →+ QZ) : ∃ g : G, ∀ χ : QZChar G, χ.val g = t χ := by sorry

variable [TotallyDisconnectedSpace G]

instance : NonarchimedeanGroup G := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.General.Groups.ProfiniteCharacters.1857121174._hygCtx._hyg.4", "inst._@.Lib.General.Groups.ProfiniteCharacters.1857121174._hygCtx._hyg.10", "inst._@.Lib.General.Groups.ProfiniteCharacters.1857121174._hygCtx._hyg.13", "inst._@.Lib.General.Groups.ProfiniteCharacters.1857121174._hygCtx._hyg.16", "inst._@.Lib.General.Groups.ProfiniteCharacters.1857121174._hygCtx._hyg.19"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma mem_of_forall_abelianLift {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed H.carrier) (σ : TopologicalAbelianization G)
    (hσ : ∀ χ : QZChar G, (∀ g ∈ H, abelianLift χ g = 1) → abelianLift χ σ = 1) :
    σ ∈ H := by sorry

@[ext]
lemma abelianization_ext {g g' : TopologicalAbelianization G}
    (h_lift : ∀ χ : QZChar G, abelianLift χ g = abelianLift χ g') :
    g = g' := by sorry

lemma exists_hom_abelianLift_eq {X : Type*} [Group X] (s : Additive X →+ QZChar G →+ QZ) :
    ∃ f : X →* TopologicalAbelianization G, ∀ (χ : QZChar G) (x : X),
      abelianLift χ (f x) = Multiplicative.ofAdd (s (Additive.ofMul x) χ) := by sorry

lemma continuous_iff_forall_isOpen_ker_comp [TopologicalSpace C] [IsTopologicalGroup C]
    {f : C →* TopologicalAbelianization G} :
    Continuous f ↔ ∀ χ : QZChar G, ((abelianLift χ).comp f).ker.IsOpen := by sorry

end QZChar

end New

section ExtendCharacter

open QuotientGroup

lemma New.exists_monoidHom_extend {A G C : Type*} [CommGroup A] [CommGroup G] [CommGroup C]
    [d : DivisibleBy (Additive C) ℤ] (f : A →* G) (θ : A →* C) (H : Subgroup G)
    (h_triv : ∀ a : A, f a ∈ H → θ a = 1) :
    ∃ χ : G →* C, H ≤ χ.ker ∧ ∀ a : A, χ (f a) = θ a := by sorry

end ExtendCharacter

end
