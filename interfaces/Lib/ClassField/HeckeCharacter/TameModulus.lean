import Lib.ClassField.HeckeCharacter.SplittingCharacters
import Lib.SiegelWeil.SingularForms.CentreCoefficients
import Lib.Weil.DualPair.KernelDecay
import Lib.Weil.DualPair.KernelLaws

noncomputable section

namespace New.AutChar.HasWeight

open Matrix Prod IsIntMatrix

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {s : n → ℤˣ}

lemma apply_det_eq_prod (h : μ.HasWeight e ψ) {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
    (hw : w.Injective) (hψ : ∀ u : FinPlace E, u ∉ Set.range w → ψ u = 1) (k : stdLevel E n) :
    μ.val (detFin s k.val) = ∏ i : ι, ψ (w i) (stdLevel.reduceAt (w i) k).val.det := by sorry

lemma apply_det_eq_one (h : μ.HasWeight e 1) {k : Gf E n} (hk : k ∈ stdLevel E n) :
    μ.val (detFin s k) = 1 := by sorry

lemma apply_det_eq_one_of_supportedOn (h : μ.HasWeight e ψ) {A : Set (FinPlace E)}
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) {k : Gf E n} (hk : k ∈ stdLevel E n ⊓ Gf.supportedOn n A) :
    μ.val (detFin s k) = 1 := by sorry

end New.AutChar.HasWeight

namespace New.Exchange

open Matrix Fintype WeilData Gf Finset

variable {E : Type} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {P : Finset (FinPlace E)} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}

@[simp]
lemma upsilonU1_detFin_eq_one_of_mem_stdLevel [WeilData E] (hk : k ∈ stdLevel E n) :
    upsilonU1.val (detFin s k) = 1 := by sorry

omit [DecidableEq n] in

lemma spaceChar_rankTwist [WeilData E] {ν : AutChar E} (hn : 2 ∣ card n) :
    (rankTwist ν n).spaceChar (card n) = ν.baseChange := by sorry

lemma atPlaces_eq_one_of_mem_trivialOn (hk : k ∈ Gf.trivialOn n P) : atPlaces P k = 1 := by sorry

@[simp]
lemma localChar_det (ξ : HeckeChar E) (k : ℤ) (g : Gf E n) :
    localChar P ξ k (atPlaces P g).val.det =
      ξ.val (detOn P g.val) * √(ideleAbs (detOn P g.val)) ^ k := by sorry

lemma SplitTameChar.exists_atPlaces_eq (g : GL n (LocProd 𝔠.ramifiedPlaces)) :
    ∃ k ∈ supportedOn n 𝔠.ramifiedPlaces, atPlaces 𝔠.ramifiedPlaces k = g := by sorry

lemma SplitTameChar.character_detFin_eq_of_mem_stdLevel (hk : k ∈ stdLevel E n) :
    𝔠.character.val (detFin s k) = 𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k).val.det := by sorry

end New.Exchange

namespace New

open Ideal MulChar NumberField stdLevel Rows Set Modulus Function AutChar Finset Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

lemma Rows.exists_reductionGL_eq :
    ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n 𝔪.places ∧ 𝔪.reductionGL k = g := by sorry

def Rows.liftMod : stdLevel E n := (exists_reductionGL_eq g).choose

@[simp]
lemma Rows.reductionGL_liftMod : 𝔪.reductionGL (liftMod g) = g := by sorry

@[simp]
lemma Rows.reductionGL_surjective : Surjective (𝔪.reductionGL (n := n)) := by sorry

abbrev Modulus.levelOfSubgroup (𝔪 : Modulus E) (H : Subgroup (GL n 𝔪.ResidueRing)) :
    Subgroup (Gf E n) :=
  (Subgroup.comap (reductionGL 𝔪) H).map (stdLevel E n).subtype

lemma Modulus.principalLevel_le_levelOfSubgroup (ha : a ∈ 𝔪.ideal) :
    principalLevel n a ≤ 𝔪.levelOfSubgroup H := by sorry

instance : IsLevel (𝔪.levelOfSubgroup H) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.ClassField.HeckeCharacter.TameModulus.1661588685._hygCtx._hyg.4", "inst._@.Lib.ClassField.HeckeCharacter.TameModulus.1661588685._hygCtx._hyg.7", "inst._@.Lib.ClassField.HeckeCharacter.TameModulus.1661588685._hygCtx._hyg.10", "inst._@.Lib.ClassField.HeckeCharacter.TameModulus.1661588685._hygCtx._hyg.13", "inst._@.Lib.ClassField.HeckeCharacter.TameModulus.1661588685._hygCtx._hyg.16", "𝔪", "H"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma Modulus.stdLevelIndex_levelOfSubgroup : stdLevelIndex (𝔪.levelOfSubgroup H) = H.index := by sorry

lemma Modulus.mem_principalLevel_iff (h𝔪 : 𝔪.ideal = span {a}) (k : stdLevel E n) :
    k.val ∈ principalLevel n a ↔ 𝔪.reductionGL k = 1 := by sorry

@[simps -isSimp]
def Modulus.charOfTamePart (𝔪 : Modulus E) (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    MulChar 𝔪.ResidueRing ℂ :=
  MulChar.mk
    { toFun x := ∏ᶠ w : places 𝔪, ψ w (modulusResidue 𝔪 w.2 x)
      map_one' := by simp
      map_mul' := by simp [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib] }
    (by

      rintro ⟨x⟩ hx
      obtain ⟨M, hM_max, hM⟩ := exists_max_ideal_of_mem_nonunits hx
      let w : places 𝔪 := ⟨⟨M.under _, inferInstance, NeZero.out⟩, le_comap_of_map_le (by simp)⟩
      refine finprod_eq_zero _ w ?_ (toFinite _)

      show ψ w.val (algebraMap (𝓞 E) (ResField w.val) x) = 0
      rw [algebraMap_ResField_eq_zero.mpr hM, MulChar.map_zero])

def Exchange.IsTameFor {E : Type} [Field E] [CMType E] (𝔪 : Modulus E) (ν : AutChar E)
    (e : InfinitePlace E → ℤ) (χ : MulChar 𝔪.ResidueRing ℂ) : Prop :=
  Nonempty 𝔪.places ∧ ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ,
    ν.HasWeight e ψ ∧ (∀ w : FinPlace E, ψ w ≠ 1 ↔ w ∈ 𝔪.places) ∧ χ = 𝔪.charOfTamePart ψ

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {𝔪 : Modulus E} {a : 𝓞 E}
  {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ} {s : n → ℤˣ}

lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hν : HasWeight ν e ψ) (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (k : stdLevel E n) :
    ν.val (detFin s k.val) = 𝔪.charOfTamePart ψ (𝔪.reductionGL k).val.det := by sorry

namespace Exchange.IsTameFor

lemma inv (h : IsTameFor 𝔪 ν e χ) : IsTameFor 𝔪 ν⁻¹ (-e) χ⁻¹ := by sorry

lemma mul (h : IsTameFor 𝔪 ν e χ) {μ : AutChar E} {d : InfinitePlace E → ℤ}
    (hμ : μ.HasWeight d 1) : IsTameFor 𝔪 (ν * μ) (e + d) χ := by sorry

lemma apply_det (h : IsTameFor 𝔪 ν e χ) (k : stdLevel E n) :
    ν.val (detFin s k.val) = χ (𝔪.reductionGL k).val.det := by sorry

end Exchange.IsTameFor

end New

namespace New.Exchange

open Finset SemilocalField

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

lemma SplitTameChar.invOnUnits_mul_finPart_div_star_eq_one {u : (𝔸f E)ˣ}
    (hu : u ∈ idelesUnitOff ∅) :
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) * 𝔠.character.baseChange.finPart u /
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u)) = 1 := by sorry

lemma exists_idele_star_eq_uniformizer :
    ∃ c : (𝔸f E)ˣ, (∀ v : FinPlace E, star v ∉ 𝔠.ramifiedPlaces → c.val v = 1) ∧
      evalPlaces 𝔠.ramifiedPlaces (star c.val) = (ϖ : (LocProd 𝔠.ramifiedPlaces)ˣ).val ∧
      finIdeleAbs c⁻¹ = ∏ i : 𝔠.ramifiedPlaces, ↑i.val.q := by sorry

end New.Exchange

end
