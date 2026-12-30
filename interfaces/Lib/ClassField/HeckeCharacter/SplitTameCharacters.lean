import Lib.Adelic.Adeles.SemilocalProducts
import Lib.Weil.DualPair.Defs

noncomputable section

section SplittingCharOnU1

open NumberField Finset Valued Complex OneMemClass

namespace New

variable {E : Type*} [Field E] [CMType E]
  {w : FinPlace E} {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

lemma AutChar.HasWeight.of_weight_eq (h : μ.HasWeight e ψ) {e' : InfinitePlace E → ℤ}
    (he : e = e') : μ.HasWeight e' ψ := by sorry

lemma AutChar.HasWeight.exists_baseChange_finPart_locIdele (hμ : μ.HasWeight e ψ)
    (hψ : ψ (star w) = 1) (x : (LocField w)ˣ) (hx : w.IsSplit → v x.val = 1) :
    ∃ h_int : (divStar (locFullIdele w x) : 𝔸 E).snd ∈ Ô E,
      μ.baseChange.finPart (locIdele w x) =
        ψ w (reduceAt w ⟨(divStar (locFullIdele w x) : 𝔸 E).snd, h_int⟩) := by sorry

lemma AutChar.HasWeight.baseChange_finPart_locIdele (hμ : μ.HasWeight e ψ) (hw : w.IsSplit)
    (hψ : ψ (star w) = 1) {x : (LocField w)ˣ} (hx : v x.val = 1) :
    μ.baseChange.finPart (locIdele w x) = ψ w (IsLocalRing.residue (LocInt w) ⟨x, hx.le⟩) := by sorry

lemma AutChar.HasWeight.baseChange_finPart_locIdele_eq_one (hμ : μ.HasWeight e ψ)
    (hw : star w = w) (hψ : ψ w = 1) (x : (LocField w)ˣ) :
    μ.baseChange.finPart (locIdele w x) = 1 := by sorry

namespace WeilData

variable [WeilData E]

instance upsilonU1_hasWeight : upsilonU1.HasWeight (E := E) 1 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1257063819._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1257063819._hygCtx._hyg.6", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1257063819._hygCtx._hyg.30"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance hasWeight_upsilonU1_zpow (z : ℤ) :
    (upsilonU1 ^ z : AutChar E).HasWeight (fun _ : InfinitePlace E ↦ z) 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.686088320._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.686088320._hygCtx._hyg.6", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.686088320._hygCtx._hyg.30", "z"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance hasWeight_upsilonU1_pow (n : ℕ) :
    (upsilonU1 ^ n : AutChar E).HasWeight (fun _ : InfinitePlace E ↦ (n : ℤ)) 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1988734495._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1988734495._hygCtx._hyg.6", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1988734495._hygCtx._hyg.30", "n"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance _root_.New.AutChar.HasWeight.mul_upsilonU1_pow [h : μ.HasWeight e ψ] (n : ℕ) :
    (μ * upsilonU1 ^ n).HasWeight (fun v : InfinitePlace E ↦ (n : ℤ) + e v) ψ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.3049306256._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.3049306256._hygCtx._hyg.6", "μ", "e", "ψ", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.3049306256._hygCtx._hyg.30", "h", "n"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance _root_.New.AutChar.HasWeight.hasWeight_rankTwist [h : μ.HasWeight e ψ] {n : Type*}
    [Fintype n] :
    (rankTwist μ n).HasWeight (fun v : InfinitePlace E ↦ ((Fintype.card n / 2 : ℕ) : ℤ) + e v) ψ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1823103113._hygCtx._hyg.3", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1823103113._hygCtx._hyg.6", "μ", "e", "ψ", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1823103113._hygCtx._hyg.30", "h", "n", "inst._@.Lib.ClassField.HeckeCharacter.SplitTameCharacters.1823103113._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma baseChange_upsilonU1 : upsilonU1.baseChange = υ (E := E) ^ 2 := by sorry

end WeilData

end New

end SplittingCharOnU1

namespace New.Exchange

open NumberField Pi Space SemilocalField IsLocalRing WithZero MulChar

variable (E : Type) [Field E] [CMType E] [WeilData E]
  {F n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [SemilocalField F]
  (A : Set (FinPlace E)) (π : 𝔸f E →+* F) (S : Space E n s) (T : Space E n' s')
  (P : Finset (FinPlace E))

structure SplitTameChar (e : InfinitePlace E → ℤ) where

  character : AutChar E

  tamePart (w : FinPlace E) : MulChar (ResField w) ℂ

  hasWeight : character.HasWeight e tamePart

  ramifiedPlaces : Finset (FinPlace E)

  nonempty : ramifiedPlaces.Nonempty

  star_notMem : ∀ w ∈ ramifiedPlaces, star w ∉ ramifiedPlaces

  ne_one_iff (w : FinPlace E) : tamePart w ≠ 1 ↔ w ∈ ramifiedPlaces

  weight_pos (v : InfinitePlace E) : 0 < e v

attribute [instance] SplitTameChar.hasWeight

variable {E}

structure ReadsAt {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Set (FinPlace E))
    (π : 𝔸f E →+* F) where

  disjoint_star : A.IsConjDisjoint

  mem_iff (x : 𝔸f E) : π x ∈ O ↔ idem A * x ∈ Ô E

  exists_section :
      Continuous π ∧
      ∃ σ : F →+ 𝔸f E, Continuous σ ∧ (∀ y : F, π (σ y) = y) ∧ ∀ x : 𝔸f E, σ (π x) = idem A * x

def localChar (ξ : HeckeChar E) (k : ℤ) : MulChar (∀ i : P, LocField i.1) ℂ :=
  MulChar.ofUnitHom <|
    ∏ i : P,
      (ξ.finPart.comp (locIdele i) *
          MonoidHom.toHomUnits
            { toFun (t : (LocField i.1)ˣ) := (√‖t.1‖ : ℂ)
              map_one' := by simp
              map_mul' := by simp } ^ k).comp (Units.map (evalMonoidHom _ i))

variable {μ : InfinitePlace E → ℤ} {P A π} (𝔠 : SplitTameChar E μ) (a b : AutChar E)
  (f : 𝒮 (S.hom T)) (v : Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns s s'))))
  (Ψ : _ → ℂ) (i : P)

omit [WeilData E] in

lemma ReadsAt.star (h_read : ReadsAt A π) : ReadsAt (star ⁻¹' A) (π.comp (starRingEnd (𝔸f E))) := by sorry

omit [WeilData E] in

lemma SplitTameChar.readsAt : ReadsAt 𝔠.ramifiedPlaces (evalPlaces 𝔠.ramifiedPlaces) := by sorry

def residueAt {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} (i : P) :
    O (F := LocProd P) →+* ResField i.1 :=
  (residue (LocInt i.1)).comp
    ((evalRingHom (fun w : P ↦ LocField w.1) i).restrict O (LocInt i.1) (by aesop (add simp
      mem_O_locProd)))

abbrev namedVector (Ψ : Matrix n' n F → ℂ) (_h_read : ReadsAt A π) : 𝒮 (S.hom T) :=
  (S.hom T).schrodingerOp A (fun y ↦ Ψ ((vecToMatrix y).map π)) (S.hom T).vacElem

abbrev localDatum (Ψ : Matrix n' n F → ℂ) (r : ReadsAt A π) : 𝒮 (S.hom T) :=
  (S.hom T).integrated v (delta% namedVector S T Ψ r)

def thetaIntegral (g : G E s) : ℂ := ∫ h : G E s', pairTheta S T a b f (g, h) ∂T.quotMeasure

omit [WeilData E]

lemma evalPlaces_mem_O : ∀ x ∈ Ô E, evalPlaces P x ∈ O := by sorry

@[simp]
lemma isUnit_iff_residueAt_ne_zero {u : O} : IsUnit u ↔ ∀ i : P, residueAt i u ≠ 0 := by sorry

@[local simp]
lemma residueAt_eq_zero {u : O} : residueAt i u = 0 ↔ Valued.v (u.val i) < 1 := by sorry

lemma isIntegralUnit_iff_v_eq_one {t : LocProd P} :
    IsIntegralUnit t ↔ ∀ i : P, Valued.v (t i) = 1 := by sorry

namespace SplitTameChar

abbrev semilocalChar : MulChar ((i : 𝔠.ramifiedPlaces) → LocField (i : FinPlace E)) ℂ :=
  localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange 0

lemma localChar_apply_of_isUnit (k : ℤ) (u : O (F := LocProd 𝔠.ramifiedPlaces)) (hu : IsUnit u) :
    localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange k u.val = ∏ i : 𝔠.ramifiedPlaces,
      𝔠.tamePart i (residueAt i u) := by sorry

lemma character_apply_of_integral (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).2 ∈ Ô E) :
    𝔠.character.val u =
      (∏ v : InfinitePlace E, (u : 𝔸 E).1 v ^ μ v) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (u : 𝔸 E).2) := by sorry

open scoped Classical in

instance tameLocalChar (k := 0) : TameLocalChar
  (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange k) where

  ResidueRing := _
  reduction := .pi residueAt
  resChar := ⟨∏ i : 𝔠.ramifiedPlaces, (𝔠.tamePart i)⁻¹.comp (evalMonoidHom _ i), by
    simp [isUnit_iff, Finset.prod_eq_zero_iff, apply_eq_zero_iff]⟩
  reduction_surjective_and_eq_zero_iff := by
    constructor
    ·
      intro r
      simpa [Classical.skolem, funext_iff, mem_O_locProd] using! fun i ↦ residue_surjective (r i)
    · simp [ϖ, ← lt_mul_exp_iff_le, funext_iff, mem_O_locProd]
  isPrimitive_resChar_and_invOnUnits_eq := by
    constructor
    ·
      intro a ha
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      obtain ⟨x, hx⟩ := MulChar.ne_one_iff.1 ((𝔠.ne_one_iff i).2 i.2)
      exact ⟨(mulSingle i x - 1) / a, by
        simp_all [Finset.prod_eq_single i, inv_apply_eq_inv', apply_eq_zero_iff]⟩
    ·

      simp_all [invOnUnits, ↓isIntegralUnit_iff_isUnit, localChar_apply_of_isUnit, @eq_comm ℂ 0,
        inv_apply_eq_inv', Finset.prod_eq_zero_iff, apply_eq_zero_iff]

end SplitTameChar

end New.Exchange

end
