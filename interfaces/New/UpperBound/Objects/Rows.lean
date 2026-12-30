import Lib.Weil.Seesaw
import New.UpperBound.Objects.AuxiliaryPair
import New.UpperBound.Objects.Columns
import New.UpperBound.Objects.Parameters

noncomputable section

def New.Shape.besselIndexEquiv (𝔰 : Shape) : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex :=

  Equiv.symm <|
    Equiv.ofBijective
        (Sum.elim (fun i ↦ Sum.inr ⟨i, by grind⟩)
          (Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ⟨𝔰.ϱ, by grind⟩) fun i ↦
            Sum.inr ⟨2 * 𝔰.ϱ - i, by grind⟩)) <| by

      simp [↓Fintype.bijective_iff_injective_and_card, Function.Injective]
      grind

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma normQ_mem_and_notMem_of_mem_Q (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :
    (ϑ.normQ : NumberField.RingOfIntegers D.E) ∈ w.asIdeal ∧
      D.piM ∉ w.asIdeal ∧
      (D.N : NumberField.RingOfIntegers D.E) ∉ w.asIdeal := by sorry

def levelPlaces : LevelPlaces D.E where
  ChosenIndex := (i : Fin 2) × D.ChosenPlace i
  TwistIndex := ϑ.Q
  chosenPlace := D.chosenPlace
  twistPlace := (↑)

  apart :=
    { injective := by
        have h_ne (x : Σ i : Fin 2, D.ChosenPlace i) (u : ϑ.Q) : D.chosenPlace x ≠ u := by
          grind [→ normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace]
        exact D.isConjApart_chosenPlace.injective.sumElim Subtype.val_injective h_ne
      star_ne := by
        grind [D.isConjApart_chosenPlace.star_ne, → normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace,
          ϑ.star_notMem, star_star] }

abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

lemma nonempty_modulus_places {D : Data P} {ϑ : D.TameChar} {c : ℕ} {b : Bool} [NeZero c] :
    Nonempty (D.twistModulus ϑ c b).places := by sorry

def chosenIdele : (𝔸f D.E)ˣ :=
  Modulus.generator
    { ideal := span {D.piM}
      ne_bot := by simp
      not_le_star := by simpa [IsChosen] using fun _ ↦ IsChosen.not_star }

lemma valued_chosenIdele (w : FinPlace D.E) :
    Valued.v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) := by sorry

lemma chosenIdele_apply_of_not_isChosen (hw : ¬D.IsChosen w) : D.chosenIdele.val w = 1 := by sorry

def ideleA : (𝔸f D.E)ˣ := WeilData.α / star D.chosenIdele

def piNIdele : (𝔸f D.E)ˣ := principalIdele (Units.mk0 D.piN (by simp) : D.Eˣ)

lemma isSplitSquarefree_piNIdele : IsSplitSquarefree D.piNPlaces D.N D.piNIdele := by sorry

def latticeScale : unitary (𝔸f D.E) := divStar D.ideleA ^ ((D.m - j + 1) / 2)

def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv
  | _ + 1, _ =>
    Fintype.equivOfCardEq <| by
      simp
      grind [n]

lemma exists_space_isStd_of_le_and_gram_eq_of_lt :
    ∃ V : Space D.E (D.Y j) (D.signsY j),

      (D.m ≤ j → V.IsStd) ∧
      ∀ hj : j < D.m,

        V.J = gradedGram (D.indexEquivY j hj) (D.N : D.E) ∧

        ∃ k : intGL (D.Y j) (Ô D.E),
          (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
          V.xFin.val =
            gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
              (k : GL (D.Y j) (𝔸f D.E)).val := by sorry

def spaceY : Space D.E (D.Y j) (D.signsY j) :=
  (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose

lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd := by sorry

lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) := by sorry

lemma exists_spaceY_xFin_eq (hj : j < D.m) :
    ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
          (k : GL (D.Y j) (𝔸f D.E)).val := by sorry

instance isStd_spaceY_last : (D.spaceY D.m).IsStd := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev spaceW : Space D.E D.RowIndex (D.signsW j) := signedSpace D.E (D.signsW j)

abbrev principalForms : Submodule ℂ (V.Form (typeKernel D.paramW s)) :=
  levelSpace (V.formRep (typeKernel D.paramW s)) (levelOf D.chosenPlace ⊥)
    (MonoidHom.comp 1 (levelOf.reduction D.chosenPlace ⊥))

def principalRep : Representation ℂ D.chosenGL (D.principalForms V) :=
  levelRep (V.formRep (typeKernel D.paramW s)) 1 (MonoidHom.id D.chosenGL) (by simp)

def goodForms : Submodule ℂ (D.principalForms V) :=
  ((D.principalRep V).asAlgebraHom D.e₀).range

abbrev targetForms : Submodule ℂ (D.principalForms (D.spaceY 0)) := D.goodForms (D.spaceY 0)

abbrev targetDim : ℕ := Module.finrank ℂ D.targetForms

def descentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) where
  toLevelPlaces := D.levelPlaces ϑ
  signs := D.signsW j
  W := D.spaceW j
  incl := Function.Embedding.inl
  numbering c := if D.signsW j c = 1 then D.basisNumber c else D.r - 1 - D.basisNumber c
  colsPlus τ gap := (D.targetParameter τ (gap - 1) - D.targetParameter τ gap ⊔
    (D.t / 2 - D.liftWeight j τ) - 1).toNat
  colsMinus τ gap :=
      (D.targetParameter τ (D.r - gap - 1) ⊓ (-D.liftWeight j τ - D.t / 2) - D.targetParameter τ
        (D.r - gap) - 1).toNat
  u1Char := D.liftChar ϑ j
  weight := (-D.liftWeight j ·)
  tamePart := D.liftTamePart ϑ j
  hasWeight := D.hasWeight_liftChar

  tame_eq_one := by simp_all [liftTamePart, levelPlaces, ϑ.tamePart_eq_one, range_chosenPlace]
  rank_lt := by simp [D.t_odd.pos]

end New.Data

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

abbrev inclY : D.Y j ↪ D.Y (j + 1) := Function.Embedding.inl

lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w = ϑ.tamePart w := by sorry

abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

lemma levelY_le_chosenLevel : levelY ϑ j ≤ D.chosenLevel := by sorry

abbrev LevelReductionsY : Type :=
  ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    GL (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x))

def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  delta% vacuumDatum (D.spaceY j) (D.spaceY (j + 1)) (D.twistModulus ϑ 1)
    (Pi.single (inclMatrix (D.twistModulus ϑ 1).ResidueRing (D.inclY j)) 1)

abbrev thetaKernelY :
    ThetaKernel (𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) (D.spaceY j) (D.spaceY (j + 1)) :=
  pairThetaKer (D.spaceY j) (D.spaceY (j + 1)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

abbrev chainTamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.liftTamePart (TameChar.pow ϑ (j + 1)) (j + 1)

lemma thetaKernelY_omega_pointDatumY_eq_smul {k : stdLevel D.E (D.Y j)}
    {k' : stdLevel D.E (D.Y (j + 1))} {g : LevelReductionsY ϑ j} {g' : LevelReductionsY ϑ (j + 1)}
    (hk : reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g' x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g x).val) :
    (thetaKernelY ϑ j).ω ((1, k), 1, k') (pointDatumY ϑ j) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det) •
        pointDatumY ϑ j := by sorry

end ChainData

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

instance : (D.spaceW D.m).IsStd := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

grind_pattern targetParameter_add_liftWeight_gap => D.targetParameter τ p, D.liftWeight j τ

instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "v"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j", "v"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {s : D.RowIndex → ℤˣ}

theorem isCuspKernel_typeKernel_paramW [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] :
    IsCuspKernel D.halfGap (typeKernel D.paramW s) := by sorry

variable [∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] in

instance {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.principalForms V) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "s", "inst._@.New.UpperBound.Objects.Rows.2308193974._hygCtx._hyg.17", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end RowKernel

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by sorry

lemma isHCParam_paramY : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := by sorry

lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by sorry

lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : D.RowIndex, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (hb : b ≤ D.r) :
    #{x : D.RowIndex | q x} = b - a := by sorry

lemma paramW_lt_iff (τ : D.Φ) {a b : D.RowIndex} :
    D.paramW τ a < D.paramW τ b ↔ D.basisNumber b < D.basisNumber a := by sorry

lemma negCount_signsW (j : D.LiftIndex) : negCount (D.signsW j) = D.m - j := by sorry

lemma sum_Ioo_posRank_columnCount_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i =
      ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by sorry

lemma hcParameter_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < card (D.RowIndex ⊕ Fin D.t)) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p =
      D.r - 2 * D.posRank j +
        2 * (if p < D.posRank j then D.targetParameter τ p + D.liftWeight j τ
          else if p < D.posRank j + D.t then D.t / 2 - (p - D.posRank j)
          else D.targetParameter τ (p - D.t) + D.liftWeight j τ : ℤ) := by sorry

def descentCentres (τ : D.Φ) (j : D.LiftIndex) : CentreSystem (ℕ ⊕ ℕ) :=
  { D.gridCentres τ false with centres := {.inr (j - 1)} }

lemma descentCentres_centre (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).centre (.inr (j - 1)) = -D.liftWeight j τ := by sorry

lemma sign_descentCentres (τ : D.Φ) (j : D.LiftIndex) (y : ℤ) :
    (D.descentCentres τ j).sign (insert (.inr (j - 1)) ∅) y = 1 := by sorry

lemma isParam_paramW (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam ∅ 1 (toHCParam (D.signsW j) (D.paramW τ)) := by sorry

lemma hcParameter_descentPair_sub (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < D.r + D.t) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p -
        2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1 =
      if p < D.posRank j then 2 * D.targetParameter τ p
      else if p < D.posRank j + D.t then
        2 * -(D.liftWeight j τ : ℤ) + D.t - 1 - 2 * (p - D.posRank j : ℕ)
      else 2 * D.targetParameter τ (p - D.t) := by sorry

lemma isParam_paramV (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam (insert (.inr (j - 1)) ∅) 1
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦
        (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2)) := by sorry

lemma paramsCorrespond_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    ParamsCorrespond (fun _ : D.Φ ↦ negCount (D.signsW j))
      (fun τ : D.Φ ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -(D.liftWeight j τ : ℤ))
      D.paramW (D.descentPair ϑ j).paramV (D.signsW j) 1 := by sorry

lemma fitsParams_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by sorry

end Parameters

end New.Data

end
