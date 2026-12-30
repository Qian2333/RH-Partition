import Lib.Weil.DualPair.HolomorphicData
import New.OneLift.HeckeValues.CharacterLift
import New.UpperBound.Objects.Rows

noncomputable section

lemma New.Rows.span_piM {P : Parameters} (D : Data P) :
    Ideal.span {D.piM} = ∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal := by sorry

namespace New.Rows

open Matrix MvPolynomial WeilData NumberField

variable {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n'] [DecidableEq n']

def stackedDet (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n) : MvPolynomial (Φ × n' × n) ℂ :=
  (((η.map C).fromRows (of fun (a : n') (b : n) ↦ X (τ, a, b))).submatrix id j).det

variable (E : Type) [Field E] [CMType E] [WeilData E] (m : ℕ)

abbrev unitModulus (E : Type) [Field E] [NumberField E] [IsCMField E] : Modulus E where
  ideal := ⊤
  ne_bot := top_ne_bot
  not_le_star w := by simp [w.isPrime.ne_top']

def carrierForm : G E ((1 : Fin ((2 : ℕ) * m) → ℤˣ) ⊕ᵥ (-1 : Fin m → ℤˣ)) → ℂ :=
  Space.lift
    (pairThetaKer (stdSpace E (Fin m)).neg (signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ))
      (upsilonU1 ^ m) 1)
    (modDatum (stdSpace E (Fin m)).neg (signedSpace E (1 ⊕ᵥ -1)) (unitModulus E) 1
      (Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ Sum.inr id ^ (2 * m)))) fun _ ↦ 1

variable {E}

def carrierCoeff (c : AutChar E) (h : Gf E n') : ℂ :=
  stdClassSum (stdLevel E (Fin m))
    (modKernelStdSpace (n' := n') (stdSpace E (Fin m)) c 1 (unitModulus E) 1 1 ⟨1, ·⟩ h)

end New.Rows

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

abbrev untwistedModulus : ℕ → Modulus D.E := fun c : ℕ ↦ D.twistModulus TameChar.one c false

lemma ideal_untwistedModulus_eq_span {c : ℕ} :
    (D.untwistedModulus c).ideal = span {D.piM ^ c} := by sorry

instance : NeZero D.m := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev CarrierIndex : Type := Fin (2 * D.m) ⊕ Fin D.m

abbrev FlatIndex : Type := Fin (6 * D.m + 1)

abbrev SecondFactorIndex : Type := D.RowIndex ⊕ Fin (D.t - 9 * D.m - 1 - D.r)

abbrev SecondFactorClasses : Type := StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))

def rowIndexOfNumber (i : ℕ) : D.RowIndex := D.basisNumber.symm ⟨i ⊓ (D.r - 1), by grind⟩

abbrev RowChoice : Type :=
  StdClasses (principalLevel D.FlatIndex (D.piM ^ 2)) ×
    (D.Φ → Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex)

def shortRows (i : D.RowChoice) : Matrix D.FlatIndex D.FlatIndex (P.E D.towerExp) :=
  (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.1.out).choose.valᵀ

variable {D} (ϑ : D.TameChar) (j : D.LiftIndex)

def twistedChiMPow : AutChar D.E := D.chiM ^ j.val * ϑ.toAutChar

lemma twistedChiMPow_hasWeight : (twistedChiMPow ϑ j).HasWeight 0 (D.liftTamePart ϑ j) := by sorry

abbrev PadIndex : Type := Fin j ⊕ Fin (2 * D.m + (D.m - j))

abbrev FirstFactorIndex : Type := (D.RowIndex ⊕ PadIndex j) ⊕ D.FlatIndex

abbrev padSigns : D.RowIndex ⊕ PadIndex j → ℤˣ := D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1)

def negIndex (i : Fin D.m) : D.RowIndex ⊕ PadIndex j :=
  if hi : i.1 < j then inr (inl ⟨i, hi⟩) else inl (D.rowIndexOfNumber (D.posRank i))

def posRowIndex (h : ℕ) (i : Fin (2 * D.m)) : D.RowIndex ⊕ PadIndex j :=
  if h + i.1 < D.posRank j then inl (D.rowIndexOfNumber (h + ↑i)) else inr
    (inr (i.castAdd (D.m - j)))

abbrev untwistedDescentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) :=
  D.descentPair TameChar.one j

abbrev DetIndex (τ : InfinitePlace D.E) : Type :=
  (Σ h : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ h)) ⊕ Fin D.reducedHalfGap

def paddedMinorProd :
    MvPolynomial (InfinitePlace D.E × (D.RowIndex ⊕ PadIndex j) × (Fin (2 * D.m) ⊕ Fin D.m)) ℂ :=
  ∏ τ : InfinitePlace D.E,
    variableMinor τ (negIndex j) inr ^ (card (DetIndex j τ) + card (FirstFactorIndex j) + D.m) *
      ∏ h : Fin (D.posRank j),
        variableMinor τ (posRowIndex j h) inl ^ (untwistedDescentPair j).colsPlus τ h

abbrev firstFactorCharExp : ℕ := j + (D.t + D.k - 1) / 2

def carrierChar : AutChar D.E := D.chiZero * upsilonU1 ^
  (↑(D.m + firstFactorCharExp j) - j * D.gap : ℤ)

lemma carrierChar_hasWeight :
    (carrierChar j).HasWeight
      (fun σ : InfinitePlace D.E ↦ ↑(D.m + firstFactorCharExp j) - D.liftWeight j σ) 1 := by sorry

abbrev firstFactorChar : AutChar D.E := D.liftChar ϑ j * upsilonU1 ^ firstFactorCharExp j

abbrev ChoiceIndex : Type :=
  Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing × D.RowChoice

def choiceFn (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) : ℂ :=
  ∫ x : New.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
    modKernel (signedSpace D.E (1 ⊕ᵥ -1))

      (((D.spaceW j).sum
          ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum
        (stdSpace D.E D.FlatIndex))
      (upsilonU1 ^ D.m) (carrierChar j) (D.untwistedModulus 2) (traceChar i.1)
      (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id
        (pairedDetProd (fun τ r c ↦ MvPolynomial.X ⟨τ, r, inl c⟩) fun w k ↦
          ((D.shortRows i.2).map (Φ w)).submatrix (i.2.2 w k) id))
      x (G.sum (G.sum (g, 1), i.2.1.out)) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure

end New.Data

lemma New.Data.card_detIndex_add_firstFactorCharExp {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) : Fintype.card (DetIndex j τ) + firstFactorCharExp j = D.liftWeight j τ := by sorry

namespace New.Data

section SeparationWeights

open Fintype Int

variable {P : Parameters} (D : Data P)

abbrev nStar : ℕ := D.f * (2 * D.t ^ 3)

lemma two_mul_r_le_b : 2 * D.r ≤ D.b := by sorry

lemma mul_nStar_add_t_le_halfGap : 300 * nStar D + D.t ≤ D.halfGap := by sorry

lemma nStar_pos : 0 < nStar D := by sorry

lemma _root_.New.staircaseWeight_of_eq_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
    {k : ℤˣ → ℕ → ℕ} {γ : ℤ} {c : r} (hc : s c = 1) :
    staircaseWeight n s o k γ c = γ - ∑ i ∈ .Ioo (o c) (card n), (k 1 i : ℤ) := by sorry

lemma _root_.New.staircaseWeight_of_eq_neg_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
    {k : ℤˣ → ℕ → ℕ} {γ : ℤ} {c : r} (hc : s c = -1) :
    staircaseWeight n s o k γ c = γ + card n + ∑ i ∈ .Ioo (o c) (card n), (k (-1) i : ℤ) := by sorry

variable {D} (j : D.LiftIndex) (τ : D.Φ)

def orderW (c : D.RowIndex) : ℤ :=
  if D.signsW j c = 1 then -1 - (untwistedDescentPair j).numbering c
  else (untwistedDescentPair j).numbering c

abbrev conjHolomorphicWeight : HCParam (D.signsW j) :=
  (toHCParam (D.signsW j) (-D.paramW τ)).lowestKType

def kernelWeight : D.RowIndex → ℤ :=
  staircaseWeight D.SecondFactorIndex (D.signsW j) (untwistedDescentPair j).numbering
    (Pi.single (-1) ((untwistedDescentPair j).colsMinus τ)) (-(D.m / 2 - j))

lemma kernelWeight_of_eq_one {c : D.RowIndex} (hc : D.signsW j c = 1) :
    kernelWeight j τ c = j - D.m / 2 := by sorry

lemma kernelWeight_of_eq_neg_one {c : D.RowIndex} (hc : D.signsW j c = -1) :
    kernelWeight j τ c = j - D.m / 2 + card D.SecondFactorIndex +
      ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card D.SecondFactorIndex),
        ((untwistedDescentPair j).colsMinus τ x : ℤ) := by sorry

variable (D) in

lemma six_mul_r_le_n : 6 * D.r ≤ D.n D.m := by sorry

variable (D) in

lemma hundred_mul_m_add_nine_lt_k : 100 * D.m + 9 < D.k := by sorry

variable (D) in

lemma t_eq_five_mul_r : D.t = 5 * D.r := by sorry

lemma card_firstFactorIndex : card (FirstFactorIndex j) = D.r + 9 * D.m + 1 := by sorry

lemma two_mul_card_detIndex_add_le :
    (2 * (card (DetIndex j τ) + card (FirstFactorIndex j) + D.m) : ℕ) ≤ 5 * D.b := by sorry

lemma conjHolomorphicWeight_eq_add_kernelWeight {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) :
    conjHolomorphicWeight j τ =
      staircaseWeight (FirstFactorIndex j) (D.signsW j) (untwistedDescentPair j).numbering
          (Pi.single 1 ((untwistedDescentPair j).colsPlus τ))
          (-(firstFactorCharExp j + -D.liftWeight j τ)) +
        kernelWeight j τ := by sorry

lemma conjHolomorphicWeight_of_eq_one {c : D.RowIndex} (hc : D.signsW j c = 1) :
    conjHolomorphicWeight j τ c = D.liftWeight j τ - firstFactorCharExp j + (j - D.m / 2) -
      ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card (FirstFactorIndex j)),
        ((untwistedDescentPair j).colsPlus τ x : ℤ) := by sorry

lemma conjHolomorphicWeight_of_eq_neg_one {c : D.RowIndex} (hc : D.signsW j c = -1) :
    conjHolomorphicWeight j τ c =
      D.liftWeight j τ - firstFactorCharExp j + card (FirstFactorIndex j) + kernelWeight j τ c := by sorry

lemma mul_nStar_le_sum_colsMinus {c : D.RowIndex} (hc : D.signsW j c = -1) :
    300 * nStar D ≤ ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card D.SecondFactorIndex),
      (untwistedDescentPair j).colsMinus τ x := by sorry

lemma abs_conjHolomorphicWeight_le (c : D.RowIndex) :
    |(conjHolomorphicWeight j τ c : ℝ)| ≤ 5 * D.b := by sorry

lemma isKDominant_kernelWeight : IsKDominant (D.signsW j) (orderW j) (kernelWeight j τ) := by sorry

lemma isKDominant_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    IsKDominant (D.signsW j) (orderW j) (conjHolomorphicWeight j τ) := by sorry

lemma hasHolGap_kernelWeight : HasHolGap (D.signsW j) (kernelWeight j τ) (300 * nStar D) := by sorry

lemma hasHolGap_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    HasHolGap (D.signsW j) (conjHolomorphicWeight j τ) (300 * nStar D) := by sorry

variable {j}

lemma isPosFirstOrder_orderW : IsPosFirstOrder (D.signsW j) (orderW j) := by sorry

lemma paramW_lt_of_orderW_lt (a b : D.RowIndex) (h_sign : D.signsW j a = D.signsW j b)
    (h_order : orderW j a < orderW j b) : D.paramW τ a < D.paramW τ b := by sorry

end SeparationWeights

section TwistTameness

variable {P : Parameters} {D : Data P}

instance fact_piM_pow_ne_zero (c : ℕ) : Fact (D.piM ^ c ≠ 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma places_twistModulus {c : ℕ} [NeZero c] (ϑ : D.TameChar) :
    (D.twistModulus ϑ c).places = {w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q := by sorry

lemma isTameFor_of_hasWeight {c : ℕ} [NeZero c] {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (ϑ : D.Twist) (hν : AutChar.HasWeight ν γ (ψ * ϑ.tamePart))
    (hψ : ∀ w : FinPlace D.E, ψ w ≠ 1 ↔ D.IsChosen w) :
    Exchange.IsTameFor (D.twistModulus ϑ c) ν γ
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (ψ * ϑ.tamePart)) := by sorry

lemma isTameFor_twistedChiMPow {c : ℕ} [NeZero c] (j : D.LiftIndex) (ϑ : D.Twist) :
    Exchange.IsTameFor (D.twistModulus ϑ c) (twistedChiMPow ϑ j) 0
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (D.liftTamePart ϑ j)) := by sorry

end TwistTameness

end New.Data

section MonomialCoefficientVector

open Nat Matrix Fintype MvPolynomial New Finset Function

lemma New.toPoly_coeff_nablaBasis {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} (hδ : monomial δ (1 : ℂ) ∈ nablaFamily ℂ n κ) :
    toPoly n κ (Int.cast ∘ (·.coeff δ) ∘ nablaBasis ℤ n κ) =
      ((hookNumber κ (rankAt n) : ℂ) / δ.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) • monomial δ (1 : ℂ) := by sorry

lemma New.schur_mulVec_coeff_nablaBasis {Φ : Type} [Fintype Φ] [DecidableEq Φ] {n : Φ → Type}
    [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
    {δ : (Σ τ : Φ, n τ) × ℕ →₀ ℕ} {R : Type} [Field R] [CharZero R]
    {g : (τ : Φ) → Matrix (n τ) (n τ) R}
    (hg : rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (monomial δ 1) = monomial δ (1 : R)) :
    schur κ g *ᵥ ((·.coeff δ) ∘ nablaBasis R n κ) = (·.coeff δ) ∘ nablaBasis R n κ := by sorry

theorem New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial {P : Parameters}
    {D : Data P} {n : Type}
    [Fintype n] [DecidableEq n] (X : LValueData D.E n) {r : ℕ} (e : Fin r ↪ n)
    {α : D.Φ × Fin r × Unit →₀ ℕ} (hα : ∀ τ : D.Φ, ∑ i : Fin r, α (τ, i, ()) = X.rowLength τ) :
    ∃ v : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℤ,

      X.descentPair.fockPoly (star ((↑) ∘ v)) =
        ((∏ τ : D.Φ, (X.rowLength τ)!) / α.prod fun _ (k : ℕ) ↦ (k ! : ℂ)) •
          renameRowsCols e id (monomial α 1) ∧

      ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL n R},
        (∀ (τ : D.Φ) (a : Fin r) (b : n), (g τ).val b (e a) = if b = e a then 1 else 0) →
        weylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp g *ᵥ ((↑) ∘ v) = (↑) ∘ v := by sorry

end MonomialCoefficientVector

end
