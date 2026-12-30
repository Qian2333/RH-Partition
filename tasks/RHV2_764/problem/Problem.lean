import New.OneLift.ComparisonOperator.FirstFactors
import New.UpperBound.Divisibility.ChainValuation

noncomputable section

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),

    (∀ a : α, c a ∈ Seesaw.integralAway ϑ.normQ) ∧

    ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by sorry

namespace CriticalPair

instance {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "p", "l", "inst._@.New.OneLift.HeckeValues.AlgebraicPartIntegrality.1693233618._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def pointDatum : ((stdSpace D.E Unit).hom (stdSpace D.E n)).finitePart :=
  P.vacuumScale D.towerExp ^ Fintype.card (n × Unit) •
    vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) ((lValueData H ϑ).descentPair.levelModulus 1)
      (lValueData H ϑ).descentPair.identityBlockIndicator

abbrev pointKernel :
    Gf D.E Unit → Gf D.E n → WeylIndexFamily (fun _ ↦ n) (lValueData H ϑ).descentPair.columnCount →
      ℂ :=
  (lValueData H ϑ).kernelValue (star ↑D.piMBar * P.jetScale D.towerExp) (pointDatum H ϑ)

lemma smul_kernelForm_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (g : Gf D.E Unit)
    (h : Gf D.E n) :
    (P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^
      p.rowLengthSum) •
        (lValueData H ϑ).kernelForm g h =
      ∑ A : TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (g * (D.levelPlaces ϑ).twistResidueLift A) h := by sorry

lemma trivialLift_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (h : Gf D.E n) :
    trivialLift H ϑ h =
      ∑ c : StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistResidueLift c.2) h := by sorry

lemma weylGauge_denomBound_smul_pointKernel_le_one (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] {j : PadicPlace l} (g : Gf D.E Unit) (h : Gf D.E n) (hl : l.Coprime ϑ.normQ) :
    weylGauge (ι := j) (lValueData H ϑ).descentPair.columnCount 0 h
      ((p.denomBound : ℂ) • pointKernel H ϑ g h) ≤ 1 := by sorry

lemma denomBound_smul_trivialLift_mem_integralForms (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] (j : PadicPlace l) (hl : l.Coprime ϑ.normQ) :
    (p.denomBound : ℂ) • trivialLift H ϑ ∈ LevelForm.integralForms j := by sorry

lemma integralAlgebraicPart_mem_integralAway (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ∈ Seesaw.integralAway ϑ.normQ := by sorry

lemma norm_integralAlgebraicPart_one_le_one (H : p.HasLiftRank n) {l : ℕ} [Fact l.Prime]
    (ι : ℂ ≃+* PadicAlgCl l) :
    ‖ι (integralAlgebraicPart H TameChar.one)‖ ≤ 1 := by sorry

abbrev TrivialLiftIndex : Type :=
  StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit

abbrev liftPoint (a : TrivialLiftIndex ϑ) : Gf D.E Unit :=
  a.1.out * (D.levelPlaces ϑ).twistResidueLift a.2

lemma trivialLift_apply_eq_sum_smul (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) (h : Gf D.E n) :
    trivialLift H ϑ' h = ∑ a : TrivialLiftIndex ϑ,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a)) : ℂ)⁻¹ •
        pointKernel H (ϑ.pow 0) (liftPoint ϑ a) h := by sorry

def kernelPairing (a b : TrivialLiftIndex ϑ) : ℂ :=
  classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
    gramForm (pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k) (pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k)

lemma norm_sq_trivialLift_eq_sum (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    (‖trivialLift H ϑ'‖ : ℂ) ^ 2 =
      ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
        ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ b) / (1, liftPoint ϑ a))) *
          kernelPairing H ϑ a b := by sorry

lemma mul_kernelPairing_mem_embValRing (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (a b : TrivialLiftIndex ϑ) {l : ℕ} [Fact l.Prime] (hl : l.Coprime ϑ.normQ) (j : PadicPlace l) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b ∈ embValRing (ι := j) := by sorry

lemma isIntegralMeasure_integralAlgebraicPart (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by sorry

end CriticalPair

end New.Data

end
