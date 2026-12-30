import New.OneLift.ComparisonOperator.GluedLattices
import New.OneLift.HeckeValues.CharacterLiftNorm
import New.UpperBound.Size.ShortColumns

noncomputable section

namespace New

open Matrix Submodule Real Seesaw LValueData

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n]
variable (Y : LValueData D.E n)

def LValueData.centralRep : Representation ℂ (Gf D.E Unit) Y.descentPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))

def LValueData.normalizedCentralOp (z : Gf D.E Unit) : Module.End ℂ Y.descentPair.FormV :=
  (Y.descentPair.charV.val (detFin 1 z) : ℂ) • Y.centralRep z

lemma LValueData.coe_centralRep_apply (z : Gf D.E Unit) (y : Y.descentPair.FormV) :
    (Y.centralRep z y).val =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n (U.det (by simp) z))
        y.val := by sorry

lemma LValueData.inner_centralRep_centralRep (z : Gf D.E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ (Y.centralRep z x) (Y.centralRep z y) = inner ℂ x y := by sorry

lemma LValueData.inner_normalizedCentralOp (z : Gf D.E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ x (Y.normalizedCentralOp z y) = inner ℂ (Y.normalizedCentralOp z⁻¹ x) y := by sorry

seal Finset.sum in

lemma LValueData.normalizedCentralOp_kernelForm (z g : Gf D.E Unit) :
    Y.normalizedCentralOp z⁻¹ (Y.kernelForm g) = Y.kernelForm (g * z) := by sorry

lemma LValueData.normalizedCentralOp_trivialLift (z : Gf D.E Unit) :
    Y.normalizedCentralOp z Y.trivialLift = Y.trivialLift := by sorry

lemma LValueData.commute_algFormRep_scalarFin (ν : unitary (𝔸f D.E)) (g : Gf D.E n) :
    Commute (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν))
      (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g) := by sorry

lemma LValueData.algFormRep_scalarFin_apply_comm (ν : unitary (𝔸f D.E)) (g : Gf D.E n)
    (φ : AlgForm (E := D.E) n Y.descentPair.columnCount Y.descentPair.detExp) :
    algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν)
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g φ) =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp g
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν) φ) := by sorry

lemma LValueData.centralRep_mem_range_groupAlgAction (z : Gf D.E Unit)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {y : Y.descentPair.FormV}
    (hy : y ∈ (Y.descentPair.groupAlgAction e).range) :
    Y.centralRep z y ∈ (Y.descentPair.groupAlgAction e).range := by sorry

seal Finset.univ in

lemma LValueData.centralRep_heckePolyOnForms (z : Gf D.E Unit) {w : FinPlace D.E}
    (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure) (X : ℂ)
      (y : Y.descentPair.FormV) :
    Y.centralRep z (Y.descentPair.heckePolyOnForms hw hS X y) =
      Y.descentPair.heckePolyOnForms hw hS X (Y.centralRep z y) := by sorry

lemma LValueData.normalizedCentralOp_inv_mem_integralForms {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicPlace ℓ)
    {z : Gf D.E Unit} (hz : z ∈ integralAbove Unit ℓ) {Ξ : Y.descentPair.FormV}
    (hΞ : Ξ ∈ LevelPlaces.LevelForm.integralForms j) :
    Y.normalizedCentralOp z⁻¹ Ξ ∈ LevelPlaces.LevelForm.integralForms j := by sorry

lemma LValueData.sum_normalizedCentralOp_mem_ker_normalizedDescent
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf D.E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace D.E Unit).Γf Y.chosenLevel (s c) = c)
    {y : Y.descentPair.FormV} (hy : y ∈ (ℂ ∙ Y.trivialLift)ᗮ) :
    ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c) y ∈
      Y.descentPair.normalizedDescent.ker := by sorry

lemma LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf D.E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace D.E Unit).Γf Y.chosenLevel (s c) = c)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {Ξ : Y.descentPair.FormV}
    (hΞ : Y.descentPair.IsOrthogonalToFalseLifts e Y.descentPair.normalizedDescent.ker Ξ) :
    Y.descentPair.IsOrthogonalToFalseLifts e (ℂ ∙ Y.trivialLift)ᗮ
      (∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ Ξ) := by sorry

open scoped Classical in

lemma Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.trivialLift) β)
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (Nat.card (StdClasses Y.chosenLevel) *
      inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ exp β := by sorry

open scoped Classical in

lemma Selmer.DenominatorLe.norm_inner_starProjection_le {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.trivialLift) β)
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ Y.trivialLift).starProjection Ξ) ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤
      exp (β + padicValNat ℓ (Nat.card (StdClasses Y.chosenLevel)) * log ℓ) := by sorry

end New

end
