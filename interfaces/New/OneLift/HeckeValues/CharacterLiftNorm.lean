import New.Determinant.Norms.AdjointThetaLift

noncomputable section

section AlgebraicPartDefs

open Fintype

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P} (p : D.CriticalPair) (n : Type) [Fintype n] [DecidableEq n]

abbrev HasLiftRank : Prop := card n = 2 * p.z ∧ 2 ≤ p.z

abbrev HasEmptyRow : Prop := (∀ τ : D.Φ, p.negWeight τ = p.z) ∧ p.HasLiftRank n

@[simp] abbrev rowLengthSum : ℕ := ∑ τ : D.Φ, (p.negWeight τ - p.z)

def denomBound : ℕ := D.M ^ (2 * D.f * (2 * p.z)) * (D.M * P.d) ^ p.rowLengthSum

variable {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n)
  (ϑ : D.TameChar)

abbrev lValueData : LValueData D.E n where
  toLevelPlaces := D.levelPlaces ϑ
  rowLength := fun τ ↦ p.negWeight τ - p.z
  u1Char := p.character * ϑ.toAutChar
  tamePart := p.tamePart * ϑ.tamePart
  hasWeight := by simpa [H, le_negWeight] using p.hasWeight.mul ϑ.hasWeight
  one_lt_card := by lia
  unramified := by simp_all [levelPlaces, ϑ.tamePart_eq_one, tamePart_eq_one, range_chosenPlace]

def trivialLift : (lValueData H ϑ).descentPair.FormV :=
  (P.vacuumScale D.towerExp ^ card n *
      (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum) •
    (lValueData H ϑ).trivialLift

@[simp] def algPart : ℂ := ‖trivialLift H ϑ‖ ^ 2 / ϑ.normQ ^ (card n - 1)

def integralAlgebraicPart : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * algPart H ϑ

end New.Data.CriticalPair

end AlgebraicPartDefs

namespace New

open Matrix Fintype ComplexConjugate MeasureTheory Fock Complex SiegelWeil Rows Finset MulAction
  Space Subgroup

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (X : LValueData E n)

omit [DecidableEq n] in

lemma LValueData.isForm_const_one :
    X.descentPair.W.IsForm (typeKernel 0 X.descentPair.signs) fun _ : G E X.descentPair.signs ↦
      1 := by sorry

def LValueData.constForm : X.descentPair.W.Form (typeKernel 0 X.descentPair.signs) :=
  ⟨fun _ ↦ 1, X.isForm_const_one⟩

theorem LValueData.trivialLift_eq_smul_thetaLift [WeilData E] :
    X.trivialLift = (stdLevelIndex X.chosenLevel : ℂ) •
      X.descentPair.thetaLift X.fitsParams_descentPair X.constForm := by sorry

lemma LValueData.lift_fockDatum_const_one [WeilData E] :
    lift X.descentPair.pairThetaKernel (X.descentPair.fockDatum
        (highestVector (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.paramV))
        (fun _ : G E X.descentPair.signs ↦ 1) =
      (stdLevelIndex X.chosenLevel : ℂ)⁻¹ • ofAlgForm X.descentPair.paramV 1 X.trivialLift.val := by sorry

lemma LValueData.hasLiftHeckePolynomial_trivialLift [WeilData E] :
    X.descentPair.HasLiftHeckePolynomial X.trivialLift 1 := by sorry

lemma LValueData.index_rangeParabolic_incl (w : FinPlace E) :
    (rangeParabolic (R := ResField w) X.descentPair.incl).index =
      ∑ j ∈ range (card n), Nat.card (ResField w) ^ j := by sorry

lemma LValueData.index_stabilizer_inclMatrix_col (w : FinPlace E) :
    (stabilizer (GL n (ResField w)) (inclMatrix (ResField w) X.descentPair.incl).col).index =
      Nat.card (ResField w) ^ Fintype.card n - 1 := by sorry

lemma fockPairing_rename_rename {σ τ : Type} (e : σ ↪ τ) (P Q : MvPolynomial σ ℂ) :
    fockPairing ℂ (P.rename e) (Q.rename e) = fockPairing ℂ P Q := by sorry

lemma LValueData.fockPairing_fockPoly_highestVector [WeilData E] :
    fockPairing ℂ ((X.descentPair.fockPoly
      (highestVector X.descentPair.columnCount X.descentPair.paramV)).map conj)
        (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)) =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) := by sorry

lemma natCard_GL_unit_resField (w : FinPlace E) :
    Nat.card (GL Unit (ResField w)) = Nat.card (ResField w)ˣ := by sorry

omit [DecidableEq n] in

lemma LValueData.stdLevelIndex_chosenLevel :
    (stdLevelIndex X.chosenLevel : ℂ) = ∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) - 1) := by sorry

lemma LValueData.relIndex_descentResidueLevel :
    ((levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
      X.descentPair.incl)).relIndex
        (stdLevel E n) : ℂ) =
      (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ card n - 1)) *
        ∏ i : X.TwistIndex, ∑ j ∈ range (card n), ((X.twistPlace i).q : ℂ) ^ j := by sorry

def LValueData.blockMeanSquare : ℂ :=
  (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ Fintype.card n)⁻¹) *
    ∏ i : X.TwistIndex, (((X.twistPlace i).q : ℂ) - 1) / (X.twistPlace i).q

lemma LValueData.blockMass_eq_blockMeanSquare_div :
    X.descentPair.blockMass = X.blockMeanSquare / stdLevelIndex X.chosenLevel := by sorry

lemma LValueData.isSharp_blockDatum [WeilData E] :
    IsSharp X.descentPair.charV X.places.conjClosure X.descentPair.blockDatum.val X.chosenLevel
      (X.blockMeanSquare / stdLevelIndex X.chosenLevel) := by sorry

lemma LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow :
    X.blockMeanSquare *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹)⁻¹ =
      (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (Fintype.card n - 1) := by sorry

lemma LValueData.integral_fockInner_realPairWeil [WeilData E] :
    ∫ x : GInf E X.descentPair.signs,
        fockInner (polyVector (realSigns E (homSigns 1 1))
            (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)))
          (realPairWeil X.descentPair.detExp
            (fun τ : NumberField.InfinitePlace E ↦ -(X.rowLength τ : ℤ)) (x, 1)
            (polyVector (realSigns E (homSigns 1 1))
              (X.descentPair.fockPoly (highestVector X.descentPair.columnCount
                X.descentPair.paramV)))) *
          X.descentPair.W.petersson 1 1 =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        ((stdSpace E Unit).quotMeasure.real .univ : ℂ) := by sorry

theorem LValueData.inner_thetaLift_constForm_self [WeilData E] (h_rank : 2 < Fintype.card n) :
    inner ℂ (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm)
        (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm) =
      (stdSpace E Unit).quotMeasure.real .univ * (stdSpace E n).quotMeasure.real .univ /
          stdLevelIndex X.chosenLevel *
        card (WeylIndex n X.descentPair.columnCount) *
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        X.blockMeanSquare * vacuumSum Unit (Fintype.card n) X.descentPair.charV
          X.places.conjClosureᶜ := by sorry

lemma eulerProd_placeSign_ne_zero {k : ℕ} (hk : 1 < k) :
    eulerProd (K := E) placeSign k ≠ 0 := by sorry

omit [DecidableEq n] in

lemma LValueData.eulerProd_indicator_placeSign {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    eulerProd (X.places.conjClosureᶜ.indicator placeSign) k =
      eulerProd (K := E) placeSign k *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹) := by sorry

lemma LValueData.inner_trivialLift_self_eq_L [WeilData E]
    {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    let C : ℂ := (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ /
      eulerProd (K := E) placeSign (card n / 2 : ℕ)
    C ≠ 0 ∧
    inner ℂ X.trivialLift X.trivialLift =
      C * (∏ i : X.ChosenIndex, ((X.chosenPlace i).q - 1) : ℕ) *
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        card (WeylIndex n X.descentPair.columnCount) * X.u1Char⁻¹.L X.places k *
        (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (card n - 1) := by sorry

end New

end
