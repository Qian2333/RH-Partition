import Lib.SiegelWeil.Tower.FiniteTateIntegral
import New.Determinant.Twist.FitTwists

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

lemma exists_norm_sq_trivialLift_eq_mul_L (H : p.HasLiftRank n) :
    ∃ C ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      (‖(lValueData H ϑ).trivialLift‖ : ℂ) ^ 2 =
        C * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z *
          ϑ.normQ ^ (card n - 1) := by sorry

lemma cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (p : D.CriticalPair) :
    ((D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) : ℂ) ≠ 0 := by sorry

lemma vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (p : D.CriticalPair) (k : ℕ) :
    P.vacuumScale D.towerExp ^ k * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum ≠
      0 := by sorry

lemma L_inv_mul (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by sorry

lemma one_le_cast_z (p : D.CriticalPair) : (1 : ℝ) ≤ p.z := by sorry

lemma neg_negWeight_ne_zero (p : D.CriticalPair) : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by sorry

lemma L_mul_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by sorry

@[simp]
lemma trivialLift_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) : trivialLift H ϑ ≠ 0 := by sorry

open scoped ComplexOrder in

lemma algPart_pos (H : p.HasLiftRank n) (ϑ : D.TameChar) : 0 < algPart H ϑ := by sorry

theorem exists_ne_zero_algPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      algPart H ϑ = A * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
        p.z := by sorry

open scoped ComplexOrder in

theorem exists_algPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A : ℂ, ∀ ϑ : D.TameChar,
      algPart H ϑ = A * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z
        ∧
      0 < algPart H ϑ := by sorry

open scoped ComplexOrder in

theorem ratio_eq_algPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = algPart H ϑ / algPart H TameChar.one := by sorry

open scoped ComplexOrder in

@[simp]
lemma integralAlgebraicPart_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ≠ 0 := by sorry

lemma exists_integralAlgebraicPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z := by sorry

lemma ratio_eq_integralAlgebraicPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one := by sorry

lemma ratio_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by sorry

lemma star_ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) :
    star (p.ratio ϑ s) = p.ratio ϑ s := by sorry

lemma ratio_ne_zero_and_real (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) :
    p.ratio ϑ s ≠ 0 ∧ star (p.ratio ϑ s) = p.ratio ϑ s := by sorry

end New.Data.CriticalPair

namespace New

open Fintype Finset Matrix Complex Space SiegelWeil Rows WeilData

section

variable {E m : Type} [Field E] [CMType E] [WeilData E] [Fintype m] [DecidableEq m]
  (X : LValueData E m)

lemma LValueData.formAction_trivialLift (s : X.descentPair.ChosenGL Unit) :
    X.descentPair.formAction s X.trivialLift = X.trivialLift := by sorry

end

namespace Data.CriticalPair

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

theorem exists_ofAlgForm_trivialLift_eq_smul_lift (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ∃ c : ℂ, c ≠ 0 ∧
      ofAlgForm (lValueData H ϑ).descentPair.paramV 1 (trivialLift H ϑ).val =
        c • lift (lValueData H ϑ).descentPair.pairThetaKernel
          ((lValueData H ϑ).descentPair.fockDatum
            (highestVector (lValueData H ϑ).descentPair.columnCount
              (lValueData H ϑ).descentPair.paramV))
          fun _ : New.G D.E (lValueData H ϑ).descentPair.signs ↦ 1 := by sorry

theorem formAction_trivialLift (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (s : (lValueData H ϑ).descentPair.ChosenGL Unit) :
    (lValueData H ϑ).descentPair.formAction s (trivialLift H ϑ) = trivialLift H ϑ := by sorry

end Data.CriticalPair

end New

namespace New.Data

open Finset Exchange

variable {P : Parameters} {D : Data P}

lemma IsRegularFamily.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ) (h_height : HeightLe c y)
    (hc : c ≤ c') (hy : ∀ ι : PrimePadicIso, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).normQ ^ k * y ι) :
    HeightLe c' y' := by sorry

def CriticalPair.lowerPoint (p : D.CriticalPair) (z : ℕ) : CriticalPair D :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by sorry

lemma CriticalPair.ratio_lowerPoint (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) {z : ℕ}
    (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by sorry

lemma CriticalPair.lValueProd_eq_mul_prod_ratio_sq (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by sorry

end New.Data
