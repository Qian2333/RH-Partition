import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.Congruences.Selmer.AuxiliaryPrimes
import New.OneLift.ComparisonOperator.ThreeExchanges
import New.OneLift.HeckeValues.AlgebraicPartIntegrality
import New.OneLift.HeckeValues.PeriodAtOne
import New.OneLift.HeckeValues.TwistedRatio

open New Matrix Finset Complex Rows WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P}

open scoped Classical in

structure IsTwistMeasure (p : D.CriticalPair) (I : Finset ℕ) (m : ℕ) (F : D.TameChar → ℂ) :
  Prop where

  apply_one_ne_zero : F TameChar.one ≠ 0

  isIntegralMeasure : ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F

  apply_insert : ∀ (ϑ ϑ' : D.TameChar) (v : FinPlace D.E), v ∉ ϑ.Q → ϑ'.Q = insert v ϑ.Q →
    ϑ'.toAutChar = ϑ.toAutChar → ϑ'.tamePart = ϑ.tamePart →
    F ϑ' = F ϑ * ∏ l ∈ I, ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ l)

  apply_twist : ∀ ϑ : D.Twist, F ϑ = F TameChar.one * (ϑ.normQ ^ m * p.ratio ϑ ^ (m + 1))

lemma tamePart_mul_tamePart_apply_eq_one_of_notMem (p : D.CriticalPair) (ϑ : D.TameChar) :
    ∀ w ∉ (D.twistModulus ϑ 2).places, (p.tamePart * ϑ.tamePart) w = 1 := by sorry

open scoped Classical in

lemma integralAlgebraicPart_insert {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (H : p.HasLiftRank n) {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar) :
    integralAlgebraicPart H ϑ' = integralAlgebraicPart H ϑ * ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ p.z) := by sorry

theorem isTwistMeasure_integralAlgebraicPart {p : D.CriticalPair} {n : Type} [Fintype n]
    [DecidableEq n] (H : p.HasLiftRank n) :
    p.IsTwistMeasure {p.z} 0 (integralAlgebraicPart H) := by sorry

lemma hasWeight_mul_upsilonU1 (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight
      (fun τ : D.Φ ↦ -((p.negWeight τ - 1 : ℕ) : ℤ)) (p.tamePart * ϑ.tamePart) := by sorry

lemma exists_mul_norm_sq_detPeriod_eq {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ C : ℝ, ∀ ϑ : D.Twist,
      detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
        (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart) ≠ 0 ∧
        C ≠ 0 ∧
        C * ‖detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
            (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart)‖ ^ 2 =
          Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
            (p.character * ϑ.toAutChar)⁻¹ 1 := by sorry

open scoped Classical in

lemma detPeriod_mul_upsilonU1_insert {p : D.CriticalPair} {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar)
    (hψ : ϑ'.tamePart = ϑ.tamePart) :
    detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1) (fun τ : D.Φ ↦ p.negWeight τ - 1)
        (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart) =
      SiegelWeil.qPochhammer v.q 2
          ((p.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ *
        detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart) := by sorry

lemma exists_isIntegralMeasure_norm_sq_detPeriod (p : D.CriticalPair) :
    ∃ N ≠ (0 : ℂ), ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦
      ‖D.chosenGroupOrder * N *
        detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart)‖ ^ 2 := by sorry

open scoped Classical in

theorem exists_isTwistMeasure_of_z_eq_one {p : D.CriticalPair} (h_ram : p.IsRamified)
    (hz : p.z = 1) :
    ∃ F : D.TameChar → ℂ, p.IsTwistMeasure {0, 1} 1 F := by sorry

theorem exists_isTwistMeasure {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ F : D.TameChar → ℂ,
      (∀ H : p.HasLiftRank (Fin (2 * p.z)), F = integralAlgebraicPart H) ∧
      p.IsTwistMeasure (if p.z = 1 then {0, 1} else {p.z}) (if p.z = 1 then 1 else 0) F := by sorry

end New.Data.CriticalPair

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

lemma coprime_prod_q_of_isAuxiliary {I : Finset (FinPlace D.E)}
    (hI : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.M * D.N).Coprime (∏ w ∈ I, w.q) := by sorry

@[simp]
noncomputable def tameCharOfAuxiliary (I : Finset (FinPlace D.E))
    (hI : IsAuxiliary (badPlaces D ℓ) I) (χ : tameChars I) :
    D.TameChar where
  toAutChar := χ.1.1
  Q := I
  tamePart := χ.1.2
  hasWeight := χ.2.1
  tamePart_eq_one := χ.2.2
  star_notMem := by grind
  coprime := (coprime_prod_q_of_isAuxiliary hI).2

variable [PadicIso ℓ]

lemma invAvatar_eq_of_artinMap_eq {τ : D.TameChar} {x : (𝔸f D.E)ˣ} {g : AbsGal D}
    (hx : artinMap (AbsGal D) x = g) :
    τ.invAvatar g = ιℓ (τ.toAutChar.baseChange.finPart x)⁻¹ := by sorry

lemma exists_tameChar_invAvatar_eq {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    {ψ : Gal(Ω/D.E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing D.E ℓ) I ψ) :
    ∃ τ : D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar := by sorry

end New.Selmer
