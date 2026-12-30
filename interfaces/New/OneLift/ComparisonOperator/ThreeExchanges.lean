import Lib.SiegelWeil.Reproduction
import New.Determinant.Exchange.ExplicitMatching
import New.OneLift.ComparisonOperator.FirstFactors

noncomputable section

namespace New.Data

open WeilData

variable {P : Parameters} (D : Data P)

def signPoint (s : ℤˣ) : ℕ := if s = 1 then D.m else D.m / 2

def mainPairPoint : ℕ := 7 * (D.m / 2) + D.k / 2

lemma k_add_six_le_t : D.k + 6 ≤ D.t := by sorry

lemma signPoint_mem_Icc (s : ℤˣ) : D.signPoint s ∈ Set.Icc 1 D.t := by sorry

lemma mainPairPoint_mem_Icc : D.mainPairPoint ∈ Set.Icc 1 D.t := by sorry

lemma k_add_t_add_one_le_liftWeight (j : ℕ) (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by sorry

variable {D} (j : D.LiftIndex)

lemma liftWeight_le_four_mul_b (v : D.Φ) : D.liftWeight j v ≤ 4 * D.b := by sorry

lemma exponent_add_mainPairPoint_le_liftWeight (v : D.Φ) :
    j + (D.t - 11 * D.m - 1) / 2 + D.mainPairPoint ≤ D.liftWeight j v := by sorry

lemma chiMLocal_zpow_eq_one_of_not_isChosen (n : ℤ) (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) :
    (D.chiMLocal ^ n) w = 1 := by sorry

noncomputable def exchangePair : Option ℤˣ → D.CriticalPair
  | none =>
    let n : ℕ := j + (D.t - 11 * D.m - 1) / 2
    have h_le (v : D.Φ) : n + D.mainPairPoint ≤ D.liftWeight j v :=
      exponent_add_mainPairPoint_le_liftWeight j v
    { character := D.untwistedLiftChar j * upsilonU1 ^ n
      negWeight v := D.liftWeight j v - n
      tamePart := D.chiMLocal ^ (j : ℤ)
      z := D.mainPairPoint

      hasWeight := ((D.untwistedLiftChar_hasWeight j).mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
        have hn_le : n ≤ D.liftWeight j v := le_self_add.trans (h_le v)
        omega
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen j
      z_mem := D.mainPairPoint_mem_Icc
      le_negWeight v := Nat.le_sub_of_add_le' (h_le v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (liftWeight_le_four_mul_b j v) }
  | some s =>
    { character := (upsilonU1 ^ D.signPoint s)⁻¹ * D.chiM ^ ((s : ℤ) * j)
      negWeight _ := D.signPoint s
      tamePart := D.chiMLocal ^ ((s : ℤ) * j)
      z := D.signPoint s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (D.signPoint s)).inv.mul (D.chiM_hasWeight.zpow (s * j))
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen ((s : ℤ) * j)
      z_mem := D.signPoint_mem_Icc s
      le_negWeight _ := le_rfl
      negWeight_le v := by
                have h_le : D.signPoint s ≤ D.liftWeight j v := by
                  grind [D.signPoint_mem_Icc s, D.k_add_t_add_one_le_liftWeight j v]
                exact (Nat.mono_cast h_le).trans (liftWeight_le_four_mul_b j v) }

noncomputable def heckeValueProd (ϑ : D.Twist) : ℂ :=
  ∏ i : Option ℤˣ, (Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
    ((exchangePair j i).character * ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (exchangePair j i).z : ℝ)

end New.Data

namespace New.Rows

section Carrier

open Matrix MeasureTheory WeilData Exchange Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

lemma exists_mul_stdClassSum_modKernelStdSpace_eq_one {m : ℕ} [NeZero m] (hm_even : Even m)
    (k : InfinitePlace E → ℕ) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ → ∃ γ : ℂ,

        ‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧

        ∀ g : G E 1, γ * stdClassSum (stdLevel E (Fin m))
          (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
            (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
            (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) g) = 1 := by sorry

lemma exists_stdClassSum_modKernelStdSpace_neg_eq_one {m : ℕ} [NeZero m] :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ (𝔪 : Modulus E) (c : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ) (γ : ℂ),
      (∀ g : G E (1 : Fin m → ℤˣ), γ * stdClassSum (stdLevel E (Fin m))
        (modKernelStdSpace (stdSpace E (Fin m)) c⁻¹ c⁻¹ 𝔪
          (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ⁻¹ z.det) 1 g) = 1) →
      ∀ y : G E (-1 : Fin m → ℤˣ), star γ * stdClassSum (stdLevel E (Fin m))
        (fun h : Gf E (Fin m) ↦ n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
            (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ z.det) 1 y h) = 1 := by sorry

lemma exists_mul_stdClassSum_eq_carrierForm {m : ℕ} [NeZero m] (hm_even : Even m) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 c 0 χ → ∃ γ : ℂ,

        ‖γ‖ ^ 2 = C / (lValueProd 𝔪.places (c⁻¹ * upsilonU1 ^ m) m *
          lValueProd 𝔪.places (c * upsilonU1 ^ (m / 2)) (m / 2)) ∧

        ∀ x : G E (1 ⊕ᵥ -1), γ * stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m c h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) c 𝔪
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) 𝔪.ResidueRing ↦ χ y.det)
              1 x h) = carrierForm E m x := by sorry

end Carrier

section CarrierProperties

open Exchange Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
    {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :

    (∀ N : RingOfIntegers E, carrierForm E m ∈ rapidOfLevel (signedSpace E (1 ⊕ᵥ -1)) N) ∧

    ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧
      IsAdelicHol o (fun _ : InfinitePlace E ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by sorry

omit [WeilData E] in

lemma fockInner_realPairWeil_variableMinor_pow_eq_self {m : ℕ} [NeZero m]
    (u : GInf E (-1 : Fin m → ℤˣ)) :
    let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
      Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
    Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v := by sorry

lemma carrierForm_ne_zero {m : ℕ} [NeZero m] : carrierForm E m ≠ 0 := by sorry

end CarrierProperties

end New.Rows

namespace New.Data

section LineIdentity

open Function Fintype Matrix Rows WeilData Sum Additive
variable {P : Parameters} {D : Data P}

open NumberField (InfinitePlace)

private lemma carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    (carrierChar j)⁻¹ / twistedChiMPow ϑ.toTameChar j * upsilonU1 ^
      (2 * D.m + D.m + D.mainPairPoint) =
      ϑ.toAutChar⁻¹ / (D.untwistedLiftChar j * upsilonU1 ^ (j.val + (D.t - 11 * D.m - 1) / 2)) := by sorry

private lemma twistedChiMPow_inv_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    (twistedChiMPow ϑ.toTameChar j)⁻¹ * upsilonU1 ^ D.m =
      ϑ.toAutChar⁻¹ / ((upsilonU1 ^ D.m)⁻¹ * D.chiM ^ j.val) := by sorry

private lemma twistedChiMPow_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    twistedChiMPow ϑ.toTameChar j * upsilonU1 ^ (D.m / 2) =
      ϑ.toAutChar / ((upsilonU1 ^ (D.m / 2))⁻¹ / D.chiM ^ j.val) := by sorry

variable (ϑ : D.Twist) (j : D.LiftIndex)

abbrev enlargedSpace : Space D.E (FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  ((D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum
    (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum (stdSpace D.E D.FlatIndex)

abbrev enlargedPoint (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) :
    New.G D.E (n := FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  .sum (.sum (g, 1), (1, i.rowChoice.classRep))

def signOrder : (Fin (D.posRank j) ⊕ AddedIndex j) ⊕ Fin D.m ≃ D.CarrierIndex ⊕ FirstFactorIndex
  j :=
  .ofBijective
    (regroupEquiv j ∘ Sum.map (D.rowIndexOfNumber ∘ Fin.val) inr ⊕ᵥ inr ∘ inl ∘ negIndex j) <| by

    simp [↓card_rowIndex, ↓bijective_iff_injective_and_card, Injective, rowIndexOfNumber, negIndex,
      regroupEquiv]

    grind [Equiv.injective]

lemma signs_eq_blockSigns_signOrder :
    (1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1) = blockSigns (signOrder j) := by sorry

def invariantTraceChar (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
  (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  ∑ γ : GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing,
    traceChar Λ (x.map (forgetTwist ϑ.toTameChar) * γ.val)

lemma invariantTraceChar_mul
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing)
    (γ : GL D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
    invariantTraceChar ϑ j Λ (x * γ.val) = invariantTraceChar ϑ j Λ x := by sorry

abbrev twistedChiMod : MulChar (D.twistModulus ϑ 2).ResidueRing ℂ :=
  (D.twistModulus ϑ 2).charOfTamePart (D.liftTamePart ϑ j)

def thirdExchangeKernel (i : ChoiceIndex j) (g : New.G D.E (D.signsW j))
    (Ψ : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing → ℂ)
    (h' : Gf D.E D.CarrierIndex) (h : Gf D.E (FirstFactorIndex j)) : ℂ :=
  modKernelStdSpace ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j))
    (twistedChiMPow ϑ j * carrierChar j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2) Ψ
    (renameRowsCols id (signOrder j ∘ inl)
      (stackedDetProd (posEquiv j) (constantRows j i.rowChoice (D.shortRows i.rowChoice))))
    (.sum ((1, h'), enlargedPoint j i g)) h

def thirdExchangeLeftSide (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) : ℂ :=
  stdClassSum (stdLevel D.E D.CarrierIndex) fun h' ↦ carrierCoeff D.m (twistedChiMPow ϑ j) h' *
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g (fun x ↦
      twistedChiMod ϑ j x.toCols₂.det *
        invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h')

lemma firstFactorChar_mul_upsilonU1_pow :
    firstFactorChar ϑ j * upsilonU1 ^ D.m = twistedChiMPow ϑ j * carrierChar j := by sorry

lemma isTameFor_twistedChiMPow_mul_carrierChar :
    Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j * carrierChar j)
      (fun τ : InfinitePlace D.E ↦ card (Fin D.m) - card (DetIndex j τ)) (twistedChiMod ϑ j) := by sorry

lemma matchedPoly_constantRows (i : D.RowChoice) :
    matchedPoly (.refl (Fin (2 * D.m) ⊕ Fin D.m)) (signOrder j) (constantRows j i (D.shortRows i)) =
      renameRowsCols inr id (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id
        (pairedDetProd
          (fun (τ : InfinitePlace D.E) (r : D.FlatIndex) (c : Fin (2 * D.m)) ↦ .X ⟨τ, r, inl c⟩)
          fun (τ : InfinitePlace D.E) (k : Fin D.reducedHalfGap) ↦
            ((D.shortRows i).map (Φ τ)).submatrix (i.rows τ k) id)) := by sorry

seal Finset.prod in

lemma integral_carrierForm_mul_eq_card_mul_choiceFn (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) :
    ∫ x : New.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
      modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (enlargedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
        (D.twistModulus ϑ 2) (invariantTraceChar ϑ j i.matrix)
        (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id (pairedDetProd
          (fun (τ : InfinitePlace D.E) (r : D.FlatIndex) (c : Fin (2 * D.m)) ↦ .X ⟨τ, r, inl c⟩)
          fun (τ : InfinitePlace D.E) (k : Fin D.reducedHalfGap) ↦
            ((D.shortRows i.rowChoice).map (Φ τ)).submatrix (i.rowChoice.rows τ k) id))
        x (enlargedPoint j i g) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure =
      card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) * choiceFn j i g := by sorry

lemma exists_mul_thirdExchangeLeftSide_eq_choiceFn : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide ϑ j i g = choiceFn j i g := by sorry

def productDatum {a : Type} [Fintype a]
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl)
      (x.toCols₂.submatrix id (inl ∘ inl)) *
    if FixesColsOff (r := D.RowIndex) (.trans .inl .inl) x.toCols₂ then
      invariantTraceChar ϑ j Λ x.toCols₁ else 0

seal Finset.univ in

lemma stdClassSum_thirdExchangeKernel_productDatum {a : Type} [Fintype a]
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing) (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) (h : Gf D.E (FirstFactorIndex j)) :
    stdClassSum (stdLevel D.E D.CarrierIndex) (fun h' : Gf D.E D.CarrierIndex ↦ carrierCoeff D.m
      (twistedChiMPow ϑ j) h' * thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h' h) =
    modKernelStdSpace (D.spaceW j) (D.descentPair ϑ j).charW (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2)
      (columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl))
      (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
        (untwistedDescentPair j).colsPlus
        (leftSideSeries ϑ j i h)) g h := by sorry

seal Finset.prod in

lemma stdClassSum_thirdExchangeKernel_eq_productDatum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) (h' : Gf D.E D.CarrierIndex) :
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g
      (fun x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
        (D.twistModulus ϑ 2).ResidueRing ↦
        twistedChiMod ϑ j x.toCols₂.det *
          invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h') =
    stdClassSum (rowFixingLevel (D.levelPlaces ϑ) w (r := D.RowIndex) (.trans .inl .inl))
      (thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h') := by sorry

lemma thirdExchangeLeftSide_eq_kernelClassSum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) :
    thirdExchangeLeftSide ϑ j i g = kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) w
      (.trans .inl .inl)
      (leftSideSeries ϑ j i) g := by sorry

end LineIdentity

section NaturalFormHolomorphic

open Matrix Rows Function
open NumberField (InfinitePlace)
variable {P : Parameters} {D : Data P} {j : D.LiftIndex}

lemma goodForms_mem_rapidOfLevel (F : D.goodForms (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : New.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by sorry

lemma polyVector_letterPoly_mem_holomorphicData (ξ : WeylIndexFamily
    (fun _ : InfinitePlace D.E ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
    Fock.polyVector (realSigns D.E (homSigns (D.signsW j) (1 : FirstFactorIndex j → ℤˣ)))
        (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
          (untwistedDescentPair j).colsPlus ξ) ∈
      holomorphicData (D.signsW j) 1 (orderW j) (conjHolomorphicWeight j - kernelWeight j)
        (fun _ : InfinitePlace D.E ↦ Exchange.negCount (D.signsW j))
        fun τ : InfinitePlace D.E ↦ firstFactorCharExp j + -D.liftWeight j τ := by sorry

lemma exists_choiceFn_eq_mul_kernelClassSum (i : ChoiceIndex j) :
    ∃ c : ℂ, choiceFn j i = fun g : New.G D.E (D.signsW j) ↦
      c * kernelClassSum (D.descentPair (1 : D.Twist) j) (firstFactorChar (1 : D.Twist) j) i.matrix
        (.trans .inl .inl) (leftSideSeries (1 : D.Twist) j i) g := by sorry

lemma mul_choiceFn_mem_rapidOfLevel (F : D.goodForms (D.spaceW j)) (i : ChoiceIndex j) :
    (F : New.G D.E (D.signsW j) → ℂ) * choiceFn j i ∈ rapidOfLevel (D.spaceW j) (D.piM ^ 2) := by sorry

lemma isAdelicHol_choiceFn (i : ChoiceIndex j) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j - kernelWeight j) (choiceFn j i) := by sorry

end NaturalFormHolomorphic

end New.Data

end
