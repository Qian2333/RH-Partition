import Lib.DiscreteSeries.Bruhat.ComplexPlace
import New.OneLift.ComparisonOperator.ThetaKernelEstimates
import New.OneLift.ComparisonOperator.ThreeExchanges

namespace New.Data

section NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

theorem negIndex_posRowIndex_injective_and_padSigns :
    ((negIndex j).Injective ∧ ∀ h : ℕ, (posRowIndex j h).Injective) ∧
    (∀ a : Fin D.m, padSigns j (negIndex j a) = -1) ∧
    ∀ (h : ℕ) (a : Fin (2 * D.m)), padSigns j (posRowIndex j h a) = 1 := by sorry

theorem exists_datum_norm_modKernel_sub_polyMatrixCoeff_le {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space D.E n s) (V' : Space D.E n' s') (h_rank : card n ≤ D.t) (h_rank' : card n' ≤ D.t)
    {χ χ' : AutChar D.E} {γ e : D.Φ → ℤ} {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (D.Φ × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : D.Φ × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    (hd : d ≤ D.b * √D.b) {g : New.G D.E s} {g' : New.G D.E s'}
    (h_min : (D.b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    ∃ Ψ : Matrix n' n (D.untwistedModulus 2).ResidueRing → ℂ, ∀ (h : GInf D.E s) (h' : GInf D.E s'),
      ‖modKernel V V' χ χ' (D.untwistedModulus 2) Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * nStar D) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by sorry

lemma paddedMinorProd_mem_supported :
    paddedMinorProd j ∈ supported ℂ
      {p | realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j)) p = 1} := by sorry

lemma maxOpNorm_sum_one_le (y : GInf D.E (D.signsW j)) :
    maxOpNorm (G.sum ((y, 1), (1 : New.G D.E (-1 ⊕ᵥ 1 : PadIndex j → ℤˣ)))).1 ≤ maxOpNorm y := by sorry

lemma polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded (γ e : D.Φ → ℤ) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) 1 1 ≠ 0 ∧
    ∃ B : ℝ, ∀ (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) (h' : GInf D.E (padSigns j)),
      ‖polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) h h'‖ ≤ B := by sorry

lemma exists_eval_smul_paddedMinorProd : ∃ d : ℕ, d ≤ D.b * √D.b ∧
    ∀ (r : ℝ) (y : D.Φ × (D.RowIndex ⊕ PadIndex j) × D.CarrierIndex → ℂ),
      (paddedMinorProd j).eval (r • y) = r ^ d * (paddedMinorProd j).eval y := by sorry

variable (D) in

def flatKernelWeight (_ : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ -D.reducedHalfGap) ⊕ᵥ fun _ ↦ 6 * D.m + 1

noncomputable def holomorphicWeight (w : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ D.reducedHalfGap) ⊕ᵥ fun _ ↦ card (DetIndex j w) + D.r + 2 * D.m

noncomputable def antiholomorphicWeight (w : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ 0) ⊕ᵥ fun _ ↦ card (DetIndex j w) + card (FirstFactorIndex j) + 2 * D.m

lemma polyMatrixCoeff_paddedMinorProd (γ : D.Φ → ℤ) (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      h 1 =
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      1 1 * holMinorsPi (1 ⊕ᵥ -1) (holomorphicWeight j) h *
        starRingEnd ℂ (holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h) := by sorry

lemma flatKernelWeight_antiholomorphicWeight_bounds (o : D.CarrierIndex → ℤ) :
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (flatKernelWeight D w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (flatKernelWeight D w) (300 * nStar D)) ∧
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (antiholomorphicWeight j w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (antiholomorphicWeight j w) (300 * nStar D)) ∧
    ∀ (w : D.Φ) (i : D.CarrierIndex), |(antiholomorphicWeight j w i : ℝ)| ≤ 5 * D.b := by sorry

lemma carrierChar_hasWeight_sub_card :
    (carrierChar j).HasWeight (fun w : D.Φ ↦ D.m - card (DetIndex j w)) 1 := by sorry

variable (D) in

lemma exists_isPeak_carrierForm {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_hol : IsAdelicHol o (fun _ : D.Φ ↦ 0 ⊕ᵥ 3 * D.m) (carrierForm D.E D.m)) :
    ∃ g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), IsPeak (carrierForm D.E D.m) g₁ ∧
      (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := by sorry

noncomputable abbrev paddedSpace : Space D.E (D.RowIndex ⊕ PadIndex j) (padSigns j) :=
  (D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))

lemma firstMinimum_le_paddedSpace (g : New.G D.E (D.signsW j)) :
    ((D.spaceW j).move g).firstMinimum ≤ ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by sorry

lemma exists_sum_choiceFn_eq_integral {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)))
    (g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ))
    (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing → ℂ) :
    ∃ c : ChoiceIndex j → ℂ, ∀ g : New.G D.E (D.signsW j),
      ∑ i : ChoiceIndex j, c i * choiceFn j i g =
      ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), carrierForm D.E D.m (g₁ * (h, 1)) *
        modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
          (D.untwistedModulus 2) Ψ (paddedMinorProd j) (g₁ * (h, 1)) (G.sum (g, 1)) *
        holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h := by sorry

variable (D) in

lemma inv_pow_twenty_mul_pow_nStar :
    (D.b ^ (20 * nStar D))⁻¹ * D.b ^ nStar D = (D.b ^ (19 * nStar D))⁻¹ := by sorry

lemma inv_pow_le_firstMinimum_mul {g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)}
    {g : New.G D.E (D.signsW j)}
    (h_g₁ : (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum)
    (h_g : (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum) :
    (D.b ^ 13)⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum *
      ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by sorry

lemma card_carrierIndex_le_and_card_sum_padIndex_le :
    card D.CarrierIndex ≤ D.t ∧ card (D.RowIndex ⊕ PadIndex j) ≤ D.t := by sorry

lemma integral_mul_polyMatrixCoeff_paddedMinorProd {o : D.CarrierIndex → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    {f : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) → ℂ}
    (hf : IsHolOfWeight (1 ⊕ᵥ -1) o (fun _ : D.Φ ↦ (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ)) f)
    (γ : D.Φ → ℤ)
    (h_int : MeasureTheory.Integrable fun h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) ↦ f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h) :
    ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h =
    (∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h‖ ^ 2 : ℝ) * (f 1 *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) 1 1) := by sorry

theorem exists_choiceFn_approx : ∃ (F₀ : GInf D.E (D.signsW j) → ℂ) (C : ℝ),
    F₀ 1 ≠ 0 ∧
    (∀ h : GInf D.E (D.signsW j), ‖F₀ h‖ ≤ C) ∧
    ∀ g : New.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum →
      ∃ c : ChoiceIndex j → ℂ, ∀ h : GInf D.E (D.signsW j),
        ‖∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1)) - F₀ h‖ ≤
          2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * nStar D) := by sorry

end NaturalFormNear

section Separation

open ComplexConjugate Parameters Rows Submodule WeilData Finset Fintype Fock DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

noncomputable def thetaKernelPairing (ζ : D.SecondFactorClasses →
      WeylIndexFamily (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ)
    (g : New.G D.E (D.signsW j)) : ℂ :=
  ∑ c : D.SecondFactorClasses,
    modKernelStdSpace (D.spaceW j) (untwistedDescentPair j).charW (upsilonU1 ^ (D.m / 2 - j : ℤ))
    (D.untwistedModulus 2) (Pi.single (inclMatrix (D.untwistedModulus 2).ResidueRing .inl) 1)
    (letterPoly (D.signsW j) (untwistedDescentPair j).numbering (-1)
      (untwistedDescentPair j).colsMinus
      (star (ζ c))) g c.out

variable {j}

lemma isAdelicHol_star_goodForms (F : D.goodForms (D.spaceW j)) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j) fun g : New.G D.E (D.signsW j) ↦
      star ((F : New.G D.E (D.signsW j) → ℂ) g) := by sorry

seal Finset.sum in

lemma integral_mul_sum_choiceFn_eq_zero (F : D.goodForms (D.spaceW j))
    (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
        WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0)
    (h_int : MeasureTheory.Integrable (holMinorsPi (D.signsW j) (kernelWeight j)))
    (c : ChoiceIndex j → ℂ) (g : New.G D.E (D.signsW j)) :
    ∫ h : GInf D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) (g * (h, 1)) *
      (∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1))) *
      holMinorsPi (D.signsW j) (kernelWeight j) h = 0 := by sorry

theorem eq_zero_of_integral_choiceFn_thetaKernelPairing (F : D.goodForms (D.spaceW j))
    (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
        WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0) :
    F = 0 := by sorry

end Separation

end New.Data
