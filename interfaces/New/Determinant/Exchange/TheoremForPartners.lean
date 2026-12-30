import Lib.Weil.DualPair.Flip
import New.Determinant.Exchange.RealVectors
import New.Determinant.Exchange.VanishingDescends

noncomputable section

namespace New.Exchange

section ExchangeCore

open Matrix MeasureTheory NumberField Fintype Fock CoordChange Weil Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] {n r b : Type} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}

variable (E s u) in

abbrev adjointCoords : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) :=
  flipCoords (E := E) (s := s) star_normNegOne_mul_self (t := u) rfl

lemma adjointCoords_finEquiv_apply (x : b × n → 𝔸f E) (i : n × b) :
    (adjointCoords E s u).finEquiv x i = (normNegOne (E := E) : Ô E) * star (x i.swap) := by sorry

def adjointDatum (y : PairFock E u s) : PairFock E s (-u) := (adjointCoords E s u).realMap y

lemma IsSchwartzVector.adjointDatum {y : PairFock E u s} (hy : IsSchwartzVector y) :
    IsSchwartzVector (adjointDatum y) := by sorry

lemma neg_mem_flipSpace_Gamma_iff (U : Space E b u) (g : G E u) :
    G.neg g ∈ (flipSpace U).Γ ↔ g ∈ U.Γ := by sorry

lemma _root_.New.AreMatched.right_eq_pow_mul_apply_smul {R : Type} [CommRing R] {O : Subring R}
    {σ : b ⊕ r ≃ n} {χ : MulChar R ℂ} {Φ : Matrix r n R → ℂ} {Ψ : Matrix n b R → ℂ}
    (h : AreMatched O σ χ Φ Ψ) (ε : Oˣ) (X : Matrix n b R) :
    Ψ X = χ ε ^ card b * Ψ ((ε.val : R) • X) := by sorry

lemma exists_localDatum_adjointDatum_eq_smul (W : Space E n s) (U : Space E b u) (σ : b ⊕ r ≃ n)
    {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        localDatum W (flipSpace U) (adjointDatum y)
            (fun x : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ xᵀ) 𝔠.readsAt.star =
          a • (adjointCoords E s u).map (localDatum U W y Ψ 𝔠.readsAt) := by sorry

lemma exists_mul_thetaSmall_adjointDatum_eq_mul_integral (W : Space E n s) (U : Space E b u)
    (σ : b ⊕ r ≃ n)
    (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        ∀ g : G E s,
        (rankTwist 𝔠.character⁻¹ n).val g.det * thetaSmall W (flipSpace U) 𝔠 (adjointDatum y) Ψ g =
          d * ∫ h : G E u, pairTheta U W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
            (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by sorry

lemma thetaLarge_eq_smul_of_areMatched (W : Space E n s) (V : Space E r t) (U : Space E b u)
    (σ : b ⊕ r ≃ n) (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {v : PairFock E s t} {y : PairFock E s u} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y)
    {c : ℂ}
    (h_std : ∀ z : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O z →
      thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar z) = c • thetaSmall W U 𝔠 y
        (stdColDatum 𝔠.semilocalChar z))
    {Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ) :
    Ψ ∈ schwartzBruhat HasLeftInv ∧ thetaLarge W V 𝔠 v Φ = c • thetaSmall W U 𝔠 y Ψ := by sorry

lemma exists_rowColExchangeIdentity_of_even_rank (W : Space E n s) (U : Space E b u)
    (μ : InfinitePlace E → ℤ) (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E s u}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount u + negCount s = card b + negCount t) (h_even : 2 ∣ card n) :
    ∃ v : PairFock E s t, RowColExchangeIdentity W V U μ σ v y
      fun 𝔠 : SplitTameChar E μ ↦ equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z := by sorry

lemma exchange_of_matches (W : Space E n s) (U : Space E b u) (μ : InfinitePlace E → ℤ)
    (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E u s}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount s = negCount t + negCount u) (h_even : 2 ∣ card n) :
    ∃ (C : ℝ) (v : PairFock E s t), IsSchwartzVector v ∧ ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ n
      ∃ c : ℂ,

        C * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (card r - card n / 2) * equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z ∧

        ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
          (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
          IsLocallyConstant Ψ → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ → ∀ g : G E s,
          thetaIntegral W V γ 1 (localDatum W V v Φ 𝔠.readsAt) g =
            c * ∫ h : G E u, pairTheta U W γ γ (localDatum U W y Ψ 𝔠.readsAt) (h, g)
              ∂U.quotMeasure := by sorry

end ExchangeCore

section EqualRankValue

open MeasureTheory NumberField Fintype Space Equiv Fock MixedModel Heisenberg OrthogonalSum

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

lemma integral_thetaOnRealData_eq_zero (W : Space E n s) {μ : InfinitePlace E → ℤ}
    {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E s s, IsSchwartzVector v → ∀ g : G E s,
      thetaLarge W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0)
    {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ} (V : Space E r t)
    {w : PairFock E s (Sum.elim t s)} (hw : IsSchwartzVector w) (β : AutChar E) (f : 𝒮 (W.hom V))
    (x : Matrix r n (𝔸 E)) (g : G E s) (y : G E t) :
    ∫ l : G E s, thetaOnRealData W (V.sum W) (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n * β)
      (boxProd (homSigns_sum_target signs_comp_refl) f
        (namedVector W W (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
      (Matrix.fromRows x 0) (g, G.sum (y, l)) w ∂W.quotMeasure = 0 := by sorry

omit [WeilData E] in

lemma isSchwartzVector_realPairWeil {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ}
    (γ γ' : InfinitePlace E → ℤ) (p : GInf E s × GInf E t) {v : PairFock E s t}
    (hv : IsSchwartzVector v) : IsSchwartzVector (realPairWeil γ γ' p v) := by sorry

variable {m : Type} [Fintype m] [DecidableEq m]

set_option synthInstance.maxSize 512 in

lemma thetaLargeVanishes_of_equalRankThetaRatio_eq_zero {μ : InfinitePlace E → ℤ}
    (hm : 2 ∣ card m) {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v → equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v = 0) :
    ThetaLargeVanishes 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm := by sorry

lemma exists_equalRankThetaRatio_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1) (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v ≠ 0 := by sorry

lemma eq_mul_of_integral_pairTheta (J : Space E n 1) (γ : AutChar E) (f : 𝒮 (J.hom J)) {a b c : ℂ}
    (h_target : ∀ g : G E (1 : n → ℤˣ),
      ∫ h : G E (1 : n → ℤˣ), pairTheta J J γ γ f (g, h) ∂J.quotMeasure = a)
    (h_source : ∀ g : G E (1 : n → ℤˣ),
      b = c * ∫ h : G E (1 : n → ℤˣ), pairTheta J J γ γ f (h, g) ∂J.quotMeasure) :
    b = c * a := by sorry

lemma exists_thetaLarge_eq_mul_quotMeasure (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ (B : ℝ) (y : PairFock E (1 : m → ℤˣ) 1), IsSchwartzVector y ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
        B * ‖c‖ ^ 2 = lValueProdInt 𝔠 k * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), thetaLarge J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g =
          c * (stdSpace E Empty).quotMeasure.real Set.univ := by sorry

lemma exists_quotMeasure_mul_eq_mul_integral_pairTheta (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    {y : PairFock E (1 : m → ℤˣ) 1} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y) :
    ∃ (C : ℝ) (ξ : ℂ), ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), (stdSpace E Empty).quotMeasure.real Set.univ * ξ =
          c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J γ γ
            (localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) (h, g) ∂J.quotMeasure := by sorry

lemma exists_equalRankThetaRatio_sq_eq (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ D : ℝ, ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ^ 2 = D := by sorry

lemma exists_equalRankThetaRatio_const_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v =
          C := by sorry

lemma exists_equalRankThetaRatio_add_plane {W : Space E n s} (μ : InfinitePlace E → ℤ)
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (h_even : 2 ∣ card n)
    {v : PairFock E s s} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' s', IsSchwartzVector v' ∧ ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ,
      equalRankThetaRatio W' 𝔠 v' = C * equalRankThetaRatio W 𝔠 v := by sorry

lemma equalRankThetaRatio_eq_of_signs_eq {W : Space E n s} {μ : InfinitePlace E → ℤ}
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {Y : Space E n' s'} (A : Y.Splitting W Unit) [IsBaseAdapted A] (Y₁ : Space E n' s')
    (h_even : 2 ∣ card n') (𝔠 : SplitTameChar E μ) {v : PairFock E s' s'}
    (hv : IsSchwartzVector v) :
    equalRankThetaRatio Y₁ 𝔠 v = equalRankThetaRatio Y 𝔠 v := by sorry

lemma exists_equalRankThetaRatio_eq_const (W : Space E n s) (μ : InfinitePlace E → ℤ) (k : ℕ)
    (h_rank : card n = 2 * k + 2 * negCount s) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 v = C := by sorry

end EqualRankValue

section ExchangeTheorem

open RingHom Fintype Rows Modulus IsLinearMap

lemma spaceChar_mul_spaceChar_eq_iff {E : Type} [Field E] [CMType E] [WeilData E]
    {N : Type} [Fintype N] {α α' ν : AutChar E} {p q : ℕ}
    (h_card : card N = p + q) (h_even : 2 ∣ card N) :
    α.spaceChar p * α'.spaceChar q = ν.baseChange⁻¹ ↔ α * α' = rankTwist ν⁻¹ N := by sorry

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ}
  (W : Space E n s) (V : Space E a t) (V' : Space E b t')

lemma exists_areMatched_modDatum_eq (σ : b ⊕ a ≃ n) {μ : NumberField.InfinitePlace E → ℤ}
    (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
    (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ (𝔪.charOfTamePart 𝔠.tamePart) Φ Ψ) :
    ∃ (Φ' : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ' : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      IsLocallyConstant Ψ' ∧
      AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ' Ψ' ∧
      (∀ x : PairFock E s t, modDatum W V 𝔪 Φ x = localDatum W V x Φ' 𝔠.readsAt) ∧
      ∀ v : PairFock E t' s, modDatum V' W 𝔪 Ψ v = localDatum V' W v Ψ' 𝔠.readsAt := by sorry

lemma exchange_theorem (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t') {e : ℕ}
    (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : Fock.fockSpace (realSigns E (homSigns t' s))} (hv : IsSchwartzVector v) :
    ∃ (C : ℝ) (x : Fock.fockSpace (realSigns E (homSigns s t))),
      IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
        let γ : AutChar E := rankTwist ν⁻¹ n
        ∃ c ≠ (0 : ℂ),

          ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧

          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
            thetaIntegral W V γ 1 (modDatum W V 𝔪 Φ x) g =
              c *
                ∫ h : G E t', pairTheta V' W γ γ (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by sorry

theorem exchange_identity (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t')
    {e : ℕ} (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : PairFock E t' s} (hv : IsSchwartzVector v) :
    ∃ C : ℝ, 0 < C ∧ ∃ x : PairFock E s t, IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
      ∃ c : ℂ,
        ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧
        C * lValueProd 𝔪.places ν e ≠ 0 ∧
        ∀ α α' : AutChar E,
          α.spaceChar (card a) * α'.spaceChar (card b) = ν.baseChange⁻¹ →
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
              thetaIntegral W V (rankTwist ν⁻¹ n) α (modDatum W V 𝔪 Φ x) g =
                c * ∫ h : G E t',
                  pairTheta V' W α' (rankTwist ν⁻¹ n) (modDatum V' W 𝔪 Ψ v) (h, g)
                  ∂V'.quotMeasure := by sorry

end ExchangeTheorem

end New.Exchange

end
