import New.Derivatives.Divisibility.Count
import New.Derivatives.Vacuum.Scale
import New.Derivatives.Vacuum.StandardDataProducts

section JetIntegrality

open NumberField ComplexConjugate

namespace New.Parameters

lemma norm_jet_jetSeries_le_one {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ)
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype)
      (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f))‖ ≤ 1 := by sorry

theorem norm_jet_jetSeries_le_pow {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ) (c : ℂ)
    {Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing} {l : ℕ} (hQ : Q.IsHomogeneous l) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype) (V.jetSeries (c * P.jetScale s) f))‖ ≤
      ‖ιₚ (c / (star (δ : ℂ) * P.d))‖ ^ l := by sorry

end New.Parameters

end JetIntegrality

section StandardDataNormalForm

open NumberField ComplexConjugate Finset Fintype

namespace New.Parameters
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

lemma isIntegralAbove_of_finiteImage_mem (hp_not_dvd : ¬p ∣ P.q₁ s) {y : n → P.E s}
    (hy : finiteImage y ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (i : n) : IsIntegralAbove p (y i) := by sorry

theorem exists_hasNormalForm_jetSeries [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : chiK P.d p ≠ 1) {f : 𝒮 V}
    (hf : f ∈ standardData V 1) {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
        ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by sorry

variable [Fintype n] [DecidableEq n] [PadicPlace p] {n' : Type} [Fintype n'] [DecidableEq n']
  {κ : P.Φ s → ℕ → ℕ}

theorem norm_jet_minorProd_jetSeries_le
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ} (hp_nonsplit : chiK P.d p ≠ 1)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p]))
        ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
          (c * P.jetScale s) f).map ιₚ)‖ ≤
      p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ) := by sorry

theorem norm_schurJet_jetSeries_le_of_charges
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ}
    (hp_nonsplit : chiK P.d p ≠ 1) (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ)
    (h_charge : ∀ e ∈ partnerExponents P.d p,
      IsChargeExponent (P.partner s p e) erasedPlaces chargeExp)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
        (c * P.jetScale s) f) i' i)‖ ≤
      p ^ (fillingCharge chargeExp i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by sorry

end New.Parameters

end StandardDataNormalForm
