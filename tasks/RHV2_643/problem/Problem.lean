import Lib.SiegelWeil.Tower.ConstantTerm
import Lib.SiegelWeil.Tower.FiniteTateIntegral
import Lib.SiegelWeil.Tower.LineGaussSums

noncomputable section

namespace New.Exchange

open MeasureTheory Measure WeilData SemilocalField Space Fintype Real Complex Set

open NumberField (InfinitePlace)

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
  [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] {s : n → ℤˣ} {s' : n' → ℤˣ}
variable {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} {b : Type} {ν : AutChar E}
  (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A]

theorem rankTwist_eq_mul_of_splitting [Fintype b] [DecidableEq b] (A : W'.Splitting W b) :
    rankTwist ν n' = rankTwist ν n * upsilonU1 ^ card b := by sorry

theorem smul_localDatum (c : ℂ) (v : PairFock E s t)
    (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) :
    c • localDatum W V v Φ 𝔠.readsAt = localDatum W V v (c • Φ) 𝔠.readsAt := by sorry

theorem pairWeil_stdRowDatum_eq_self [Fintype b] [DecidableEq b]
    {c : AutChar E} {v : PairFock E s t}
    {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)} {k : Gf E r} {f : 𝒮 (W.hom V)} (σ : b ⊕ r ≃ n)
    (hz : IsIntMatrix O z) (hk : k ∈ stdLevel E r)
    (hf : localDatum W V v (stdRowDatum σ 𝔠.semilocalChar z) 𝔠.readsAt = f) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) c (1, (k : G E t)) f = f := by sorry

variable (𝔠) in

abbrev planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) :
    𝒮 (W'.hom V') :=
  localDatum W' V' v (stdRowDatum σ' 𝔠.semilocalChar (y * (adaptedFrame 𝔠.readsAt A).dualI))
    𝔠.readsAt

variable (𝔠 V') in

abbrev planeConstantTerm (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (u : (𝔸 E)ˣ) (g : G E s) : ℂ :=
  ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
    thetaLarge W' V' 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar (y * (adaptedFrame 𝔠.readsAt A).dualI))
    (lineRadical A q * A.levi (Matrix.GeneralLinearGroup.scalar Unit u, g)) ∂radicalMeasure

theorem homSlice_zero_planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) : A.homSlice V' 0 (planeDatum 𝔠 A σ' v y) = 0 := by sorry

local instance : LocallyCompactSpace (maxCompact E t) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.Tower.LargeSideConstantTerm.1382341881._hygCtx._hyg.3", "inst._@.Lib.SiegelWeil.Tower.LargeSideConstantTerm.1382341881._hygCtx._hyg.6", "r", "inst._@.Lib.SiegelWeil.Tower.LargeSideConstantTerm.1382341881._hygCtx._hyg.37", "inst._@.Lib.SiegelWeil.Tower.LargeSideConstantTerm.1382341881._hygCtx._hyg.40", "t"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem integrable_theta_cone [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) (ψ : AutChar E) (β : Bool) {x : ℝ} (hx : 0 < x)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
      (g : G E s) :
    Integrable (fun p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ pairTheta W V ψ ψ
        (localDatum W V (coneIntegrand A X μ β x v p.2) (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)
          (g, p.1))
      (V.quotMeasure.prod (haar.prod haar)) := by sorry

variable (ν) in

def lineValue (f : 𝒮 (W'.hom V')) (g : G E s) (β : Bool) (α : 𝔸 E) (h : G E t)
    (k : maxCompact E t') : ℂ :=
  pairTheta W V (rankTwist ν⁻¹ n) (rankTwist ν⁻¹ n)
    (lineTerm A X β α (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n') (1, k) f)) (g, h)

omit [IsBaseAdapted A] in

theorem theta_lineTerm_levi (hn : 2 ∣ card n) {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n)
    (f : 𝒮 (W'.hom V')) (g : G E s) (β : Bool) (ξ : 𝔸 E) (a : (𝔸 E)ˣ) (h : G E t)
    (k : maxCompact E t') :
    (ideleAbs a ^ (card r + 1) : ℝ) * θ (W.hom V) (lineTerm A X β ξ
        (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
          (A.levi (Matrix.GeneralLinearGroup.scalar Unit u, g), lineLevi X (a, h) * k) f)) =
      ν.baseChange.val (a * u) * lineValue ν A X f g β (ξ * poissonVariable E β (a * u)) h k *
        (ideleAbs (a * u) ^ ((card r - card n / 2 : ℤ) + cond β 1 0 : ℝ) : ℝ) := by sorry

omit [IsBaseAdapted A] in

theorem tsum_lineValue_poisson (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (a : (𝔸 E)ˣ) :
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * a) h k) * ideleAbs a =
      ∑' ξ : Eˣ, lineValue ν A X f g false (toAdele ξ.val * poissonVariable E false a) h k := by sorry

variable (ν) in

def zetaIntegrand (f : 𝒮 (W'.hom V')) (g : G E s) (u : (𝔸 E)ˣ) (x : ℝ)
    (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℂ :=
  ν.baseChange.val (p.1.1 * u) *
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * (p.1.1 * u : (𝔸 E)ˣ)) p.1.2 p.2) *
    (ideleAbs (p.1.1 * u) ^ x : ℝ)

omit [IsBaseAdapted A] in

theorem zetaIntegrand_eq_tsum (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (u a : (𝔸 E)ˣ)
    (β : Bool) (x : ℝ) :
    zetaIntegrand ν A X f g u (cond β x (1 - x)) ((a, h), k) = ∑' ξ : Eˣ,
      ν.baseChange.val (principalAdeleUnit ξ * poissonVariable E β (a * u)) *
        lineValue ν A X f g β (principalAdeleUnit ξ * poissonVariable E β (a * u) : (𝔸 E)ˣ) h k *
        (ideleAbs (principalAdeleUnit ξ * poissonVariable E β (a * u)) ^ x : ℝ) := by sorry

variable [IsBaseAdapted X]

variable (W V 𝔠) in

def stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) :
    PairFock E s t →L[ℂ] ℂ :=
  θ (W.hom V) ∘L pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) (g, h) ∘L
    (W.hom V).integrated.flip (namedVector W V (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)

lemma stdKernelForm_apply (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) (v : PairFock E s t) :
    stdKernelForm 𝔠 W V σ y g h v = pairTheta W V (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n)
      (localDatum W V v (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt) (g, h) := by sorry

lemma integral_stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (v : PairFock E s t) :
    ∫ h : G E t, stdKernelForm 𝔠 W V σ y g h v ∂V.quotMeasure =
      thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem exists_lineValue_eq [Fintype b] [DecidableEq b]
    (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (μ : InfinitePlace E → ℤ) :
    ∃ l : Bool → ℂˣ, ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ ^ 2 = (∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ))⁻¹ ∧
      ∀ (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)), IsIntMatrix O y →
        ∀ (g : G E s) (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
          lineValue 𝔠.character A X (planeDatum 𝔠 A σ' v y) g β (α * scaleIdele E) h k =
            l β * γ * lineFinFactor 𝔠 ϖ.val α.2 *
              stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
                (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v)) := by sorry

variable (𝔠) in

def coneKernel (σ : b ⊕ r ≃ n) (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
    (g : G E s) (β : Bool) (x : ℝ) (p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : ℂ :=
  stdKernelForm 𝔠 W V σ y g p.1 (coneIntegrand A X μ β x v p.2)

abbrev zetaMeasure (V : Space E r t) (t' : r' → ℤˣ) :
    Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
  (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar

variable (𝔠) in

def LineValueFactors (σ : b ⊕ r ≃ n) (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
    (g : G E s) (f : 𝒮 (W'.hom V')) (κ : Bool → ℂ) : Prop :=
  ∀ (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
    lineValue 𝔠.character A X f g β (α * scaleIdele E) h k =
      κ β * lineFinFactor 𝔠 ϖ.val α.2 * stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
        (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v))

abbrev shiftIdele (c : (𝔸f E)ˣ) : (𝔸 E)ˣ := finIdeleIncl c⁻¹ * scaleIdele E

section
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
  (g : G E s) (β : Bool)

theorem coneKernel_eq (x : ℝ) (p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
    coneKernel 𝔠 A X σ v y g β x p =
      stdKernelForm 𝔠 W V σ y g p.1 (lineTermReal A X β p.2.2
          (realPairWeil (targetWeight n' μ) 0 (1, p.2.1.val.1) v)) *
        𝔠.character.baseChange.val (realIdele p.2.2) * (ideleAbs (realIdele p.2.2) ^ x : ℝ) := by sorry

theorem integrable_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    Integrable (coneKernel 𝔠 A X σ v y g β x) (V.quotMeasure.prod (haar.prod haar)) := by sorry

theorem integral_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar) =
      thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β x v p ∂haar.prod haar)
        (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem continuousOn_integral_coneKernel (hv : IsSchwartzVector v) {x₁ : ℝ} (hx₁ : 1 ≤ x₁) :
    ContinuousOn
      (fun x : ℝ ↦ ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar))
      (Icc 1 x₁) := by sorry

end
section
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} {y : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
  {g : G E s} {f : 𝒮 (W'.hom V')} {κ : Bool → ℂ} {c : (𝔸f E)ˣ}

theorem lineValue_zero_of_factor (h_factor : LineValueFactors 𝔠 A X σ v y g f κ) (β : Bool)
    (h : G E t) (k : maxCompact E t') : lineValue 𝔠.character A X f g β 0 h k = 0 := by sorry

theorem baseChange_mul_lineValue_eq_coneKernel_mul (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (β : Bool) (x : ℝ) (α : (𝔸 E)ˣ) (h : G E t) (k : maxCompact E t') :
    let K : (𝔸 E)ˣ := shiftIdele c
    𝔠.character.baseChange.val (α * K) * lineValue 𝔠.character A X f g β (α * K : (𝔸 E)ˣ) h k *
        (ideleAbs (α * K) ^ x : ℝ) =
      coneKernel 𝔠 A X σ v y g β x (h, k, (ideleParts E α).1) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          finTateIntegrand 𝔠 x (ideleParts E α).2) := by sorry

theorem integral_zetaIntegrand_of_one_lt [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {x : ℝ} (hx : 1 < x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    Integrable (zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x))) (zetaMeasure V t') ∧
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
        (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
          coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
          (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
            (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by sorry

theorem integral_zetaIntegrand_of_one_le [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    (h_cont : Continuous fun x : ℝ ↦
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u x p ∂zetaMeasure V t')
    {x : ℝ} (hx : 1 ≤ x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
      zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
      (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by sorry

end

theorem analyticOnNhd_integral_zetaIntegrand (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    {ν : AutChar E} {f : 𝒮 (W'.hom V')} {g : G E s} {u : (𝔸 E)ˣ}
    (h_right : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t'))
    (h_left : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u (1 - x)) (zetaMeasure V t')) :
    (∀ x : ℝ, Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t')) ∧
      AnalyticOnNhd ℝ (fun x : ℝ ↦ ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand ν A X f g u x p ∂zetaMeasure V t') univ := by sorry

theorem exists_planeConstantTerm_eq_integral (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ' : b ⊕ r' ≃ n') (hn : 2 ∣ card n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
      {v : PairFock E s' t'}, IsSchwartzVector v → ∀ (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
        (g : G E s)
      {u : (𝔸 E)ˣ}, u = 1 ∨ card r = card n →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ :=
        zetaIntegrand 𝔠.character A X (planeDatum 𝔠 A σ' v y) g u ((card r - card n / 2 : ℤ) + 1)
      Integrable Θ (zetaMeasure V t') →
        planeConstantTerm 𝔠 V' A σ' v y u g =
          c * ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t', Θ p ∂zetaMeasure V t' := by sorry

variable [Fintype b] [DecidableEq b]

theorem exists_zetaIntegral (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) :
    ∃ C : Bool → ℝ, (∀ β : Bool, 0 < C β) ∧ ∀ 𝔠 : SplitTameChar E μ, ∃ ε : Bool → ℂ,
      (∀ β : Bool, ‖ε β‖ = C β) ∧
      ∀ v : PairFock E s' t', IsSchwartzVector v → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          ∃ 𝒵 : ℝ → ℂ, AnalyticOnNhd ℝ 𝒵 univ ∧
            planeConstantTerm 𝔠 V' A σ' v y u g = 𝒵 ((card r - card n / 2 : ℤ) + 1) ∧
            ∀ (β : Bool) (x : ℝ), 1 ≤ x → 𝒵 (cond β x (1 - x)) =
              ε β * (ideleAbs (scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
                (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
                𝔠.character.L 𝔠.ramifiedPlaces x *
                thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
                  coneIntegrand A X μ β x v p ∂haar.prod haar)
                  (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem exists_planeConstantTerm_eq_thetaLarge (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) (β : Bool) {z : ℕ}
    (hz : ((card r - card n / 2 : ℤ) + 1 : ℝ) = cond β (z + 1 : ℝ) (1 - (z + 1))) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
            coneIntegrand A X μ β (z + 1) v' p ∂haar.prod haar)
            (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem exists_planeConstantTerm_eq_thetaLarge_cone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = z) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (cone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem exists_planeConstantTerm_eq_thetaLarge_dualCone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = -(z + 1)) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (dualCone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

end

end New.Exchange

end
