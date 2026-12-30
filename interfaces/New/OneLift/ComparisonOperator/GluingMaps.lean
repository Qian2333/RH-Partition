import New.Determinant.Chain.NormOfChain
import New.OneLift.ComparisonOperator.GluedForms
import New.OneLift.ComparisonOperator.ProductsSpan
import New.OneLift.FalseLifts.PeriodsOfFalseLifts
import New.Spanning.SecondMoment.SpanningTheorem

noncomputable section

namespace New.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

abbrev hookNumberMinus : ℤ :=
  hookNumber (untwistedDescentPair j).colsMinus (rankAt fun _ ↦ D.SecondFactorIndex)

@[implicit_reducible] def SecondFactorFormValues : Type :=
  WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ

instance : NormedAddCommGroup (SecondFactorFormValues j) :=
  Matrix.toNormedAddCommGroup _ weylGramOver_posDef

instance : InnerProductSpace ℂ (SecondFactorFormValues j) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (SecondFactorFormValues j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev _root_.New.Data.FormTuples : Type := PiLp 2 fun _ : ChoiceIndex j × D.SecondFactorClasses ↦
  SecondFactorFormValues j

variable {j} in

def IsIntegralFormTuple {l : ℕ} [Fact l.Prime] (φ : PadicPlace l) (ζ : FormTuples j) : Prop :=
  ∀ b : ChoiceIndex j × D.SecondFactorClasses,
    weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) (untwistedDescentPair j).colsMinus 0 b.2.out (star (ζ b)) ≤ 1

variable {j} in

def formTupleNormSq (σ : ℂ ≃+* ℂ) (ζ : FormTuples j) : ℝ :=
  ∑ b : ChoiceIndex j × D.SecondFactorClasses, weylNormSq (σ ∘ ζ b)

lemma card_firstFactorIndex_le_two_mul_n : card (FirstFactorIndex j) ≤ 2 * D.n D.m := by sorry

variable (D) in

lemma card_rowIndex_sum_fin_le_two_mul_n : card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m := by sorry

lemma nonempty_carrierIndex_embedding_firstFactorIndex :
    Nonempty (D.CarrierIndex ↪ FirstFactorIndex j) := by sorry

lemma hasColumnsBelow_of_eq_zero {Φ n N : Type} [Fintype n] [Fintype N] {κ : Φ → ℕ → ℕ}
    (h_card : card N ≤ card n) (h_zero : ∀ (τ : Φ) (h : ℕ), card N ≤ h → κ τ h = 0) :
    HasColumnsBelow n N κ := by sorry

lemma card_padIndex_sum_flatIndex_sum_secondFactorIndex :
    card (PadIndex j ⊕ D.FlatIndex ⊕ D.SecondFactorIndex) = D.t := by sorry

variable (ϑ : D.Twist)

lemma hasColumnsBelow_colsPlus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus := by sorry

lemma hasColumnsBelow_colsMinus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) D.SecondFactorIndex (D.descentPair ϑ j).colsMinus := by sorry

def splittingV : DividedSplitting (FirstFactorIndex j) D.SecondFactorIndex D.CarrierIndex
  (D.descentPair ϑ j)
    Function.Embedding.inl where

  ε := (Equiv.sumAssoc ..).trans <| (Equiv.sumAssoc ..).trans <|
    Equiv.sumCongr 1 (Fintype.equivFinOfCardEq
      (card_padIndex_sum_flatIndex_sum_secondFactorIndex j))
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb _ := rfl
  dividedEmb := (nonempty_carrierIndex_embedding_firstFactorIndex j).some
  hasColumnsBelow := ⟨hasColumnsBelow_colsPlus j ϑ, hasColumnsBelow_colsMinus j ϑ⟩

abbrev gluingLevel
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
      (D.descentPair ϑ j).chosenModulusSq.ResidueRing) :
    Subgroup (Gf D.E (FirstFactorIndex j)) :=
  rowFixingLevel (D.descentPair ϑ j).toLevelPlaces ((splittingV j ϑ).stackOverGenScalar Λ)
    (splittingV j ϑ).fixedEmb

lemma classAut_gluingLevel_eq_bot
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ j).chosenModulusSq.ResidueRing)
    (g : Gf D.E (FirstFactorIndex j)) :
    classAut (stdSpace D.E (FirstFactorIndex j)).embFin.range (gluingLevel j ϑ Λ) g = ⊥ := by sorry

seal Finset.univ in

def glueLattice (i : ChoiceIndex j) : DividedLattice (D.descentPair ϑ j) :=
  { ((splittingV j 1).exists_isGlued i.1).choose with }

lemma isGlued_splittingV_of_isGlued {ϑ' : D.Twist}
    {Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ'
      j).chosenModulusSq.ResidueRing}
    {L : DividedLattice (D.descentPair ϑ' j)} (hL : (splittingV j ϑ').IsGlued Λ L) :
    (splittingV j ϑ).IsGlued Λ { L with } := by sorry

lemma isGlued_glueLattice (i : ChoiceIndex j) : (splittingV j ϑ).IsGlued i.1 (glueLattice j ϑ i) := by sorry

lemma weilScalar_glueLattice (i : ChoiceIndex j) :
    (glueLattice j ϑ i).weilScalar = (glueLattice j 1 i).weilScalar := by sorry

def firstFactorScale : ℂ := (exists_isIntegralAndSmall_leftSideSeries j).choose

lemma firstFactorScale_ne_zero : firstFactorScale j ≠ 0 := by sorry

def firstFactor (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (firstFactorScale j • leftSideSeries ϑ j i h)

def firstFactorPairing (i : ChoiceIndex j) (g : G D.E (D.signsW j)) : ℂ :=
  kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) ((splittingV j ϑ).stackOverGenScalar i.1)
    (splittingV j ϑ).fixedEmb (fun h ↦ star (firstFactor j ϑ i h)) g

lemma firstFactorPairing_eq_mul_thirdExchangeLeftSide (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    firstFactorPairing j ϑ i g = firstFactorScale j * thirdExchangeLeftSide ϑ j i g := by sorry

lemma mul_firstFactorPairing_mem_rapidFunctions (y : D.goodForms (D.spaceW j)) (i : ChoiceIndex j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing j ϑ i ∈ (D.spaceW j).rapidFunctions := by sorry

lemma exists_mul_firstFactorPairing_eq : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i g := by sorry

def twistFactor : D.Twist → ℂ := (exists_mul_firstFactorPairing_eq j).choose_spec.choose

lemma exists_norm_twistFactor_sq_eq :
    ∃ C : ℂ, ∀ ϑ : D.Twist, ‖twistFactor j ϑ‖ ^ 2 = C / heckeValueProd j ϑ := by sorry

lemma twistFactor_mul_firstFactorPairing (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    twistFactor j ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i g := by sorry

lemma isIntegralAndSmall_firstFactor (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    IsIntegralAndSmall ϑ j h (firstFactor j ϑ i h) := by sorry

lemma weylGauge_firstFactor_le_one (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) (l : ℕ)
    [Fact l.Prime] [PadicPlace l] (hl : l.Coprime ϑ.1.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h (firstFactor j ϑ i h) ≤ 1 := by sorry

lemma weylNormSq_firstFactor_le (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (σ : ℂ ≃+* ℂ) :
    weylNormSq (σ ∘ firstFactor j 1 i h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) := by sorry

set_option backward.isDefEq.respectTransparency false in

@[simps -isSimp] def glue : FormTuples j →ₗ[ℂ] (D.descentPair ϑ j).FormV where
  toFun ζ := (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) • ∑ b :
    ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
      (splittingV j ϑ).productForm (glueLattice j ϑ b.1) (h, b.2.out) (firstFactor j ϑ b.1 h) (ζ b)
  map_add' := by
    simp [↓classAut_gluingLevel_eq_bot, classSum, ↓finsum_eq_sum_of_fintype, sum_add_distrib]
  map_smul' a := by
    simp [↓classAut_gluingLevel_eq_bot, smul_comm a, ← smul_sum, classSum,
      ↓finsum_eq_sum_of_fintype]

set_option backward.isDefEq.respectTransparency false in

lemma inner_adjoint_glue (φ : (D.descentPair ϑ j).FormV) (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint φ) =
      D.M ^ (splittingV j ϑ).denominatorExponent * ∑ i : ChoiceIndex j, ∑ c : D.SecondFactorClasses,
        stdClassSum (gluingLevel j ϑ i.1) fun h : Gf D.E (FirstFactorIndex j) ↦
          gramForm (cartanProduct (splittingV j ϑ).ε 1 (firstFactor j ϑ i h) (ζ (i, c)))
            (φ (U.block (splittingV j ϑ).ε (h, c.out) * (glueLattice j ϑ i).point)) := by sorry

lemma firstFactorChar_mul_upsilonU1_zpow :
    firstFactorChar ϑ j * upsilonU1 ^ (D.m / 2 - j : ℤ) = (D.descentPair ϑ j).charV := by sorry

lemma goodForm_mul_liftMod_congruenceGroup (y : D.goodForms (D.spaceW j))
    (u : (splittingV j 1).congruenceGroup) (g : G D.E (D.signsW j)) :
    (y : G D.E (D.signsW j) → ℂ) (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) =
      (y : G D.E (D.signsW j) → ℂ) g := by sorry

open scoped Classical in

lemma conj_normalizedDescent_glue (ϑ' : D.Twist) (ζ : FormTuples j) (g : G D.E (D.signsW j)) :
    conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) =
      ∑ i : ChoiceIndex j, ∑ u : (splittingV j ϑ').congruenceGroup,
        D.M ^ (splittingV j ϑ').denominatorExponent * (glueLattice j ϑ' i).weilScalar *
          (firstFactorPairing j ϑ i *
            thetaKernelPairing j fun c : D.SecondFactorClasses ↦ ζ (i, c))
              (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) := by sorry

lemma inner_adjoint_glue_goodLift_eq_integral (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g *
        conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) ∂(D.spaceW j).quotMeasure := by sorry

lemma mul_mul_thetaKernelPairing_mem_rapidFunctions (y : D.goodForms (D.spaceW j))
    (i : ChoiceIndex j) (ζ : D.SecondFactorClasses → SecondFactorFormValues j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing j ϑ i * thetaKernelPairing j ζ ∈
      (D.spaceW j).rapidFunctions := by sorry

lemma inner_adjoint_glue_goodLift_eq_sum_integral (y : D.goodForms (D.spaceW j))
    (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, D.M ^ (splittingV j 1).denominatorExponent *
        (glueLattice j 1 i).weilScalar *
        Nat.card (splittingV j 1).congruenceGroup *
        ∫ g : G D.E (D.signsW j),
          (y : G D.E (D.signsW j) → ℂ) g * firstFactorPairing j ϑ i g *
            thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
              ∂(D.spaceW j).quotMeasure := by sorry

lemma glue_mem_integralForms {l : ℕ} [Fact l.Prime] (φ : PadicPlace l)
    (hl : l.Coprime ϑ.1.normQ) {ζ : FormTuples j} (hζ : IsIntegralFormTuple φ ζ) :
    glue j ϑ ζ ∈ LevelForm.integralForms φ := by sorry

lemma colsMinus_le (τ : NumberField.InfinitePlace D.E) (i : ℕ) :
    (untwistedDescentPair j).colsMinus τ i ≤ D.gap := by sorry

variable (D) in

lemma card_secondFactorIndex_le : card D.SecondFactorIndex ≤ D.t := by sorry

lemma sum_mul_colsMinus_le :
    ∑ τ : D.Φ, ∑ i ∈ range (card D.SecondFactorIndex), i * (untwistedDescentPair j).colsMinus τ i ≤
      card D.Φ * (D.t * (D.t * D.gap)) := by sorry

lemma hookNumberMinus_le : (hookNumberMinus j : ℝ) ≤ exp (D.x ^ 999) := by sorry

lemma card_columnFilling_colsMinus_le :
    (Nat.card (ColumnFilling (fun _ : NumberField.InfinitePlace D.E ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) : ℝ) ≤ exp (D.x ^ 999) := by sorry

variable {j} in

lemma card_stdClasses_le_exp_of_le {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM ^ 2) ≤ K) (hn : card n ≤ 2 * D.n D.m) :
    Nat.card (StdClasses K) ≤ exp D.b := by sorry

lemma principalLevel_le_gluingLevel (i : ChoiceIndex j) :
    principalLevel (FirstFactorIndex j) (D.piM ^ 2) ≤ gluingLevel j 1 i.1 := by sorry

lemma M_pow_denominatorExponent_sq_mul_le_exp :
    (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 * (exp D.b *
      (card (ChoiceIndex j × D.SecondFactorClasses) * (exp D.b * D.chosenGroupOrder)) ^ 2) ≤
      exp (D.f * D.m * D.b * D.logB ^ 2) := by sorry

lemma weylNormSq_evalForm_productForm_le (ζ : FormTuples j) (σ : ℂ ≃+* ℂ)
    (p : ChoiceIndex j × D.SecondFactorClasses) (h : Gf D.E (FirstFactorIndex j))
    (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
    weylNormSq (σ ∘ evalForm g ((splittingV j 1).productForm (glueLattice j 1 p.1) (h, p.2.out)
        (firstFactor j 1 p.1 h) (ζ p))) ≤
      D.chosenGroupOrder ^ 2 * (exp (D.f * D.m * D.b * D.logB ^ 2) * formTupleNormSq σ ζ) := by sorry

lemma piM_sq_mem_placeAt_descentPair_one
    (i : (D.descentPair (1 : D.Twist) j).ChosenIndex ⊕ (D.descentPair (1 : D.Twist) j).TwistIndex) :
    D.piM ^ 2 ∈ ((D.descentPair (1 : D.Twist) j).placeAt i).asIdeal := by sorry

lemma normSqAt_glue_le (ζ : FormTuples j) (σ : ℂ ≃+* ℂ) :
    (glue j (1 : D.Twist) ζ).normSqAt σ ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) * formTupleNormSq σ ζ := by sorry

open scoped Classical in

lemma hyperplaneSum_apply_eq_zero {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range) (i : (D.descentPair ϑ j).ChosenIndex)
    (v : ∀ k : (D.descentPair ϑ j).ChosenIndex,
      D.RowIndex → ResField ((D.descentPair ϑ j).chosenPlace k)) (hv : v i ≠ 0) :
    (D.descentPair ϑ j).formAction.asAlgebraHom
      (piTensorElem fun k : (D.descentPair ϑ j).ChosenIndex ↦
        hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)) Ξ =
          0 := by sorry

lemma normalizedDescent_eq_zero_of_mem_orthogonal {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range)
    (h_orth : Ξ ∈ (D.goodLift ϑ j).rangeᗮ) : (D.descentPair ϑ j).normalizedDescent Ξ = 0 := by sorry

lemma tamePart_twistPlace_ne_one (i : (D.descentPair ϑ j).TwistIndex) :
    (D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).twistPlace i) ≠ 1 := by sorry

seal Finset.sum Finset.prod in

theorem stdClassSum_gramForm_eq_zero_of_mem_falseLiftsAt {N l : Type} [Fintype N] [DecidableEq N]
    [Fintype l] [DecidableEq l] {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (ε : N ⊕ l ≃ D.RowIndex ⊕ Fin D.t) (h_rank : D.r + 2 * card N + 3 < D.t)
    {κ : NumberField.InfinitePlace D.E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex (D.RowIndex ⊕ Fin D.t) (D.descentPair ϑ j).columnCount
      → ℂ)
    (hC : ∀ (g : GInf D.E (1 : D.RowIndex ⊕ Fin D.t → ℤˣ)) (y : GInf D.E (1 : l → ℤˣ))
      (ζ : WeylIndex l κ → ℂ),
      (∀ τ : NumberField.InfinitePlace D.E,
          (g τ : GL (D.RowIndex ⊕ Fin D.t) ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp g (C ζ) = C
          (conjWeylRep κ 0 y ζ))
    (k : Gf D.E l → WeylIndex l κ → ℂ)
    (h_kernels : ∀ i : WeylIndex l κ, ∃ (c : ℂ) (g : G D.E (D.signsW j)) (b : AutChar D.E)
      (φ : 𝒮 ((D.descentPair ϑ j).W.hom (stdSpace D.E l))),
      Space.projOn ((D.descentPair ϑ j).W.hom (stdSpace D.E l))
          (D.descentPair ϑ j).places.conjClosureᶜ φ = φ ∧
        ∀ (u : GInf D.E (1 : l → ℤˣ)) (h : Gf D.E l), conjWeylRep κ 0 u⁻¹ (k h) i =
          c * conj (pairTheta (D.descentPair ϑ j).W (stdSpace D.E l) (D.descentPair ϑ j).charW b φ
            (g, u, h)))
    (h₁ : Gf D.E N) {x : Gf D.E (D.RowIndex ⊕ Fin D.t)}
    (hx : x ∈ Gf.supportedOn (D.RowIndex ⊕ Fin D.t) (D.descentPair ϑ j).places) :
    let f (h : Gf D.E l) : ℂ := gramForm (C (k h)) (Ξ (U.block ε (h₁, h) * x))
    (∀ δ ∈ (stdSpace D.E l).Γ, ∀ h : Gf D.E l, f (δ.2 * h) = f h) ∧
      ∀ (K : Subgroup (Gf D.E l)) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0 := by sorry

seal Finset.univ in

lemma sum_slice_eq_zero_of_mem_falseLiftsAt {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (L : DividedLattice (D.descentPair ϑ j)) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus → ℂ) (b : AutChar D.E)
    (Ψ : Matrix D.SecondFactorIndex D.RowIndex (D.descentPair ϑ j).chosenModulusSq.ResidueRing → ℂ)
    (g : G D.E (D.signsW j)) :
    ∑ c : D.SecondFactorClasses, gramForm
      (cartanProduct (splittingV j ϑ).ε 1 y (star (kernelVector (D.descentPair ϑ j) b
        (D.descentPair ϑ j).chosenModulusSq Ψ (D.descentPair ϑ j).colsMinus g c.out)))
      (Ξ (U.block (splittingV j ϑ).ε (h, c.out) * L.point)) = 0 := by sorry

set_option backward.isDefEq.respectTransparency false in

lemma thetaKernelPairing_adjoint_glue_eq_zero {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ (glue j ϑ).adjoint Ξ (i, c)) g = 0 := by sorry

def glueFactor (i : ChoiceIndex j) : ℂ :=
  D.M ^ (splittingV j 1).denominatorExponent * (glueLattice j 1 i).weilScalar *
    Nat.card (splittingV j 1).congruenceGroup * firstFactorScale j

lemma glueFactor_ne_zero (i : ChoiceIndex j) : glueFactor j i ≠ 0 := by sorry

lemma twistFactor_mul_inner_adjoint_glue (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    twistFactor j ϑ * inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, glueFactor j i *
        ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
          thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
            ∂(D.spaceW j).quotMeasure := by sorry

def periodLift : D.goodForms (D.spaceW j) →ₗ[ℂ] FormTuples j :=
  twistFactor j 1 • (glue j 1).adjoint ∘ₗ D.goodLift (1 : D.Twist) j

lemma inner_periodLift (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    inner ℂ ζ (periodLift j y) = ∑ i : ChoiceIndex j, glueFactor j i *
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
          ∂(D.spaceW j).quotMeasure := by sorry

theorem twistFactor_smul_adjoint_glue_comp :
    twistFactor j ϑ • (glue j ϑ).adjoint ∘ₗ D.goodLift ϑ j = periodLift j := by sorry

theorem isOrthogonalToFalseLifts_glue_periodLift (y : D.goodForms (D.spaceW j)) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (glue j ϑ (periodLift j y)) := by sorry

theorem periodLift_injective : Function.Injective (periodLift j) := by sorry

theorem twistFactor_ne_zero : twistFactor j ϑ ≠ 0 := by sorry

end New.Rows

end
