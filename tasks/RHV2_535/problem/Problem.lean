import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.General.LinearAlgebra.MatrixNormBounds
import Lib.PadicComparison.Descent.TestCategory

noncomputable section

namespace New

open NormedField Space IsUltrametricDist Matrix Function
open NumberField (InfinitePlace)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {p : ℕ} [Fact p.Prime]
  (g d : Gf E n) {k : Gf E n}

lemma adeleExtension_mem_intGL (σ : E →+* ℂ_[p]) {k : Gf E n} (hk : k ∈ integralAbove n p) :
    GeneralLinearGroup.map (adeleExtension σ) k.val ∈ intGL n valuation.integer := by sorry

variable (p) in

lemma exists_mul_mem_integralAbove (V : Space E n 1 := stdSpace E n) :
    ∃ γ : U V.J,
      V.embFin γ * g ∈ integralAbove n p ∧
      d * (V.embFin γ * g) * d⁻¹ ∈ integralAbove n p := by sorry

variable [ι : PadicPlace p] {ξ : WeylIndex n κ → ℂ}

lemma weylGauge_embFin (γ : U (stdSpace E n).J) :
    weylGauge κ e ((stdSpace E n).embFin γ * g) ((stdSpace E n).weightRep κ e γ ξ) =
      weylGauge κ e g ξ := by sorry

lemma weylGauge_mul_of_mem_integralAbove (hk : k ∈ integralAbove n p) :
    weylGauge κ e (g * k) ξ = weylGauge κ e g ξ := by sorry

lemma weylGauge_smul (c : ℂ) : weylGauge κ e g (c • ξ) = ‖ιₚ c‖ * weylGauge κ e g ξ := by sorry

lemma weylGauge_le_one_iff (ξ : WeylIndex n κ → ℂ) (hk : k ∈ integralAbove n p) :
    weylGauge κ e k ξ ≤ 1 ↔ ∀ i : WeylIndex n κ, ‖ιₚ (ξ i)‖ ≤ 1 := by sorry

lemma weylGauge_sum_le {α : Type*} {s : Finset α} {C : ℝ} {f : α → WeylIndex n κ → ℂ}
    (hC : 0 ≤ C) (hf : ∀ a ∈ s, weylGauge κ e g (f a) ≤ C) :
    weylGauge κ e g (∑ a ∈ s, f a) ≤ C := by sorry

def GaugeLe (c : ℝ) (φ : AlgForm (E := E) n κ e) : Prop :=
  ∀ g : Gf E n, weylGauge κ e (g * d) (φ.val g) ≤ c

noncomputable abbrev embValRing : ValuationSubring ℂ := (valuation.comap ιₚ).valuationSubring

noncomputable def integralFormsAt (S : Submodule ℂ (AlgForm n κ e)) (d : Gf E n) :
    Submodule embValRing (AlgForm (E := E) n κ e) :=
  S.restrictScalars embValRing ⊓
    { carrier := Set.ofPred (GaugeLe d 1)
      add_mem' {φ ψ} hφ hψ g := by
        simpa [weylGauge, mulVec_add] using (norm_add_le_max _ _).trans (max_le (hφ g) (hψ g))
      zero_mem' := by simp [GaugeLe, weylGauge]
      smul_mem' a φ hφ g := (weylGauge_smul (g * d) a).trans_le
        ((mul_le_of_le_one_left (norm_nonneg _) a.2).trans (hφ g)) }

lemma stdLevel_le_localLevel {S : Set (FinPlace E)} : stdLevel E n ≤ localLevel n S := by sorry

lemma weylGauge_le_one_of_integralAbove (φ : AlgForm (E := E) n κ e)
    (h_coord : ∀ g ∈ integralAbove n p, ∀ i : WeylIndex n κ, ‖ιₚ (φ.val g i)‖ ≤ 1) (g : Gf E n) :
    weylGauge κ e g (φ.val g) ≤ 1 := by sorry

end New

section ClassReps

open NumberField DoubleCoset

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} (K : Subgroup (Gf E n)) {χ : K →* ℂ}

abbrev StdClasses : Type := DoubleCosets (stdSpace E n).Γf K

variable {K}

lemma exists_reps_integralAbove (p : ℕ) [Fact p.Prime] :
    ∃ r : StdClasses K → Gf E n,
      (∀ c : StdClasses K, DoubleCoset.mk (stdSpace E n).Γf K (r c) = c) ∧
      ∀ c : StdClasses K, r c ∈ integralAbove n p := by sorry

variable [HasFiniteType stdRatPoints K] [Fact (χ =ᶠ[nhds 1] 1)]

noncomputable instance : Fintype (StdClasses K) := @.ofFinite _ HasFiniteType.finite_classes

lemma Rows.weylGauge_deltaForm_le [hK : IsLevel K] (hχ : ∀ k : K, IsOfFinOrder (χ k)) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {x : Gf E n} {v : WeylIndex n κ → ℂ} {g : Gf E n} :
    weylGauge κ e g ((deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) χ x v).val.val g) ≤
      weylGauge κ e x v := by sorry

lemma Rows.weylNormSq_deltaForm_le (hχ : ∀ k : K, IsOfFinOrder (χ k)) (σ : ℂ ≃+* ℂ) (x : Gf E n)
    (v : WeylIndex n κ → ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) χ x v).val.val g) ≤
      Nat.card (classAut stdEmbFin.range K x) ^ 2 * weylNormSq (σ ∘ v) := by sorry

end New

end ClassReps

namespace New

open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup Real «GL» Finset

section
section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [DecidableEq n]

variable (E) in

structure LevelPlaces where

  ChosenIndex : Type

  TwistIndex : Type

  [fintypeChosen : Fintype ChosenIndex]

  [fintypeTwist : Fintype TwistIndex]

  chosenPlace : ChosenIndex → FinPlace E

  twistPlace : TwistIndex → FinPlace E

  apart : IsConjApart (chosenPlace ⊕ᵥ twistPlace)

lemma maxCompactAt_le_levelOf {ι : Type*} {u : ι → FinPlace E} {w : FinPlace E}
    {H : Subgroup ((i : ι) → GL n (ResField (u i)))} (hw : w ∉ (Set.range u).conjClosure) :
    maxCompactAt n w ≤ levelOf u H := by sorry

def fockLetters {Φ : Type} (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ) :
    MatrixPoly (Σ _ : Φ, n) ℂ →ₐ[ℂ] MvPolynomial (Φ × n × r) ℂ :=
  aeval fun x : (Σ _ : Φ, n) × ℕ ↦ ∑ a : r with s a = c ∧ ord a = x.2, X (x.1.1, x.1.2, a)

def letterPoly {Φ : Type} [Fintype Φ] [DecidableEq Φ] (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ)
    (κ : Φ → ℕ → ℕ) : (WeylIndexFamily (fun _ : Φ ↦ n) κ → ℂ) →ₗ[ℂ] MvPolynomial (Φ × n × r) ℂ :=
  (fockLetters (r := r) (n := n) (Φ := Φ) s ord c).toLinearMap ∘ₗ toPoly (fun _ ↦ n) κ

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

abbrev stdClassSum {X : Type*} [AddCommMonoid X] [Module ℚ X] :
    Subgroup (Gf E n) → (Gf E n → X) → X :=
  classSum (stdSpace E n).Γf

lemma norm_map_stdClassSum_gramForm_le {κ : InfinitePlace E → ℕ → ℕ} (K : Subgroup (Gf E n))
    [IsLevel K] (σ : ℂ ≃+* ℂ) (φ φ' : Gf E n → WeylIndex n κ → ℂ) :
    ‖σ (stdClassSum K fun g : Gf E n ↦ gramForm (φ g) (φ' g))‖ ≤
      √(stdClassSum K fun g : Gf E n ↦
          weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ φ g)) *
        √(stdClassSum K fun g : Gf E n ↦ weylNormSq (σ ∘ φ' g)) := by sorry

end

namespace LevelPlaces

attribute [instance] fintypeChosen fintypeTwist apart

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

instance isConjApart_chosenPlace : IsConjApart P.chosenPlace := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2595143009._hygCtx._hyg.3", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2595143009._hygCtx._hyg.6", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2595143009._hygCtx._hyg.9", "P"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev placeAt : P.ChosenIndex ⊕ P.TwistIndex → FinPlace E := P.chosenPlace ⊕ᵥ P.twistPlace

abbrev places : Set (FinPlace E) := Set.range P.placeAt

end

section Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : LevelPlaces E)
  (H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))) (χ : H →* ℂ)
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)

def LevelForm : Type :=
  levelSpace (algFormRep κ e) (levelOf S.placeAt H) (χ.comp (levelOf.reduction S.placeAt H))
  deriving AddCommGroup, Module ℂ, Module ℚ

instance : CoeFun (S.LevelForm H χ κ e) fun _ ↦ Gf E n → WeylIndex n κ → ℂ := ⟨(·.val.val)⟩

end Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

lemma LevelForm.algFormRep_eq_self_of_mem {k : Gf E n} (hk : k ∈ levelOf S.placeAt ⊥) :
    algFormRep κ e k φ.val = φ.val := by sorry

lemma LevelForm.mem_sphericalAt {w : FinPlace E} (hS : w ∉ S.places.conjClosure) :
    φ.val ∈ sphericalAt (algFormRep κ e) w := by sorry

def _root_.New.Rows.evalForm (g : Gf E n) : S.LevelForm H χ κ e →ₗ[ℂ] WeylIndex n κ → ℂ where
  toFun φ := φ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma _root_.New.Rows.apply_eq_evalForm (g : Gf E n) : φ g = Rows.evalForm g φ := by sorry

def LevelForm.toSmoothForm : S.LevelForm H χ κ e →ₗ[ℂ] (stdSpace E n).forms (κ, e) :=
  Submodule.subtype _

@[irreducible]
def LevelForm.innerAt :
    S.LevelForm H χ κ e →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (↑σ : ℂ →+* ℂ))]
      S.LevelForm H χ κ e →ₗ[ℂ] ℂ :=

  ((stdLevelIndex (levelOf S.placeAt H) : ℂ) •
      smoothPairing
        (toLinearMapₛₗ₂' ℂ (RingHom.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ)) (RingHom.id ℂ)
          (weylGramOver (κ := κ)))
        fun γ u v ↦
          σ.injective (by simpa [Int.cast_comm, toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
            mulVec, mul_sum] using gramForm_map_weightRep σ γ u v)).compl₂
    (toSmoothForm (χ := χ)) ∘ₛₗ toSmoothForm (χ := χ) (e := e)

lemma LevelForm.apply_mul_eq_smul {k : Gf E n} (hk : k ∈ levelOf S.placeAt H) (g : Gf E n) :
    φ (g * k) = χ (levelOf.reduction S.placeAt H ⟨k, hk⟩) • φ g := by sorry

lemma LevelForm.innerAt_eq_stdClassSum :
    innerAt σ φ φ' =
      σ⁻¹ (stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (σ ∘ φ g) (σ ∘ φ' g)) := by sorry

lemma LevelForm.conj_innerAt : σ⁻¹ (conj (σ (φ'.innerAt σ φ))) = φ.innerAt σ φ' := by sorry

lemma LevelForm.eq_zero_of_innerAt_self (h_zero : φ.innerAt σ φ = 0) : φ = 0 := by sorry

instance : NormedAddCommGroup (S.LevelForm H χ κ e) :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (cd :=
      { inner := (·.innerAt 1)
        conj_inner_symm := LevelForm.conj_innerAt 1
        re_inner_nonneg := fun φ ↦ by
          have h_class : RCLike.re (φ.innerAt 1 φ) =
              classSum stdRatPoints (levelOf S.placeAt H) fun g : Gf E n ↦ weylNormSq (φ g) := by
            simp [LevelForm.innerAt_eq_stdClassSum, ← Complex.reLm_coe, map_classSum,
              gramForm_apply, weylNormSq]
          rw [h_class, classSum, finsum_eq_sum_of_fintype]
          exact sum_nonneg fun c _ ↦ by simp [Rat.smul_def, mul_nonneg]
        add_left := by simp
        smul_left := by simp
        definite := LevelForm.eq_zero_of_innerAt_self 1 })

instance : InnerProductSpace ℂ (S.LevelForm H χ κ e) := .ofCore _

lemma LevelForm.inner_eq_stdClassSum :
    inner ℂ φ φ' = stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (φ g) (φ' g) := by sorry

instance : FiniteDimensional ℂ (S.LevelForm H χ κ e) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.1337225848._hygCtx._hyg.4", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.1337225848._hygCtx._hyg.7", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.1337225848._hygCtx._hyg.10", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.1337225848._hygCtx._hyg.13", "S", "H", "χ", "κ", "e"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isOfFinOrder_level_char (k : levelOf S.placeAt H) :
    IsOfFinOrder (χ.comp (levelOf.reduction S.placeAt H) k) := by sorry

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ} in
instance : Fact (χ.comp (levelOf.reduction S.placeAt H) =ᶠ[nhds 1] 1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2514154599._hygCtx._hyg.10", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2514154599._hygCtx._hyg.13", "E", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2514154599._hygCtx._hyg.85", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2514154599._hygCtx._hyg.88", "inst._@.Lib.Adelic.AutomorphicForms.PAdicGauge.2514154599._hygCtx._hyg.91", "S", "H", "χ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma map_inner_self_eq {χ' : H →* ℂ} {e' : InfinitePlace E → ℤ}
    {p : InfinitePlace E ≃ InfinitePlace E} {c c' : ℂ}
    {ψ : S.LevelForm H χ' (fun τ : InfinitePlace E ↦ κ (p.symm τ)) e'} {a a' : Gf E n → ℂ}
    (hφ : ∀ (g : Gf E n) (i : WeylIndex n κ), σ (φ g i) = c * a g * ψ g (p.piCongrLeft' _ i))
    (hφ_star : ∀ (g : Gf E n) (i : WeylIndex n κ),
      star (σ (star (φ g i))) = c' * a' g * ψ g (p.piCongrLeft' _ i))
    (ha : ∀ g : Gf E n, a g * star (a' g) = 1) :
    σ (inner ℂ φ φ) = star c' * c * inner ℂ ψ ψ := by sorry

end InnerProduct

namespace LevelForm

section Sizes

variable (φ φ' : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

def normSqAt : ℝ :=
  classSum stdRatPoints (levelOf S.placeAt H) fun g : Gf E n ↦ weylNormSq (σ ∘ φ g)

lemma norm_map_inner_le :
    ‖σ (inner ℂ φ' φ)‖ ≤
      √(φ.normSqAt σ) * √(φ'.normSqAt ((starRingAut.trans σ).trans starRingAut)) := by sorry

lemma _root_.New.weylGramOver_mul_weylRep {Φ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ} (e : Φ → ℤ) (a : Φ → GL n R) :
    (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) R) * weylRep κ e a =
      (weylRep κ e fun τ : Φ ↦ transposeGL (a τ))ᵀ * weylGramOver := by sorry

lemma _root_.New.map_inv_weightEmbedding_comp_conj (g : Gf E n) (τ : InfinitePlace E) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding (j.ιₚ.comp conj) τ)) g⁻¹.val =
      transposeGL (GeneralLinearGroup.map (adeleExtension (weightEmbedding j.ιₚ τ)) g.val) := by sorry

lemma _root_.New.gramForm_mem_embValRing {g : Gf E n} {u v : WeylIndex n κ → ℂ}
    (hu : weylGauge (ι := ⟨j.ιₚ.comp conj⟩) κ e g u ≤ 1)
    (hv : weylGauge (ι := j) κ e g v ≤ 1) : gramForm (n := n) u v ∈ embValRing (ι := j) := by sorry

def integralForms : Submodule embValRing (S.LevelForm H χ κ e) :=

  Submodule.copy ((integralFormsAt ⊤ 1).comap (toSmoothForm.restrictScalars embValRing))
    {φ : S.LevelForm H χ κ e | ∀ g : Gf E n, weylGauge κ e g (φ g) ≤ 1} (by
      ext φ
      change _ ↔ True ∧ ∀ g : Gf E n, weylGauge κ e (g * 1) (φ g) ≤ 1
      simp)

lemma norm_nsmul_inner_le_one {A : ℕ}
    (hA : ∀ g : Gf E n, Nat.card (classAut stdRatPoints (levelOf S.placeAt H) g) ∣ A)
    (hφ : φ ∈ integralForms ⟨j.ιₚ.comp conj⟩) (hφ' : φ' ∈ integralForms j) :
    ‖j.ιₚ (A • inner ℂ φ φ')‖ ≤ 1 := by sorry

end Sizes

abbrev ValueIndex (H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))))
    (κ : InfinitePlace E → ℕ → ℕ) : Type :=
  StdClasses (levelOf S.placeAt H) × WeylIndex n κ

def valueCoord : S.LevelForm H χ κ e →ₗ[ℂ] ValueIndex H κ → ℂ :=
  LinearMap.pi fun i ↦ LinearMap.proj i.2 ∘ₗ Rows.evalForm i.1.out

open scoped Classical Kronecker in

def valueMetric (H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))))
    (κ : InfinitePlace E → ℕ → ℕ) : Matrix (ValueIndex H κ) (ValueIndex H κ) ℚ :=
  1 ⊗ₖ weylGramOver

open scoped Classical Kronecker in

lemma map_valueMetric :
    ((valueMetric H κ).map (↑) : Matrix (ValueIndex H κ) (ValueIndex H κ) ℂ) =
      1 ⊗ₖ weylGramOver := by sorry

lemma posDef_valueMetric :
    ((valueMetric H κ).map (↑) : Matrix (ValueIndex H κ) (ValueIndex H κ) ℂ).PosDef := by sorry

lemma stdClassSum_gramForm_eq
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥) (σ : ℂ ≃+* ℂ)
    (φ φ' : S.LevelForm H χ κ e) :
    (stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (σ ∘ φ g) (σ ∘ φ' g)) =
      star (σ ∘ valueCoord φ) ⬝ᵥ (valueMetric H κ).map (↑) *ᵥ (σ ∘ valueCoord φ') := by sorry

lemma inner_eq_valueCoord
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥)
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' = star (valueCoord φ) ⬝ᵥ (valueMetric H κ).map (↑) *ᵥ valueCoord φ' := by sorry

lemma normSqAt_eq_re_valueCoord
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥) (σ : ℂ ≃+* ℂ)
    (φ : S.LevelForm H χ κ e) :
    φ.normSqAt σ =
      (star (σ ∘ valueCoord φ) ⬝ᵥ (valueMetric H κ).map (↑) *ᵥ (σ ∘ valueCoord φ)).re := by sorry

end LevelForm

end LevelPlaces

end New

namespace New.Rows

open NumberField HasFiniteType Nat

variable {E V : Type} [Field E] [CMType E] [Fintype V] [DecidableEq V] {p : ℕ} [Fact p.Prime]
  {κ : InfinitePlace E → ℕ → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
  [HasFiniteType Γ K] {B : ℝ} {f : G → WeylIndex V κ → ℂ}

lemma weylGauge_add_le_max (g : Gf E V) {e : InfinitePlace E → ℤ} [PadicPlace p]
    (ξ η : WeylIndex V κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by sorry

lemma weylGauge_classSum_le_one (g : Gf E V) {e : InfinitePlace E → ℤ} {A : ℕ} [PadicPlace p]
    (hA : ∀ x : G, Nat.card (classAut Γ K x) ∣ A) {c : ℂ}
    (hf : ∀ x : G, weylGauge κ e g (c • f x) ≤ 1) :
    weylGauge κ e g ((A * c) • classSum Γ K f) ≤ 1 := by sorry

lemma sqrt_weylNormSq_classSum_le (σ : ℂ ≃+* ℂ) (hf : ∀ x : G, √(weylNormSq (σ ∘ f x)) ≤ B) :
    √(weylNormSq (σ ∘ classSum Γ K f)) ≤ Nat.card (DoubleCosets Γ K) * B := by sorry

end New.Rows

end
