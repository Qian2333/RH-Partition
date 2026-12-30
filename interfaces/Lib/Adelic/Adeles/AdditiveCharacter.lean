import Lib.Adelic.Adeles.Basic
import Lib.Adelic.QuotientMeasure.Basic
import Lib.General.Groups.CongruenceSubgroups

noncomputable section

section FundamentalDomain

open MeasureTheory NumberField mixedEmbedding ZSpan nonZeroDivisors

open scoped Classical in

lemma New.exists_fundDomain_prod {I V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W)
    (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ J.val)
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V,
      MeasurableSet F ∧
      Bornology.IsBounded F ∧

      volume F =
        ENNReal.ofReal J.val.absNorm * (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧

      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ O := by sorry

end FundamentalDomain

section AdditiveCharDefs

open NumberField MeasureTheory Measure FourierTransform Algebra AddChar QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

lemma fourierChar_eq_one_iff {t : ℝ} : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n := by sorry

def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

lemma mk_algebraMap_surjective :
    Function.Surjective ((mk' (Ô E).toAddSubgroup).comp (algebraMap E (𝔸f E) : E →+ 𝔸f E)) := by sorry

lemma fourierChar_trace_eq_one {a : E} (ha : IsIntegral ℤ a) : 𝐞 (trace ℚ E a) = 1 := by sorry

def ψf : AddChar (𝔸f E) Circle :=

  toAddMonoidHomEquiv.symm <|
    AddMonoidHom.comp
      (((mk' (Ô E).toAddSubgroup).comp (algebraMap E (𝔸f E))).liftOfSurjective
        (mk_algebraMap_surjective E)
        ⟨AddMonoidHom.mk' (fun a : E ↦ 𝐞 (trace ℚ E a)) (by aesop (add simp map_add_eq_mul)),
          fun a ha ↦ fourierChar_trace_eq_one E (algebraMap_mem_Ô.1 (by aesop))⟩)
      (mk' (Ô E).toAddSubgroup)

def stdAddChar : AddChar (𝔸 E) Circle where
  toFun x := 𝐞 (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    simp [mul_add, Finset.sum_add_distrib, map_add_eq_mul]
    grind

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance : PolishSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.2824617970._hygCtx._hyg.12", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.2824617970._hygCtx._hyg.15", "J"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : LocallyCompactSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.2034947167._hygCtx._hyg.12", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.2034947167._hygCtx._hyg.15", "J"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : MeasureSpace (LocField w) where

  volume :=
    addHaarMeasure ⟨⟨LocInt w, isCompact_LocInt w⟩,
      (Valued.isOpen_integer (LocField w)).interior_eq.substr (by simp)⟩

instance : IsAddHaarMeasure (volume (α := LocField w)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.4186995765._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.4186995765._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma volume_LocInt : volume (LocInt w : Set (LocField w)) = 1 := by sorry

@[simp]
lemma volÔ_ne_zero : volÔ E ≠ 0 := by sorry

instance : MeasureSpace (𝔸f E) where

  volume := volÔ E • addHaarMeasure ⟨⟨Ô E, isCompact_Ô⟩, by simp [isOpen_Ô.interior_eq]⟩

instance : IsAddHaarMeasure (volume (α := 𝔸f E)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3681387754._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3681387754._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma volume_Ô : volume (Ô E : Set (𝔸f E)) = volÔ E := by sorry

lemma ψf_coe (a : E) : ψf E a = 𝐞 (trace ℚ E a) := by sorry

lemma ψf_eq_one_of_mem {x : 𝔸f E} (h : x ∈ Ô E) : ψf E x = 1 := by sorry

instance : SigmaFinite (volume (α := 𝔸f E)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1640603798._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1640603798._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance SecondCountableTopology, T2Space for 𝔸f E, 𝔸 E

deriving instance PolishSpace, LocallyCompactSpace, BorelSpace, IsTopologicalRing,
  MeasurableSingletonClass for 𝔸 E

instance : SigmaFinite (volume (α := 𝔸 E)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1974894904._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1974894904._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isAddHaarMeasure_𝔸 : IsAddHaarMeasure (volume (α := 𝔸 E)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3828226631._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3828226631._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end AdditiveCharDefs

section RationalLattice

open NumberField MeasureTheory InfinitePlace IsTotallyComplex Metric Matrix QuotientAddGroup
open scoped Pointwise

namespace New

lemma Φ_mk_eq_or_star_eq {E : Type*} [Field E] [PlaceEmbedding E] (φ : E →+* ℂ) :
    Φ (InfinitePlace.mk φ) = φ ∨ star (Φ (InfinitePlace.mk φ)) = φ := by sorry

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

def ratAdeles : AddSubgroup (𝔸 E) := (toAdele (E := E)).toAddMonoidHom.range

def ratVectors : AddSubgroup (n → 𝔸 E) := ((toAdele (E := E)).toAddMonoidHom.compLeft n).range

def ratMatrices : AddSubgroup (Matrix m n (𝔸 E)) :=
  (toAdele (E := E)).toAddMonoidHom.mapMatrix (m := m) (n := n).range

def HasFundDomain : Prop :=
  IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x : B, ∃! a : I, f a + x ∈ D

class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
  IsProbabilityMeasure Λ.quotMeasure where

  exists_compact_cover (Λ) : Λ.IsCocompact

variable {E m n f C}

lemma mem_ratVectors {x : n → 𝔸 E} : x ∈ ratVectors E n ↔ ∀ i : n, x i ∈ ratAdeles E := by sorry

lemma mem_ratMatrices {x : Matrix m n (𝔸 E)} :
    x ∈ ratMatrices E m n ↔ ∀ (i : m) (j : n), x i j ∈ ratAdeles E := by sorry

@[simp, grind .]
lemma toAdele_half_add_half : toAdele (2⁻¹ : E) + toAdele (2⁻¹ : E) = 1 := by sorry

@[grind .]
lemma toAdele_inv_mul_cancel {x : E} (hx : x ≠ 0) : toAdele x⁻¹ * toAdele x = 1 := by sorry

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

omit [T2Space B] in

lemma HasFundDomain.pi (h : HasFundDomain f C) :
    HasFundDomain (f.compLeft n) (Set.pi Set.univ fun _ : n ↦ C) := by sorry

lemma HasFundDomain.isCovolOneLattice [BorelSpace B]
    (h : HasFundDomain f C) : IsCovolOneLattice f.range := by sorry

open scoped Classical in

lemma exists_mixedEquiv :
    ∃ e : mixedEmbedding.mixedSpace E ≃ₗ[ℝ] (InfinitePlace E → ℂ),
      MeasurePreserving e ∧ ∀ x : E, e (mixedEmbedding E x) = fun v : InfinitePlace E ↦ Φ v x := by sorry

open scoped Classical in

lemma exists_hasFundDomain {K V : Type*} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V]
    [MeasureSpace V] [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (e : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : K, e (mixedEmbedding K a) = φ a) :
    ∃ R > (0 : ℝ), HasFundDomain (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom
      (closedBall (0 : V) R ×ˢ Ô K) := by sorry

open scoped Classical in

lemma exists_hasFundDomain_toAdele :
    ∃ R > (0 : ℝ), HasFundDomain (toAdele : E →+* 𝔸 E).toAddMonoidHom
      (closedBall (0 : InfinitePlace E → ℂ) R ×ˢ Ô E) := by sorry

instance isCovolOneLattice_ratAdeles : IsCovolOneLattice (ratAdeles E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1234923704._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1234923704._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1234923704._hygCtx._hyg.9", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.1234923704._hygCtx._hyg.35"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isCovolOneLattice_ratVectors : IsCovolOneLattice (ratVectors E n) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3589813948._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3589813948._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3589813948._hygCtx._hyg.9", "n", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3589813948._hygCtx._hyg.35", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3589813948._hygCtx._hyg.38"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isCovolOneLattice_ratMatrices [Fintype m] : IsCovolOneLattice (ratMatrices E m n) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.9", "m", "n", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.35", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.38", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3707879143._hygCtx._hyg.59"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma finite_preimage_of_discreteTopology_range {B I : Type*} [AddCommGroup B] [AddCommGroup I]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B] {f : I →+ B} {C : Set B}
    (hf_inj : Function.Injective f) (h_disc : DiscreteTopology f.range) (hC : IsCompact C) :
    (f ⁻¹' C).Finite := by sorry

omit [SecondCountableTopology B] [LocallyCompactSpace B] [(volume (α := B)).IsAddHaarMeasure] in

lemma IsCovolOneLattice.finite_preimage (h : IsCovolOneLattice f.range)
    (hf_inj : Function.Injective f) (hC : IsCompact C) : (f ⁻¹' C).Finite := by sorry

lemma finite_setOf_toAdele_mem {K : Set (𝔸 E)} (hK : IsCompact K) :
    {x : E | toAdele x ∈ K}.Finite := by sorry

lemma isCovolOneLattice_ratVectors.finite_preimage {K : Set (n → 𝔸 E)} (hK : IsCompact K) :
    {ξ : n → E | toAdele ∘ ξ ∈ K}.Finite := by sorry

lemma finite_setOf_map_toAdele_mem [Fintype m] {K : Set (Matrix m n (𝔸 E))} (hK : IsCompact K) :
    {A : Matrix m n E | A.map toAdele ∈ K}.Finite := by sorry

variable [StarAddMonoid B] [ContinuousStar B]

instance : IsClosed (X := B) (selfAdjoint B) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["B", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3359807027._hygCtx._hyg.16", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3359807027._hygCtx._hyg.22", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3359807027._hygCtx._hyg.47", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3359807027._hygCtx._hyg.59", "inst._@.Lib.Adelic.Adeles.AdditiveCharacter.3359807027._hygCtx._hyg.62"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end RationalLattice

end
