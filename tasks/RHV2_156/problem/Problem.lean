import Lib.Adelic.Adeles.IdeleModulus

section CMCriterion

open NumberField InfinitePlace Module Fintype

lemma New.isCMField_of_forall_exists_conj (E : Type*) {L : Type*} [Field E] [IsTotallyComplex E]
    [Field L] [Algebra E L] [NumberField L]
    (h_conj : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    IsCMField L := by sorry

end CMCriterion

section CMAdjoinRoot

open NumberField Polynomial AdjoinRoot Algebra ComplexConjugate

namespace New

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

instance : NumberField (AdjoinRoot P) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.General.NumberTheory.CMFields.1217819214._hygCtx._hyg.3", "inst._@.Lib.General.NumberTheory.CMFields.1217819214._hygCtx._hyg.6", "P", "inst._@.Lib.General.NumberTheory.CMFields.1217819214._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [NumberField E] in

lemma adjoinRoot_embedding_root_mul_star {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ))
    (φ : AdjoinRoot P →+* ℂ) : φ (root P) * star (φ (root P)) = ν := by sorry

lemma isCMField_adjoinRoot_of_forall_root_mul_star_eq [IsCMField E] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    IsCMField (AdjoinRoot P) := by sorry

lemma adjoinRoot_root_mul_star [IsCMField (AdjoinRoot P)] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    root P * star (root P) = ν := by sorry

lemma aeval_root_finAdele_map (q : E[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) (q.map (algebraMap E (𝔸f E))) =
      (AdjoinRoot.mk P q : 𝔸f (AdjoinRoot P)) := by sorry

noncomputable def adjoinRootAdelePowerBasis (hP : P.Monic) :
    PowerBasis (𝔸f E) (𝔸f (AdjoinRoot P)) where
  gen := (root P : 𝔸f (AdjoinRoot P))
  dim := (powerBasis' hP).dim
  basis := adeleBasis (powerBasis' hP).basis
  basis_eq_pow := by simp [adeleBasis]

lemma aeval_root_finAdele_surjective (hP : P.Monic) :
    Function.Surjective (aeval (R := 𝔸f E) (root P : 𝔸f (AdjoinRoot P))) := by sorry

lemma aeval_root_finAdele_eq_zero_iff (hP : P.Monic) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q := by sorry

variable [IsCMField E]

lemma aeval_root_finAdele_map_conj_comp [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) =
      star (aeval (root P : 𝔸f (AdjoinRoot P)) q) := by sorry

structure IsFinAdelePresentation (P : E[X]) [Fact (Irreducible P)] [IsCMField (AdjoinRoot P)]
    (ε : (𝔸f E)[X] →ₐ[𝔸f E] 𝔸f (AdjoinRoot P)) : Prop where

  surjective : Function.Surjective ε

  eq_zero_iff (q : (𝔸f E)[X]) : ε q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q

  apply_map (q : E[X]) : ε (q.map (algebraMap E (𝔸f E))) = AdjoinRoot.mk P q

  apply_map_conj_comp {c : E[X]} (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    ε ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) = star (ε q)

lemma adjoinRoot_cm_presentation (hP : P.Monic) {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    ∃ _ : IsCMField (AdjoinRoot P),
      root P * star (root P) = ν ∧
      IsFinAdelePresentation P (aeval (root P : 𝔸f (AdjoinRoot P))) := by sorry

end New

end CMAdjoinRoot
