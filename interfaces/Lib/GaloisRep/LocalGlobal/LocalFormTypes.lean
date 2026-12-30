import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.LocalGL.Shintani.LiftingGreenCharacters

namespace New

section LocalRep

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ) {w : FinPlace E} (hw : star w ≠ w)

noncomputable abbrev Patching.embedAtSplit {E : Type _} [Field E] [NumberField E]
    [NumberField.IsCMField E] {w : FinPlace E} (hw : star w ≠ w) :
    GL (Fin (Fintype.card n)) (LocField w) →* Gf E n :=
  (ofSplitPlace hw).comp (reindexGL (Fintype.equivFin n)).symm.toMonoidHom

noncomputable abbrev Patching.localFormRep :
    Rep.{0, 0, 0} ℂ (GL (Fin (Fintype.card n)) (LocField w)) :=
  Rep.of ((V.formTranslation κ).comp (embedAtSplit hw))

end LocalRep

section LocalTranslates

open Set Fintype Submodule Module End Gf Patching

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E} {w : FinPlace E} {hw : star w ≠ w}
  {x : localFormRep V κ hw}

instance : IsSmoothRep (localFormRep V κ hw).ρ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.491566688._hygCtx._hyg.4", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.491566688._hygCtx._hyg.7", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.491566688._hygCtx._hyg.10", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.491566688._hygCtx._hyg.13", "V", "κ", "w", "hw"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance :
    Module.Finite ℂ
      ((cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf
        (levelSpace (localFormRep V κ hw).ρ proIwahori)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.3470252447._hygCtx._hyg.4", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.3470252447._hygCtx._hyg.7", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.3470252447._hygCtx._hyg.10", "inst._@.Lib.GaloisRep.LocalGlobal.LocalFormTypes.3470252447._hygCtx._hyg.13", "V", "κ", "w", "hw", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (V κ) in

noncomputable def Space.invariantForm : V.forms κ →ₗ⋆[ℂ] V.forms κ →ₗ[ℂ] ℂ :=
  (V.exists_isUnitary_formTranslation κ).choose

variable (V κ) in
lemma Space.isUnitary_formTranslation : IsUnitary (V.formTranslation κ) (V.invariantForm κ) := by sorry

lemma isUnitary_localFormRep : IsUnitary (localFormRep V κ hw).ρ (V.invariantForm κ) := by sorry

lemma IsEigenform.of_mem_cyclicSpan {y : localFormRep V κ hw} {P : FinPlace E → Polynomial ℂ}
    (hx_eig : IsEigenform x.val P) (hy : y ∈ cyclicSpan (localFormRep V κ hw).ρ x) (hy_ne : y ≠ 0) :
    IsEigenform y.val P := by sorry

lemma hasHeckePolyAt_iff_localFormRep {P : Polynomial ℂ} :
    HasHeckePolyAt x.val w hw P ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) ∧
      ∃ t : ℕ → ℂ,
        P = heckePoly w.q (card n) t ∧ ∀ j : ℕ, heckeGL (localFormRep V κ hw).ρ j x = t j • x := by sorry

end LocalTranslates

section ParahoricTypeLabel

open NumberField Matrix Polynomial Fintype Function Fin Set MulChar Finset

attribute [local instance low] Fintype.ofFinite

variable {E n M K ρ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} [Field K] [Algebra (ResField w) K] [Fintype ρ] [DecidableEq ρ] {s : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL ρ (ResField w)) V}

def HasParahoricType (f : Gf E n → M → ℂ) (hw : w.IsSplit) (e : ρ ↪ n) (b : n → Fin (s + 1))
    (ψ : MulChar (ResField w) ℂ) (χ : Fin s → MulChar (ResField w) ℂ)
    (F : GL ρ (ResField w) → Gf E n → M → ℂ) : Prop :=

  (∀ i : n, b i = 0 ↔ i ∈ Set.range e) ∧

  ∀ (k : intGL n Valued.v.integer) (x : GL ρ (ResField w)) (h : reduceGL k ∈ parabolic b),
    submatrix (reduceGL k) e e = x.val →
    rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f =
      (∏ l : Fin s, χ l (blockHom b l.succ ⟨reduceGL k, h⟩).det.val) • ψ x.det.val • F x

def HasProductLabel (f : Gf E n → M → ℂ) (hw : star w ≠ w) (T : MulChar K ℂ) [IsFaithfulMulChar K T]
    (d : ℕ) (c : (ResField w)[X]) (χ : Fin s → MulChar (ResField w) ℂ) (t : Fin s → ℕ) : Prop :=

  IsLabel d c ∧

  Separable (c * ∏ l : Fin s, (X - C (charName T (χ l)).val)) ∧

  d + ∑ l : Fin s, t l = Fintype.card n ∧

  HasLabel f hw (labelChar T c * ∏ l : Fin s, (detChar (χ l)).rankPart (t l)).evalGL

omit [IsCMField E] in

private lemma surjective_reindexGL_comp_blockHom_zero {e : ρ ↪ n} {b : n → Fin (s + 1)}
    (h_block : ∀ i : n, b i = 0 ↔ i ∈ Set.range e) :
    Surjective
      ((reindexGL ((Equiv.subtypeEquivRight h_block).trans e.toEquivRange.symm)).toMonoidHom.comp
        (blockHom b 0) : parabolic b →* GL ρ (ResField w)) := by sorry

private lemma _root_.Polynomial.separable_mul_prod_X_sub_C_of_squarefree {F : Type*} [Field F]
    [PerfectField F] {s : ℕ} {a : F[X]} {x : Fin s → F} (ha : Squarefree a) (hx : Injective x)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (x l)) : (a * ∏ l : Fin s, (X - C (x l))).Separable := by sorry

lemma HasParahoricType.hasProductLabel {f : Gf E n → M → ℂ} {hw : w.IsSplit} {e : ρ ↪ n} {y : V}
    {b : n → Fin (s + 1)} {c : (ResField w)[X]} {ψ : MulChar (ResField w) ℂ}
    {χ : Fin s → MulChar (ResField w) ℂ} (L : V →ₗ[ℂ] Gf E n → M → ℂ) (hL : Injective L)
    (h_idem : σ.asAlgebraHom (labelIdem ρ c) y ≠ 0)
    (h_type : HasParahoricType f hw e b ψ χ fun x : GL ρ (ResField w) ↦ L (σ x y))
    (hχ : Injective χ) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    let a : (ResField w)[X] := c.scaleRoots (charName T ψ)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (charName T (χ l)).val) →
    HasProductLabel f hw T (Fintype.card ρ) a χ fun l : Fin s ↦
      Fintype.card {i // b i = l.succ} := by sorry

end ParahoricTypeLabel

end New
