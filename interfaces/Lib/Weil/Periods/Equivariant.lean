import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Lib.Weil.Periods.Grading

open MeasureTheory Matrix
noncomputable section
namespace New.Grading
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

def leviPart : Y.besselGroup →* G E (1 : X → ℤˣ) := Y.exists_besselGroup_proj.choose

@[fun_prop]
lemma continuous_leviPart : Continuous Y.leviPart := by sorry

lemma mul_inv_inclX_leviPart_mem (r : Y.besselGroup) :
    r * (Y.inclX (Y.leviPart r))⁻¹ ∈ Y.unipotent := by sorry

lemma leviPart_inclX (a : G E (1 : X → ℤˣ)) :
    Y.leviPart ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a := by sorry

lemma leviPart_eq_one_iff {r : Y.besselGroup} : Y.leviPart r = 1 ↔ (r : G E ε) ∈ Y.unipotent := by sorry

lemma leviPart_mem_Gamma {r : Y.besselGroup} (hr : (r : G E ε) ∈ V.Γ) :
    Y.leviPart r ∈ (stdSpace E X).Γ := by sorry

lemma leviPart_mul_inclX {u : G E ε} (hu : u ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)) :
    Y.leviPart ⟨u * Y.inclX a,
      mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ = a := by sorry

omit [Fintype X] in

lemma mk_one_snd_mem_unipotent {u : G E ε} (hu : u ∈ Y.unipotent) : (1, u.2) ∈ Y.unipotent := by sorry

lemma inclX_mk_one_snd (a : G E (1 : X → ℤˣ)) : Y.inclX (1, a.2) = (1, (Y.inclX a).2) := by sorry

lemma leviPart_snd_eq_one {r : Y.besselGroup} (hr : (r : G E ε).2 = 1) :
    (Y.leviPart r).2 = 1 := by sorry

def degreePart (d : ℤ) : Matrix ι ι (𝔸 E) →+ Matrix ι ι (𝔸 E) where
  toFun A := of fun b a ↦ if Y.gradeOf b = Y.gradeOf a + d then A b a else 0
  map_zero' := Matrix.ext fun b a ↦ by simp
  map_add' A B := Matrix.ext fun b a ↦ by
    by_cases h : Y.gradeOf b = Y.gradeOf a + d <;> simp [h]

omit [Fintype X] in
lemma degreePart_apply (d : ℤ) (A : Matrix ι ι (𝔸 E)) (b a : ι) :
    Y.degreePart d A b a = if Y.gradeOf b = Y.gradeOf a + d then A b a else 0 := by sorry

omit [Fintype X] in

lemma degreePart_eq_zero {d d' : ℤ} {A : Matrix ι ι (𝔸 E)}
    (hA : HasDegreeGe Y.gradeOf Y.gradeOf d' A) (hd : d < d') : Y.degreePart d A = 0 := by sorry

omit [Fintype X] in
lemma degreePart_one {d : ℤ} (hd : d ≠ 0) : Y.degreePart d 1 = 0 := by sorry

omit [Fintype X] in

lemma degreePart_two_ratCoordMatrix_mul {u u' : G E ε}
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hu' : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u' - 1)) :
    Y.degreePart 2 (V.ratCoordMatrix (u * u')) =
      Y.degreePart 2 (V.ratCoordMatrix u) + Y.degreePart 2 (V.ratCoordMatrix u') := by sorry

omit [Fintype X] in

lemma shift_apply_eq_zero {a b : ι} (hab : Y.gradeOf b ≠ Y.gradeOf a + 2) : Y.shift a b = 0 := by sorry

omit [Fintype X] in

lemma trace_shift_mul (A : Matrix ι ι (𝔸 E)) :
    (Y.shift * A).trace = (Y.shift * Y.degreePart 2 A).trace := by sorry

lemma commute_shift_ratCoordMatrix_inclX (a : G E (1 : X → ℤˣ)) :
    Commute Y.shift (V.ratCoordMatrix (Y.inclX a)) := by sorry

lemma hasDegreeGe_conj {d : ℤ} {r u : G E ε} (hr : r ∈ Y.besselGroup)
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf d (V.ratCoordMatrix u - 1)) :
    HasDegreeGe Y.gradeOf Y.gradeOf d (V.ratCoordMatrix (r * u * r⁻¹) - 1) := by sorry

variable [WeilData E]

def unipotentChar (u : G E ε) : ℂ :=
  stdAddChar E (↑(WeilData.j / 2 : E) * (Y.shift * V.ratCoordMatrix u).trace)

omit [Fintype X] in
@[fun_prop]
lemma continuous_unipotentChar : Continuous Y.unipotentChar := by sorry

omit [Fintype X] in

lemma unipotentChar_mul {u u' : G E ε}
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hu' : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u' - 1)) :
    Y.unipotentChar (u * u') = Y.unipotentChar u * Y.unipotentChar u' := by sorry

omit [Fintype X] in

lemma unipotentChar_of_mem_Gamma {u : G E ε} (hu : u ∈ V.Γ) : Y.unipotentChar u = 1 := by sorry

lemma unipotentChar_conj (a : G E (1 : X → ℤˣ)) (u : G E ε) :
    Y.unipotentChar (Y.inclX a * u * (Y.inclX a)⁻¹) = Y.unipotentChar u := by sorry

structure IsEquivariant (W : Y.besselGroup → ℂ) : Prop where

  continuous : Continuous W

  rat_mul : ∀ γ : Y.besselGroup, (γ : G E ε) ∈ V.Γ → ∀ r : Y.besselGroup, W (γ * r) = W r

  unipotent_mul : ∀ u : Y.besselGroup,
    HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) →
      ∀ r : Y.besselGroup, W (u * r) = Y.unipotentChar u * W r

variable {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) X κ e)

def sourceFn (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) X κ e)
    (r : Y.besselGroup) : ℂ :=
  Y.unipotentChar (r * (Y.inclX (Y.leviPart r))⁻¹) * algFormCoeff 1 t φ (Y.leviPart r)

lemma sourceFn_mul {u : G E ε} (hu : u ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn t φ ⟨u * Y.inclX a,
        mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ =
      Y.unipotentChar u * algFormCoeff 1 t φ a := by sorry

lemma sourceFn_gramForm_mul_inclX (v : WeylIndex X κ → ℂ) {u : G E ε} (hu : u ∈ Y.unipotent)
    (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn (gramForm v) φ ⟨u * Y.inclX a,
        mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ =
      Y.unipotentChar u * gramForm (conjWeylRep κ e a.1 v) (φ.1 a.2) := by sorry

lemma sourceFn_inclX (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn t φ ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = algFormCoeff 1 t φ a := by sorry

omit [WeilData E] in

private lemma algFormRep_apply (a g : Gf E X) (φ : AlgForm (E := E) X κ e) :
    (algFormRep κ e a φ : Gf E X → WeylIndex X κ → ℂ) g =
      (φ : Gf E X → WeylIndex X κ → ℂ) (g * a) := by sorry

lemma sourceFn_mul_inclX (r : Y.besselGroup) (a : Gf E X) :
    Y.sourceFn t φ (r * ⟨Y.inclX (1, a), Y.inclX_mem_besselGroup (1, a)⟩) =
      Y.sourceFn t (algFormRep κ e a φ) r := by sorry

lemma sourceFn_add (ψ : AlgForm (E := E) X κ e) (r : Y.besselGroup) :
    Y.sourceFn t (φ + ψ) r = Y.sourceFn t φ r + Y.sourceFn t ψ r := by sorry

lemma sourceFn_smul (c : ℂ) (r : Y.besselGroup) :
    Y.sourceFn t (c • φ) r = c * Y.sourceFn t φ r := by sorry

lemma sourceFn_smul_left (c : ℂ) (r : Y.besselGroup) :
    Y.sourceFn (c • t) φ r = c * Y.sourceFn t φ r := by sorry

lemma isEquivariant_sourceFn (hs : Odd s) (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ)
    (φ : AlgForm (E := E) X κ e) : Y.IsEquivariant (Y.sourceFn t φ) := by sorry

variable {Y t φ} in

lemma IsEquivariant.eq_sourceFn {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W) (hs : Odd s)
    (h_levi : ∀ a : G E (1 : X → ℤˣ),
      W ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = algFormCoeff 1 t φ a) :
    W = Y.sourceFn t φ := by sorry

def besselReal : Subgroup (GInf E ε) := Y.besselGroup.comap (MonoidHom.inl (GInf E ε) (Gf E ι))

instance : IsClosed (Y.besselReal : Set (GInf E ε)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "ι", "X", "inst._@.Lib.Weil.Periods.Equivariant.731205361._hygCtx._hyg.5", "inst._@.Lib.Weil.Periods.Equivariant.731205361._hygCtx._hyg.8", "inst._@.Lib.Weil.Periods.Equivariant.731205361._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.Equivariant.731205361._hygCtx._hyg.14", "inst._@.Lib.Weil.Periods.Equivariant.731205361._hygCtx._hyg.20", "s", "ε", "N", "V", "Y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Grading

end
