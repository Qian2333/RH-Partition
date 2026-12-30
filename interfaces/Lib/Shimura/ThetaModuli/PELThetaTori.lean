import Lib.Shimura.ThetaModuli.FlatClosure
import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.Shimura.Uniformisation.AdelicFrames

noncomputable section

namespace New

open NumberField Variety Submodule ThetaNull

variable {E : Type} [Field E] [CMBase E] {m : Type} [Fintype m]

def Variety.xiForm {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ξ : E) (x y : m → 𝔸f E) : 𝔸f E := algebraMap E (𝔸f E) ξ * star y ⬝ᵥ x

variable (E)

def Variety.HasPadding (E : Type) [Field E] [NumberField E] [IsCMField E]
    (r : ℕ) (c : 𝓞 E) : Prop :=
  ∃ a : Fin (r - 3) → 𝓞 E,
    span ℤ (Set.range a) = ⊤ ∧ star c * c + 3 + ∑ l : Fin (r - 3), star (a l) * a l = r

structure PEL where

  β : 𝓞 E

  level : 𝓞 E

  ξ : E

  rank : ℕ

  paddedNorm : ℕ

  exponentBound : ℕ

  dualTorsion : AddSubgroup (AdelicTorsion E (Fin rank))

  lagrangian : AddSubgroup (AdelicTorsion E (Fin rank))

  star_beta : star β = 1 - β

  three_le_paddedNorm : 3 ≤ paddedNorm

  level_ne_zero : level ≠ 0

  isCutDegree : IsCutDegree dualTorsion exponentBound paddedNorm (thetaRanks dualTorsion paddedNorm)

  mem_torsionBy_level (j : ℕ) (hj : j ≤ exponentBound) (y : AdelicTorsion E (Fin rank))
    (hy : paddedNorm ^ j • y ∈ dualTorsion) :
    y ∈ torsionBy (𝓞 E) (AdelicTorsion E (Fin rank)) level

  odd_card : Odd (Nat.card dualTorsion)

  mem_dualTorsion (y : Fin rank → 𝔸f E) :
    torsionClass y ∈ dualTorsion ↔ ∀ z : Fin rank → 𝔸f E,
      torsionClass z = 0 → ψf E (xiForm ξ y z) = 1

  mem_lagrangian (y : Fin rank → 𝔸f E) :
    torsionClass y ∈ lagrangian ↔
      ∀ z : Fin rank → 𝔸f E, torsionClass z ∈ lagrangian → ψf E (xiForm ξ y z) = 1

  torsion_mem_lagrangian (s : AdelicTorsion E (Fin rank)) (hs : paddedNorm • s = 0) : s ∈ lagrangian

  hasPadding_one : HasPadding E paddedNorm 1

  hasPadding_beta : HasPadding E paddedNorm β

  nonempty : Nonempty (Fin rank)

  xi_im_pos (v : InfinitePlace E) : 0 < (Φ v ξ).im

  xi_re_eq_zero (v : InfinitePlace E) : (Φ v ξ).re = 0

  emb_beta_eq_of_ne (v : InfinitePlace E) (hv : v ≠ v₀) : Φ v (β : E) = Φ v₀ (star (β : E))

  emb_star_beta_ne : Φ v₀ (star (β : E)) ≠ Φ v₀ (β : E)

namespace PEL

variable {E} (D : PEL E)

lemma xi_im_pos_and_re_eq_zero (v : InfinitePlace E) : 0 < (Φ v D.ξ).im ∧ (Φ v D.ξ).re = 0 := by sorry

abbrev Index : Type := Fin D.rank

def levelTorsion : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
  torsionBy (𝓞 E) (AdelicTorsion E D.Index) D.level

lemma dualTorsion_le_levelTorsion : D.dualTorsion ≤ D.levelTorsion.toAddSubgroup := by sorry

attribute [instance] nonempty

instance : Finite D.dualTorsion := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.2493344785._hygCtx._hyg.3", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.2493344785._hygCtx._hyg.6", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def IsGoodAt (w : Ideal (𝓞 E)) : Prop :=

  (↑D.paddedNorm ∉ w ∧ ↑(Nat.card D.dualTorsion) ∉ w) ∧

  ∃ (p : ℕ) (b : ℤ),
    Nat.Prime p ∧ ↑p ∈ w ∧ D.β - (b : ℤ) ∈ w ∧

    IsCoprime (D.β - b) (star D.β - b) ∧

    Ideal.span {D.level} ⊔ w * Ideal.span {↑p, star D.β - b} = ⊤ ∧

    ∃ v : FinPlace E, v ≠ w ∧ ↑p ∈ v.asIdeal ∧ D.β - b ∈ v.asIdeal

def HasClassLaws {S : AlgebraicGeometry.Scheme} {A : CategoryTheory.Over S} [AddObj (S := S) A]
    [ModuleObj (𝓞 E) A] (c : Pic A.left) : Prop :=

  c.ParallelogramLaw ∧
  ∀ ⦃T : CategoryTheory.Over S⦄ (x y : T ⟶ A),

    c.pairing (D.β • x) y = c.pairing x ((1 - D.β) • y) ∧

    c.atPoint y = c.pairing (D.β • y) y + c.atPoint 0

namespace HasClassLaws

variable {D : PEL E} {S : AlgebraicGeometry.Scheme} {A : CategoryTheory.Over S} [AddObj (S := S) A]
  [ModuleObj (𝓞 E) A] {c : Pic A.left}

lemma parallelogramLaw (h_laws : D.HasClassLaws c) : c.ParallelogramLaw := by sorry

lemma pairing_smul_beta (h_laws : D.HasClassLaws c) {T : CategoryTheory.Over S} (x y : T ⟶ A) :
    c.pairing (D.β • x) y = c.pairing x ((1 - D.β) • y) := by sorry

lemma atPoint_eq (h_laws : D.HasClassLaws c) {T : CategoryTheory.Over S} (y : T ⟶ A) :
    c.atPoint y = c.pairing (D.β • y) y + c.atPoint 0 := by sorry

end HasClassLaws

end PEL

end New

section RiemannFormAdelic

open Matrix FourierTransform Finset AddChar

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

noncomputable def polarisationForm (β : Matrix D.Index D.Index E) := by
  apply LinearMap.mk₂ ℝ fun y z : RealVectors E D.Index ↦
    ∑ v, 2 * (Φ v D.ξ * star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v)).re

  all_goals
    simp [mulVec, dotProduct, mul_sum, -sum_sub_distrib, ← sum_add_distrib]
    grind

structure _root_.New.ThetaTori.PeriodMap (g : GL D.Index (𝔸f E)) (ℓ : Matrix D.Index D.Index ℂ)
    (V : Type) [FinComplexSpace V] where

  formMatrix : Matrix D.Index D.Index E

  realEquiv : RealVectors E D.Index ≃L[ℝ] V

  automorphyForm : ThetaTori.LatticeForm (classLattice g ⊥ realEquiv)

  isFrameFor : IsFrameFor formMatrix g

  isPeriodMap : IsPeriodMap ℓ realEquiv

  re_symm (u v : V) : (automorphyForm u v).re = (automorphyForm v u).re

  riemannForm_eq (y z : RealVectors E D.Index) :
      automorphyForm.riemannForm (realEquiv y) (realEquiv z) = polarisationForm D formMatrix y z

  isPosRiemann : IsPosRiemann automorphyForm

variable {D : PEL E} {β : Matrix D.Index D.Index E} {g : GL D.Index (𝔸f E)}

lemma ψf_unit_mul_eq_one_iff (ν : (Ô ℚ)ˣ) {a : 𝔸f E} :
    ψf E (finAdeleIncl ℚ E ν * a) = 1 ↔ ψf E a = 1 := by sorry

@[simp]
lemma polarisationForm_toRealVectors (y z : D.Index → E) :
    polarisationForm D β (toRealVectors y) (toRealVectors z) =
      Algebra.trace ℚ E (D.ξ * star z ⬝ᵥ β *ᵥ y) := by sorry

private lemma frameCoords_eq_mulVec (y : D.Index → E) :
    frameCoords g y = (g⁻¹).val *ᵥ (algebraMap E (𝔸f E) ∘ y) := by sorry

lemma fourierChar_polarisationForm {a : 𝔸f E}
    (h_gram : g.valᴴ * β.map (algebraMap E (𝔸f E)) * g.val = a • 1) (y z : D.Index → E) :
    𝐞 (polarisationForm D β (toRealVectors y) (toRealVectors z)) =
      ψf E (a * xiForm D.ξ (frameCoords g y) (frameCoords g z)) := by sorry

end New.Variety

end RiemannFormAdelic

namespace New

open AddSubgroup Submodule Variety Complex Function NumberField AddChar Set thetaSpace
  IsAppellHumbert PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

def PEL.rescaledBeta : 𝓞 E := Nat.card D.dualTorsion • D.β - ↑(Nat.card D.dualTorsion / 2)

lemma PEL.lagrangian_le_dualTorsion : D.lagrangian ≤ D.dualTorsion := by sorry

def PEL.rTorsion : AddSubgroup (AdelicTorsion E D.Index) :=
  AddSubgroup.comap (nsmulAddMonoidHom D.paddedNorm) ⊥

namespace ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}

def ratLift (g : GL n (𝔸f E)) (s : AdelicTorsion E n) : n → E :=
  surjInv (frameTorsionClass_surjective (g := g)) s -
    surjInv (frameTorsionClass_surjective (g := g)) 0

@[simp]
lemma frameTorsionClass_ratLift (s : AdelicTorsion E D.Index) :
    frameTorsionClass g (ratLift g s) = s := by sorry

def PeriodMap.intAction : 𝓞 E →+* V →L[ℂ] V :=
  x.isPeriodMap.complexMul.comp (cmEmbedding.comp (algebraMap (𝓞 E) E))

variable (D g ℓ V) in

structure ThetaTorus extends PeriodMap D g ℓ V where

  reflection : IsReflection ℓ

  adjoint (c : 𝓞 E) (y z : V) :
      automorphyForm (toPeriodMap.intAction c y) z = automorphyForm y
        (toPeriodMap.intAction (star c) z)

  exists_std_equiv : ∃ e : V ≃ₗ[ℂ] BallFibre E D.Index, ∀ a : 𝓞 E,
    e.1 ∘ₗ toPeriodMap.intAction a ∘ₗ e.symm.1 =
      .prodMap (.prodMap (Φ v₀ a.val • 1) (star (Φ v₀ a.val) • 1)) (.piMap (Φ ·.1 a • 1))

namespace PeriodMap

abbrev latticeOver (S : AddSubgroup (AdelicTorsion E D.Index)) : Submodule ℤ V :=
  classLattice g S x.realEquiv

abbrev periodLattice : Submodule ℤ V := x.latticeOver ⊥

abbrev multiplier : V → ℂ := canonicalMultiplier x.automorphyForm (x.intAction D.rescaledBeta)

abbrev periodPoint (y : D.Index → E) : V := x.realEquiv (toRealVectors y)

def torsionLift (s : AdelicTorsion E D.Index) : V := x.periodPoint (ratLift g s)

attribute [instance] isPosRiemann

@[simp]
lemma torsionLift_zero : x.torsionLift 0 = 0 := by sorry

@[simp]
lemma mem_latticeOver : x.periodPoint y ∈ x.latticeOver S ↔ frameTorsionClass g y ∈ S := by sorry

lemma latticeOver_mono (h_le : S ≤ S') : x.latticeOver S ≤ x.latticeOver S' := by sorry

lemma dualLattice_inf_latticeOver_top
    (h_ann : ∀ y : D.Index → 𝔸f E,
      torsionClass y ∈ S' ↔ ∀ w : D.Index → 𝔸f E, torsionClass w ∈ S → ψf E (xiForm D.ξ y w) = 1) :
    x.automorphyForm.dualLattice (L := x.latticeOver S) ⊓ x.latticeOver ⊤ = x.latticeOver S' := by sorry

lemma intAction_mem_periodLattice (c : 𝓞 E) :
    ∀ l ∈ x.periodLattice, x.intAction c l ∈ x.periodLattice := by sorry

lemma nsmul_mem_latticeOver {m : ℕ} (hm : m ≠ 0) :
    m • u ∈ x.latticeOver S ↔ u ∈ x.latticeOver (S.comap (nsmulAddMonoidHom m)) := by sorry

private lemma toAddSubgroup_latticeOver :
    (x.latticeOver S).toAddSubgroup =
      (S.comap (frameTorsionClass g : (D.Index → E) →+ AdelicTorsion E D.Index)).map
        ((x.realEquiv : RealVectors E D.Index →+ V).comp toRealVectors) := by sorry

lemma relIndex_latticeOver :
    (x.latticeOver S).toAddSubgroup.relIndex (x.latticeOver S').toAddSubgroup = S.relIndex S' := by sorry

lemma card_nsmul_mem_periodLattice (h : u ∈ x.latticeOver D.dualTorsion) :
    Nat.card D.dualTorsion • u ∈ x.periodLattice := by sorry

lemma intAction_rescaledBeta_mem_latticeOver (h_le : S ≤ D.dualTorsion) (hu : u ∈ x.latticeOver S) :
    x.intAction D.rescaledBeta u ∈ x.latticeOver S := by sorry

lemma riemannForm_intAction_rescaledBeta (u w : V) :
    x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) w =
      x.automorphyForm.riemannForm u w - x.automorphyForm.riemannForm u
        (x.intAction D.rescaledBeta w) := by sorry

lemma isAppellHumbert_of_le {L : Submodule ℤ V} (hL : L ≤ x.latticeOver D.lagrangian) :
    IsAppellHumbert (L := L) x.automorphyForm x.multiplier := by sorry

instance isAppellHumbert_periodLattice : IsAppellHumbert x.automorphyForm x.multiplier := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.3822919906._hygCtx._hyg.4", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.3822919906._hygCtx._hyg.7", "D", "g", "ℓ", "V", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.3822919906._hygCtx._hyg.42", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isAppellHumbert_latticeOver_lagrangian :
    IsAppellHumbert (L := x.latticeOver D.lagrangian) x.automorphyForm x.multiplier := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.1830020431._hygCtx._hyg.4", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.1830020431._hygCtx._hyg.7", "D", "g", "ℓ", "V", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.1830020431._hygCtx._hyg.42", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma dualLattice_le_latticeOver_top :
    x.automorphyForm.dualLattice (L := x.latticeOver S) ≤ x.latticeOver ⊤ := by sorry

lemma dualLattice_periodLattice : x.automorphyForm.dualLattice = x.latticeOver D.dualTorsion := by sorry

instance discreteTopology_latticeOver_lagrangian : DiscreteTopology (x.latticeOver D.lagrangian) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.2198290281._hygCtx._hyg.4", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.2198290281._hygCtx._hyg.7", "D", "g", "ℓ", "V", "inst._@.Lib.Shimura.ThetaModuli.PELThetaTori.2198290281._hygCtx._hyg.42", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma sub_mem_periodLattice_iff :
    x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔
      frameTorsionClass g y = frameTorsionClass g z := by sorry

lemma torsionLift_mem_latticeOver : x.torsionLift s ∈ x.latticeOver D.dualTorsion := by sorry

lemma riemannPhase_rescaledBeta_eq (hu : u ∈ x.latticeOver D.dualTorsion)
    (hy : x.periodPoint y ∈ x.latticeOver D.dualTorsion)
    (hzy : frameTorsionClass g z = frameTorsionClass g y) :
    x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.periodPoint y) =
      x.automorphyForm.riemannPhase (x.periodPoint z) ((Nat.card D.dualTorsion / 2) • u) := by sorry

def bicharacter (h : u ∈ x.latticeOver D.dualTorsion) : AddChar D.dualTorsion ℂ where
  toFun s := x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.torsionLift s)
  map_zero_eq_one' := by simp

  map_add_eq_mul' s t := by
    simp [riemannPhase_rescaledBeta_eq (z := ratLift g s + ratLift g t),
      riemannPhase_rescaledBeta_eq _ h _ rfl, add_mem, h, RealComplexForm.riemannPhase, torsionLift,
      periodPoint, map_add_eq_mul]

lemma bicharacter_neg_eq_swap :
    x.bicharacter (x.torsionLift_mem_latticeOver s) (-t) = x.bicharacter
      (x.torsionLift_mem_latticeOver t) s := by sorry

lemma mem_lagrangian_of_bicharacter_sq
    (h_sq : ∀ l : D.lagrangian.addSubgroupOf D.dualTorsion,
      x.bicharacter (x.torsionLift_mem_latticeOver s) l ^ 2 = 1) :
    ↑s ∈ D.lagrangian := by sorry

lemma exists_generator_thetaSpace :
    ∃ θ : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
      θ ≠ 0 ∧ ∀ f : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
        ∃ c : ℂ, c • θ = f := by sorry

def lagrangianTheta : V → ℂ :=
  x.exists_generator_thetaSpace.choose

lemma lagrangianTheta_mem_thetaSpace_lagrangian :
    x.lagrangianTheta ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      x.multiplier := by sorry

lemma lagrangianTheta_ne_zero : x.lagrangianTheta ≠ 0 := by sorry

lemma exists_smul_lagrangianTheta_eq {f : V → ℂ}
    (hf : f ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier) :
    ∃ c : ℂ, c • x.lagrangianTheta = f := by sorry

def thetaCoord : V → ℂ :=
  normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.torsionLift t) x.lagrangianTheta

@[simp] lemma thetaCoord_mem_thetaSpace :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace x.multiplier := by sorry

lemma thetaCoord_mem_thetaSpace_lagrangian :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      fun l : V ↦ x.multiplier l * x.automorphyForm.riemannPhase l (x.torsionLift t) := by sorry

lemma thetaCoord_ne_zero : x.thetaCoord t ≠ 0 := by sorry

lemma thetaCoord_eq_of_mem_lagrangian (h_mem : ↑s ∈ D.lagrangian) :
    x.thetaCoord s = x.thetaCoord 0 := by sorry

end PeriodMap

end ThetaTori

namespace ThetaTori

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E} {V : Type} [FinComplexSpace V]
  (x : PeriodMap D g ℓ V) {s t : D.dualTorsion} {u : V} {S : AddSubgroup (AdelicTorsion E D.Index)}
  {S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

lemma thetaCoord_eq_normalizedShift (y : D.Index → E) (hy : frameTorsionClass g y = t) :
    x.thetaCoord t =
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
        x.lagrangianTheta := by sorry

lemma periodPoint_mem_latticeOver_of_frameTorsionClass_eq (hy : frameTorsionClass g y = s) :
    x.periodPoint y ∈ x.latticeOver D.dualTorsion := by sorry

lemma thetaShift_thetaCoord (hy : frameTorsionClass g y = s) (t : D.dualTorsion) :
    x.automorphyForm.thetaShift (x.periodPoint y) (x.thetaCoord t) =
      (x.multiplier (x.periodPoint y) *
          x.bicharacter (x.periodPoint_mem_latticeOver_of_frameTorsionClass_eq hy) t) •
        x.thetaCoord (s + t) := by sorry

lemma exists_thetaCoord_sign_smul (m : ℤˣ) :
    ∃ ε : ℂ, ∀ (z : V) (t : D.dualTorsion),
      x.thetaCoord t (m.val • z) = ε * x.thetaCoord (m.val • t) z := by sorry

attribute [irreducible] thetaCoord bicharacter

lemma valuation_multiplier_mul_bicharacter_eq_one (v : Valuation ℂ NNReal)
    (hu : u ∈ x.latticeOver D.dualTorsion) :
    v (x.multiplier u * x.bicharacter hu t) = 1 := by sorry

lemma hasGoodReduction_one :
    HasGoodReduction x.automorphyForm x.multiplier (1 : Valuation ℂ NNReal) D.paddedNorm := by sorry

lemma thetaNorm_thetaCoord (v : Valuation ℂ NNReal) (i : D.dualTorsion) :
    x.automorphyForm.thetaNorm v (x.thetaCoord i) = x.automorphyForm.thetaNorm v
      (x.thetaCoord 0) := by sorry

lemma formSpan_eq_normBall (v : Valuation ℂ NNReal)
    (hG : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    formSpan v.valuationSubring x.thetaCoord (D.paddedNorm ^ j) =
    (hG.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) := by sorry

lemma thetaCoord_vector_ne_zero (z : V) : (x.thetaCoord · z) ≠ 0 := by sorry

end PeriodMap

end ThetaTori

end New

end
