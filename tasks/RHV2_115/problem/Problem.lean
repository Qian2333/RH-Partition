import Lib.Adelic.Adeles.StrongApproximation
import Lib.Cohomology.Etale.Basic
import Lib.General.Measure.HaarModulus
import Lib.Shimura.ComplexTheta.AppellHumbertData

noncomputable section

section Frames

open NumberField ConjAct Matrix GeneralLinearGroup ComplexOrder Pointwise

namespace New

class CMBase (E : Type*) [Field E] extends CMType E, Nontrivial (InfinitePlace E) where

  v₀ : InfinitePlace E

export CMBase (v₀)

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

def AdelicTorsion : Type :=
  (n → 𝔸f E) ⧸ Submodule.pi Set.univ fun _ : n ↦

      Subalgebra.toSubmodule (R := 𝓞 E) ⟨(Ô E).toSubsemiring, (algebraMap_mem_Ô.2 ·.2)⟩
  deriving AddCommGroup, Module (𝓞 E)

namespace Variety

variable {E n} [DecidableEq n] (β : Matrix n n E) (x : GL n (𝔸f E))

def IsFrameFor : Prop :=
  ∃ ε : (Ô ℚ)ˣ, xᴴ * β.map (algebraMap E (𝔸f E)) * x.1 = finAdeleIncl ℚ E ε • 1

@[simp]
abbrev IsScalarFrame (c : ℚ) : Prop := 0 < c ∧ IsFrameFor ((c : E) • 1) x

lemma IsFrameFor.mul_iff {c : E} {g : GL n (𝔸f E)} (hx : IsFrameFor β x) :
    IsFrameFor (c • β) (x * g) ↔ IsFrameFor (c • 1) g := by sorry

variable (E n)

def abelianDim : ℕ := Fintype.card n * Fintype.card (InfinitePlace E)

def GU : Subgroup (GL n (𝔸f E)) :=
  Subgroup.ofDiv {g : GL n (𝔸f E) | ∃ c : ℚ, IsScalarFrame g c} ⟨1, 1, rfl, 1, by simp⟩ <| by
    rintro g ⟨c, hc, hg⟩ g' ⟨c', hc', hg'⟩

    refine ⟨c'⁻¹ * c, by bound, ?_⟩
    simpa [mul_smul, hg.mul_iff, ← hg'.mul_iff, hc'.ne'] using ⟨1, by simp⟩

def GUPlus : Submonoid (GL n (𝔸f E)) :=
  Submonoid.copy (M := GL n (𝔸f E))
    ((GU E n).toSubmonoid ⊓ ((Ô E).matrix.toSubmonoid.comap (Units.coeHom (Matrix n n (𝔸f E))))⁻¹)
    {g ∈ GU E n | ∀ i j : n, g⁻¹ i j ∈ Ô E} rfl

end Variety

end New

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

lemma mem_GUPlus_iff {g : GL n (𝔸f E)} :
    g ∈ GUPlus E n ↔ g ∈ GU E n ∧ ∀ i j : n, (g⁻¹ : GL n (𝔸f E)) i j ∈ Ô E := by sorry

def torsionClass {E : Type} [Field E] [NumberField E] : (n → 𝔸f E) →ₗ[𝓞 E] AdelicTorsion E n :=
  Submodule.mkQ _

instance : Algebra E ℂ := (Φ v₀).toAlgebra

abbrev toFinGL {E : Type} [Field E] [NumberField E] : GL n E →* GL n (𝔸f E) :=
  GeneralLinearGroup.map (algebraMap E (𝔸f E))

def IsReflection : Prop := ∃ u w : n → ℂ, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1

abbrev IsSignedFrameFor (β : Matrix n n E) : Prop :=
  IsFrameFor β x ∧ ∀ w : InfinitePlace E, (β.map (Φ w) * if w = v₀ then J else 1).PosDef

def IsSignedFrame : Prop := ∃ β : Matrix n n E, IsSignedFrameFor x J β

def ratConj : Matrix n n ℂ := toConjAct (z.map (Φ v₀)) • J

lemma IsReflection.conj {J : Matrix n n ℂ} (z : GL n ℂ) (hJ : IsReflection J) :
    IsReflection (z.val * J * z⁻¹.val) := by sorry

lemma IsFrameFor.conj_iff : IsFrameFor (zᴴ * β * z.val) x ↔ IsFrameFor β (toFinGL z * x) := by sorry

lemma IsSignedFrame.mul {x : GL n (𝔸f E)} {J : Matrix n n ℂ} (h : IsSignedFrame x J) (z : GL n E)
    {g : GL n (𝔸f E)} (hg_GU : g ∈ GU E n) :
    IsSignedFrame (toFinGL z * x * g) (ratConj z J) := by sorry

end New.Variety

end Frames

namespace New

open Matrix Variety QuotientAddGroup

variable {E n : Type} [Field E] [NumberField E] {x y : n → 𝔸f E} {h : Matrix n n (𝔸f E)}

lemma torsionClass_eq_iff : torsionClass x = torsionClass y ↔ ∀ i : n, x i - y i ∈ Ô E := by sorry

@[simp]
lemma torsionClass_eq_zero : torsionClass x = 0 ↔ ∀ i : n, x i ∈ Ô E := by sorry

lemma torsionClass_induction {p : AdelicTorsion E n → Prop} :
    (∀ y : n → 𝔸f E, p (torsionClass y)) → ∀ s : AdelicTorsion E n, p s := by sorry

variable [Fintype n]

lemma exists_nsmul_adelicTorsion_eq_zero (s : AdelicTorsion E n) : ∃ m : ℕ, m ≠ 0 ∧ m • s = 0 := by sorry

lemma isOpen_preimage_torsionClass (s : Set (AdelicTorsion E n)) :
    IsOpen (torsionClass (E := E) (n := n) ⁻¹' s) := by sorry

lemma torsionClass_mulVec_eq_zero (h_mem : ∀ i j : n, h i j ∈ Ô E) (hx : torsionClass x = 0) :
    torsionClass (h *ᵥ x) = 0 := by sorry

end New

section ModuliPoint

open NumberField Matrix

namespace New.Variety

variable (E n : Type) [Field E] [CMBase E] [Fintype n] [DecidableEq n]

abbrev RealVectors : Type := n → InfinitePlace E → ℂ

structure ModuliPoint (ν : ℕ) where

  frame : GL n (𝔸f E)

  reflection : Matrix n n ℂ

  markedPoint : Fin ν → RealVectors E n

  isSignedFrame : IsSignedFrame frame reflection

  isReflection : IsReflection reflection

variable {E n} {V : Type} [FinComplexSpace.{0} V] (ℓ : Matrix n n ℂ)
  (Q : RealVectors E n ≃L[ℝ] V) {ν : ℕ} (K : Subgroup (GL n (𝔸f E))) (z : GL n E)
  (a b : ModuliPoint E n ν)

abbrev cmEmbedding {E : Type} [Field E] [CMType E] : E →+* InfinitePlace E → ℂ := RingHom.pi Φ

variable {E : Type} [Field E] [CMType E] (β : Matrix n n E) in

abbrev realVecAction :
    (n → InfinitePlace E → ℂ) →ₗ[InfinitePlace E → ℂ] n → InfinitePlace E → ℂ :=
  (β.map cmEmbedding).mulVecLin

@[simps!]
def toRealVectors {E : Type} [Field E] [CMType E] : (n → E) →+ n → InfinitePlace E → ℂ :=
  (cmEmbedding (E := E)).toAddMonoidHom.compLeft n

section

variable {E : Type} [Field E] [NumberField E] (g : GL n (𝔸f E))

def frameCoords : (n → E) →ₗ[E] n → 𝔸f E :=
  g⁻¹.1.mulVecLin.restrictScalars E ∘ₗ (Algebra.linearMap E (𝔸f E)).compLeft n

@[simps! -isSimp apply]
def frameTorsionClass : (n → E) →ₗ[𝓞 E] AdelicTorsion E n :=
  torsionClass ∘ₗ (frameCoords g).restrictScalars (𝓞 E)

end

variable {E : Type} [Field E] [CMType E] (g : GL n (𝔸f E)) (S : AddSubgroup (AdelicTorsion E n))
  (Q : RealVectors E n ≃L[ℝ] V) in

def classLattice : Submodule ℤ V :=
  ((S.comap (frameTorsionClass g)).map
    ((Q : RealVectors E n →+ V).comp toRealVectors)).toIntSubmodule

variable {E : Type} [Field E] [CMType E] (g : GL n (𝔸f E)) in

def frameLattice : AddSubgroup (RealVectors E n) :=
  (classLattice g ⊥ (ContinuousLinearEquiv.refl ℝ (RealVectors E n))).toAddSubgroup

def IsPeriodMap : Prop :=
  ∀ w : RealVectors E n,
    Q (Complex.I • fun (i : n) (v : InfinitePlace E) ↦
        ((if v = v₀ then ℓ else 1) *ᵥ fun j : n ↦ w j v) i) =
      Complex.I • Q w

def ModuliPoint.act (g : GUPlus E n) (α : Fin ν → 𝓞 E := 1) : ModuliPoint E n ν where
  frame := a.frame * g
  reflection := a.reflection
  markedPoint i := cmEmbedding (α i).val • a.markedPoint i
  isSignedFrame := by

    obtain ⟨hg_GU, -⟩ := mem_GUPlus_iff.mp g.prop
    simpa [ratConj] using a.isSignedFrame.mul 1 hg_GU
  isReflection := a.isReflection

@[mk_iff]
structure ModuliPoint.IsLevelIso where

  mem_level : b.frame⁻¹ * toFinGL z * a.frame ∈ (K : Subgroup (GL n (𝔸f E)))

  reflection_eq : ratConj z a.reflection = b.reflection

  sub_mem_lattice (i : Fin ν) : realVecAction z (a.markedPoint i) - b.markedPoint i ∈ frameLattice
    b.frame

end New.Variety

end ModuliPoint

section PeriodLattice

open NumberField Matrix Function Submodule Set

namespace New.Variety

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {g : GL n (𝔸f E)}

lemma ker_frameTorsionClass_one : (frameTorsionClass (1 : GL n (𝔸f E))).ker = Submodule.pi ⊤ 1 := by sorry

lemma denseRange_frameCoords : DenseRange (frameCoords g) := by sorry

lemma frameTorsionClass_surjective : Surjective (frameTorsionClass g) := by sorry

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {g g' : GL n (𝔸f E)}
  {V : Type} {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E}
  [FinComplexSpace V] {Q : RealVectors E n ≃L[ℝ] V}

omit [Fintype n] [DecidableEq n] in
lemma toRealVectors_injective : Injective (toRealVectors (E := E) (n := n)) := by sorry

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma toRealVectors_smul (c : 𝓞 E) : toRealVectors (c • y) = cmEmbedding c.val • toRealVectors y := by sorry

lemma mem_classLattice {x : V} :
    x ∈ classLattice g S Q ↔ ∃ y : n → E, frameTorsionClass g y ∈ S ∧ Q (toRealVectors y) = x := by sorry

omit [DecidableEq n] in
@[simp↓]
lemma realVecAction_toRealVectors : realVecAction A (toRealVectors y) = toRealVectors (A *ᵥ y) := by sorry

lemma realVecAction_mem_frameLattice {P : RealVectors E n}
    (h_int : ∀ i j : n,
      ((g'⁻¹ : GL n (𝔸f E)) * A.map (algebraMap E (𝔸f E)) * (g : Matrix n n (𝔸f E))) i j ∈ Ô E)
    (hP : P ∈ frameLattice g) :
    realVecAction A P ∈ frameLattice g' := by sorry

omit [DecidableEq n] in
@[simp]
lemma map_cmEmbedding_mulVec_apply (w : n → InfinitePlace E → ℂ) (i : n) (v : InfinitePlace E) :
    (A.map cmEmbedding *ᵥ w) i v = (A.map (Φ v) *ᵥ fun j : n ↦ w j v) i := by sorry

omit [Fintype n] [DecidableEq n] in

lemma denseRange_toRealVectors : DenseRange (toRealVectors (E := E) (n := n)) := by sorry

instance : DiscreteTopology (classLattice g ⊥ Q) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.836767595._hygCtx._hyg.4", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.836767595._hygCtx._hyg.7", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.836767595._hygCtx._hyg.10", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.836767595._hygCtx._hyg.13", "g", "V", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.836767595._hygCtx._hyg.48", "Q"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.4", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.7", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.10", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.13", "g", "V", "S", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.48", "Q", "inst._@.Lib.Shimura.Uniformisation.AdelicFrames.1840646716._hygCtx._hyg.64"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Variety

end PeriodLattice

section PeriodMultiplication

open Matrix NumberField Module Fintype

namespace New.Variety

variable (E : Type _) (n : Type) [Field E] [CMBase E] [Fintype n]

abbrev BallBase : Type := Fin (card n - 1) → ℂ

abbrev BallFibre : Type _ := (ℂ × BallBase n) × ({v : InfinitePlace E // v ≠ v₀} → n → ℂ)

variable {E n} [DecidableEq n] {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {ℓ : Matrix n n ℂ} {Q : RealVectors E n ≃L[ℝ] V}

lemma smul_eq_re_smul_add_im_smul (a : ℂ) (z : V) : a • z = a.re • z + a.im • Complex.I • z := by sorry

omit [DecidableEq n] in

lemma finrank_eq_abelianDim (Q : RealVectors E n ≃L[ℝ] V) : finrank ℂ V = abelianDim E n := by sorry

lemma IsPeriodMap.finrank_eq_abelianDim (_hQ : IsPeriodMap ℓ Q) : finrank ℂ V = abelianDim E n := by sorry

lemma IsPeriodMap.ratConj_eq (hQ : IsPeriodMap ℓ Q) {J : Matrix n n ℂ}
    {R : RealVectors E n ≃L[ℝ] V'} (hR : IsPeriodMap J R) {z : GL n E} (F : V →ₗ[ℂ] V')
    (hF : ∀ w : RealVectors E n, F (Q w) = R (realVecAction z w)) :
    ratConj z ℓ = J := by sorry

@[simps! apply_apply]
noncomputable def IsPeriodMap.complexMul (h : IsPeriodMap ℓ Q) :
    (InfinitePlace E → ℂ) →+* V →L[ℂ] V where
  toFun c :=
    { Q.arrowCongr Q (c • 1) with
      map_smul' a := by

        simp [Q.surjective.forall, ← h _, ← Q.symm.injective.eq_iff, smul_eq_re_smul_add_im_smul a,
          funext_iff,
          mulVec_apply_eq_sum, Finset.mul_sum, mul_left_comm] }
  map_one' := by simp [DFunLike.ext_iff]
  map_mul' := by simp [mul_smul, DFunLike.ext_iff]
  map_zero' := by simp [DFunLike.ext_iff]
  map_add' := by simp [add_smul, DFunLike.ext_iff]

end New.Variety

end PeriodMultiplication

section TorsionMatrix

open Set Matrix New NumberField Pointwise

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

lemma New.Variety.exists_matrix_torsionClass_eq [DecidableEq n] :
    ∃ h : Matrix n n (𝔸f E), ∀ y : n → E, torsionClass (h *ᵥ frameCoords 1 y) = φ y := by sorry

end TorsionMatrix

end
