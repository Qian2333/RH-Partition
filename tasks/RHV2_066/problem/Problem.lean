import Lib.DiscreteSeries.Haar.CayleyChart

noncomputable section

section DiscreteSeriesDefs

open Matrix MeasureTheory Finset Fintype Equiv Int ComplexConjugate Norms.Operator

namespace New

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (l : n → ℤ) (J g : Matrix n n ℂ)

def unitaryLie : Submodule ℝ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | Xᴴ * J + J * X = 0}
  add_mem' := by grind [conjTranspose_add, add_mul, mul_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [star_trivial, ← smul_add]

@[simps! coe_val]
def expU {J : Matrix n n ℂ} (X : unitaryLie J) : U J where
  val := X.1.isUnit_exp.unit
  property := by

    have h_semiconj : SemiconjBy J X.1 (-X.1ᴴ) :=
      (eq_neg_of_add_eq_zero_right X.2).trans (neg_mul X.1ᴴ J).symm

    simpa [U, ← exp_conjTranspose] using! h_semiconj.exp_neg_mul_mul_exp_eq_self

def weightMinors : ℂ := ∏ᶠ t : ℤ, principalMinor g (fun i ↦ t ≤ l i) / if t ≤ 0 then g.det else 1

abbrev gapThreshold (n : Type*) [Fintype n] (A : ℕ) : ℕ := 500 * Fintype.card n ^ 3 + A

def twoRho (r : n → n → Prop) [DecidableRel r] (i : n) : ℤ :=
  (#{j : n | r i j ∧ l j < l i} - #{j : n | r i j ∧ l i < l j} : ℤ)

def paramAddRho (i : n) : ℤ := (l i + twoRho l ⊤ i) / 2

def weylDimensionPoly : ℝ :=
  (∏ i : n, ∏ j : n with l j < l i, (l i - l j : ℝ) / 2) /
    ∏ i ∈ Finset.range (Fintype.card n), ↑i.factorial

def maxCompactU : Subgroup (U (signMatrix ε)) := (U 1).subgroupOf (U (signMatrix ε))

instance : CompactSpace (maxCompactU ε) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.FlenstedJensen.Defs.247929726._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.FlenstedJensen.Defs.247929726._hygCtx._hyg.6", "ε"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def haarK : Measure (maxCompactU ε) := Measure.haarMeasure ⊤

@[simp]
def entryMask (r : n → n → Prop) [DecidableRel r] : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun Z := Matrix.of fun i j ↦ if r i j then Z i j else 0
       map_add' := by aesop
       map_smul' := by aesop } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)

def blockDiagPart : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j

abbrev HCParam {n : Type*} (_ : n → ℤˣ) : Type _ := n → ℤ

abbrev toHCParam : HCParam ε := l

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

abbrev compactForm : HCParam (1 : n → ℤˣ) := toHCParam 1 l

abbrev kTypeNormSq : ℝ := ∫ k : maxCompactU ε, ‖weightMinors l k.val‖ ^ 2 ∂haarK ε

class HasGap (h : outParam ℕ) where

  injective : Function.Injective l

  parity (i : n) : Even (l i + Fintype.card n - 1)

  gap (i j : n) : ε i ≠ ε j → 2 * h ≤ |l i - l j|

abbrev HasLargeGap (A : ℕ) : Prop := l.HasGap (gapThreshold n A)

def lowestKType : HCParam ε := fun i ↦ paramAddRho l i - twoRho l (fun i j ↦ ε i = ε j) i

def casimirValue : ℝ := ∑ i : n, (l i ^ 2 - twoRho l ⊤ i ^ 2 : ℝ) / 4

def flenstedJensen : ℂ :=
  (∫ k : maxCompactU ε, weightMinors l.lowestKType (g * k.val) *
      conj (weightMinors l.lowestKType k.val) /
      weightMinors (-paramAddRho l) ((k.val : Matrix n n ℂ)ᴴ * z * k.val) ∂haarK ε) /
    l.lowestKType.kTypeNormSq

def dsCoeff : ℂ := l.flenstedJensen (blockDiagPart ε g) ((blockDiagPart ε g)⁻¹ * g)

def formalDegree : ℝ := (∫ g : USign ε, ‖l.dsCoeff g‖ ^ 2)⁻¹

def dsKernel (g : USign ε) : ℂ := l.formalDegree * conj (l.dsCoeff g)

end HCParam

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

namespace Exchange

variable {α β : Type*} [Fintype α] [Fintype β] (a : α → ℤˣ) {b : β → ℤˣ}

@[local simp]
def negCount : ℕ := Fintype.card {x // a x = -1}

lemma negCount_neg_add : negCount (-a) + negCount a = Fintype.card α := by sorry

@[simp]
lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b := by sorry

lemma negCount_one : negCount (1 : α → ℤˣ) = 0 := by sorry

lemma negCount_neg_one : negCount (-1 : α → ℤˣ) = Fintype.card α := by sorry

@[simp]
lemma negCount_one_and_neg_one :
    negCount (1 : α → ℤˣ) = 0 ∧ negCount (-1 : α → ℤˣ) = Fintype.card α := by sorry

lemma _root_.New.exists_equiv_comp_eq_of_negCount_eq {a : α → ℤˣ}
    (h_card : Fintype.card α = Fintype.card β)
    (h_neg : negCount a = negCount b) : ∃ e : α ≃ β, b ∘ e = a := by sorry

end Exchange

end New

end DiscreteSeriesDefs

section RhoArithmetic

open Finset Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

theorem abs_twoRho_le (r : n → n → Prop) [DecidableRel r] (i : n) (l : n → ℤ) :
    |twoRho l r i| ≤ Fintype.card n := by sorry

theorem twoRho_neg (r : n → n → Prop) [DecidableRel r] (i : n) (l : n → ℤ) :
    twoRho (-l) r i = -twoRho l r i := by sorry

theorem card_lt_add_card_gt_add_one {l : n → ℤ} (hl : l.Injective) (i : n) :
    #{j : n | l j < l i} + #{j : n | l i < l j} + 1 = Fintype.card n := by sorry

theorem two_mul_paramAddRho (hg : l.HasGap h) (i : n) :
    2 * paramAddRho l i = l i + twoRho l ⊤ i := by sorry

@[local grind .]
theorem two_mul_lowestKType (hg : l.HasGap h) (i : n) :
    2 * l.lowestKType i =
      l i + twoRho l (fun a b : n ↦ ε a ≠ ε b) i - twoRho l (fun a b : n ↦ ε a = ε b) i := by sorry

theorem abs_lowestKType_le (hg : l.HasGap h) {L : ℕ} (hL : ∀ a : n, |l a| ≤ L) (a : n) :
    |l.lowestKType a| ≤ ↑(L + Fintype.card n) := by sorry

theorem HCParam.HasGap.mono (hg : l.HasGap h) (h_le : h' ≤ h) : l.HasGap h' := by sorry

theorem HCParam.HasGap.signs_one (hg : l.HasGap h) : l.compactForm.HasGap h := by sorry

theorem HCParam.HasGap.neg (hg : l.HasGap h) : (-l).HasGap h := by sorry

@[simp]
theorem lowestKType_neg (hg : l.HasGap h) : (-l).lowestKType = -l.lowestKType := by sorry

end New

end RhoArithmetic

namespace New

open Matrix Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

def diagChar : ℂ := ∏ i : n, b i i ^ w i

def IsBorelMatrix : Prop := b.BlockTriangular o ∧ b.det ≠ 0

def IsKDominant : Prop := ∀ i j : n, ε i = ε j → o i < o j → w j ≤ w i

def IsPosFirstOrder : Prop := o.Injective ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

def HasHolGap (γ : ℕ) : Prop := ∀ i j : n, ε i = 1 → ε j = -1 → w i + γ ≤ w j

def blockDiagAlg : Subalgebra ℂ (Matrix n n ℂ) := Subalgebra.centralizer ℂ {signMatrix ε}

def IsHolOfWeight (F : (Φ → USign ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ, ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ),
    (∀ τ : Φ, IsBorelMatrix o (b τ)) →
    (∀ τ : Φ, ↑(h τ : USign ε) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
    letI z (τ : Φ) := h τ * b τ
    AnalyticAt ℂ F' z ∧ F' z = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h

def holMinors : ℂ :=
  letI c (i : n) := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  weightMinors (fun i ↦ w i + c i) b / weightMinors c b

def holMinorsPi (h : Φ → USign ε) : ℂ := ∏ τ : Φ, holMinors ε (u τ) (h τ)

def diagTorus (t : n → Circle) : USign ε :=
  ⟨IsUnit.unit (a := diagonal fun i ↦ t i) (by simp [Pi.isUnit_iff]),
    by simp [U, signMatrix, field, ← Circle.coe_inv_eq_conj]⟩

end New

end
