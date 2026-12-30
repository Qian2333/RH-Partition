import Lib.LocalGL.Green.LabelCharacters
import New.Reduction.Data.LevelAndTwists

noncomputable section

namespace New

open Polynomial Finset Nat

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r : ℕ}

def IsPrimitivePolynomial (r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ Irreducible c ∧
    ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (Nat.card k ^ r - 1)

lemma IsPrimitivePolynomial.two_le_card_pow (hc : IsPrimitivePolynomial r c) :
    2 ≤ Nat.card k ^ r := by sorry

lemma IsPrimitivePolynomial.scaleRoots {c : k[X]} (a : kˣ) {r M : ℕ} (ha : (a : k) ^ M = 1)
    (hM : M ^ 2 ∣ Nat.card k - 1) (hc : IsPrimitivePolynomial r c) :
    IsPrimitivePolynomial r (c.scaleRoots a) := by sorry

lemma IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots (hc : IsPrimitivePolynomial r c)
    {ξ : AlgebraicClosure k} (hξ : c.aeval ξ = 0) :
    ξ ^ ∑ i ∈ range r, Nat.card k ^ i = (c.aroots (AlgebraicClosure k)).prod := by sorry

lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) := by sorry

lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq
    (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) ∧
    ∃ e : ℕ, ∀ ξ ∈ c.aroots (AlgebraicClosure k), ξ ^ e = (c.aroots (AlgebraicClosure k)).prod := by sorry

def IsAllowedPolynomial (M r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ ∀ x : k, x ^ M = 1 → ¬c.IsRoot x

omit [Finite k] in
lemma IsAllowedPolynomial.isLabel {M : ℕ} (hc : IsAllowedPolynomial M r c) : IsLabel r c := by sorry

omit [Finite k] in

lemma IsAllowedPolynomial.not_isRoot {M : ℕ} (hc : IsAllowedPolynomial M r c) {x : k}
    (hx : x ^ M = 1) :
    ¬c.IsRoot x := by sorry

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → Type*} [∀ w, Field (k w)]
  [∀ w, Finite (k w)]

open scoped Classical in

noncomputable def goodTuples (M r : ℕ) : Finset (∀ w : ι, (k w)[X]) :=
  {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
    (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧ ∃ w : ι, IsPrimitivePolynomial r (c w)}

lemma mem_goodTuples {M r : ℕ} {c : ∀ w : ι, (k w)[X]} :
    c ∈ goodTuples M r ↔ (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧
      ∃ w : ι, IsPrimitivePolynomial r (c w) := by sorry

end

end New

section IndexTypes

open Fintype

namespace New

variable {S T α : Type}

@[instance_reducible]
def BlockIndex (S T : Type) : ℕ → Type
  | 0 => S
  | j + 1 => BlockIndex S T j ⊕ T

def BlockIndex.firstBlock : ∀ j : ℕ, S ↪ BlockIndex S T j
  | 0 => Function.Embedding.refl S
  | j + 1 => (firstBlock j).trans Function.Embedding.inl

lemma BlockIndex.nonempty_equiv_sum {S T α : Type} (ν : S ≃ α) (j : ℕ) :
    Nonempty (BlockIndex S T j ≃ α ⊕ Fin j × T) := by sorry

def BlockIndex.equivSum (ν : S ≃ α) : (j : ℕ) → BlockIndex S T j ≃ α ⊕ Fin j × T
  | 0 => ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm
  | j + 1 => (nonempty_equiv_sum ν (j + 1)).some

lemma BlockIndex.equivSum_zero_apply (ν : S ≃ α) (x : S) :
    (equivSum ν 0 : BlockIndex S T 0 ≃ α ⊕ Fin 0 × T) x = Sum.inl (ν x) := by sorry

variable [Fintype S] [Fintype T]

instance instFintypeBlockIndex : ∀ j : ℕ, Fintype (BlockIndex S T j)
  | 0 => ‹Fintype S›
  | j + 1 => @instFintypeSum (BlockIndex S T j) T (instFintypeBlockIndex j) ‹Fintype T›

instance decEqBlockIndex [DecidableEq S] [DecidableEq T] :
    ∀ j : ℕ, DecidableEq (BlockIndex S T j)
  | 0 => ‹DecidableEq S›
  | j + 1 => @instDecidableEqSum (BlockIndex S T j) T (decEqBlockIndex j) ‹DecidableEq T›

@[simp]
lemma BlockIndex.card {S T : Type} [Fintype S] [Fintype T] (j : ℕ) :
    card (BlockIndex S T j) = card S + j * card T := by sorry

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

def ϱ : ℕ := D.m / 2 - 1

abbrev InitIndex : Type := Fin (D.n j - 1)

abbrev X : Type := D.InitIndex j ⊕ Unit

abbrev shape : Shape where
  ϱ := D.ϱ
  κ := D.X 0
  k₀ := Sum.inr ()

@[reducible]
def RowIndex : Type := D.shape.BesselIndex
  deriving DecidableEq, Fintype

abbrev Y : Type := BlockIndex D.RowIndex (Fin D.t) j

lemma card_rowIndex : card D.RowIndex = D.r := by sorry

instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "u", "l", "inst._@.New.UpperBound.Objects.LabelsAndIndexTypes.3921008040._hygCtx._hyg.24"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def basisNumber : D.RowIndex ≃ Fin D.r := equivFinOfCardEq D.card_rowIndex

def paramW (i : D.RowIndex) : ℤ := 2 * D.targetParameter τ (D.basisNumber i)

def entrySign : (o j a : ℕ) → ℤˣ
  | o + 1, 0, a => -entrySign o 0 a
  | o, j, a => (-1) ^ (o + a + min (a - o) j)

lemma entrySign_eq_neg_one_pow (offset j excess : ℕ) :
    entrySign offset j excess = (-1) ^ (offset + excess + min (excess - offset) j) := by sorry

def signsW (i : D.RowIndex) : ℤˣ := if D.posRank j ≤ D.basisNumber i then (-1 : ℤˣ) else 1

def chosenPlace (x : Σ i : Fin 2, D.ChosenPlace i) : New.FinPlace D.E := x.2.val

abbrev chosenGL : Type := ∀ x : (i : Fin 2) × D.ChosenPlace i,
  GL D.RowIndex (ResField (D.chosenPlace x))

instance : Fintype (D.ChosenPlace i) := (D.finite_isChosen.sep _).fintype

open scoped Classical in

def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField (D.chosenPlace ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField (D.chosenPlace ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in

lemma mem_goodTupleFamilies
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField
      (D.chosenPlace ⟨x.fst, x.snd⟩))} :
    c ∈ D.goodTupleFamilies ↔
      ∀ i : Fin 2, (fun w : D.ChosenPlace i ↦ c ⟨i, w⟩) ∈
        goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by sorry

open scoped Classical in

def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField (D.chosenPlace ⟨i.fst, i.snd⟩))) :=
  ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end Data

end New

end IndexTypes

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

open scoped Classical in

lemma isCentralProj_e₀ : IsCentralProj D.e₀ := by sorry

open scoped Classical in

lemma hyperplaneSum_mul_e₀
    {x : ∀ v : Σ i : Fin 2, D.ChosenPlace i,
      MonoidAlgebra ℂ (GL D.RowIndex (ResField (D.chosenPlace v)))}
    (v : Σ i : Fin 2, D.ChosenPlace i) {χ : MulChar (ResField (D.chosenPlace v)) ℂ}
    {l : D.RowIndex → ResField (D.chosenPlace v)} (hχ : χ ^ P.q₂ D.towerExp = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l) : piTensorElem x * D.e₀ = 0 := by sorry

end New.Data

end
