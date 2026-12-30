import Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
import Lib.GLn.SchurModule.Basic
import Lib.General.Algebra.MultivariatePolynomials
import Lib.Weil.Fock.Basic

noncomputable section

namespace New

section OscillatorDefs

open Matrix Fintype Fock MvPolynomial Finset GlModule

variable {R C ι : Type} [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype ι]

theorem Fock.raiseOp_comm (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    raiseOp η a (raiseOp η b P) = raiseOp η b (raiseOp η a P) := by sorry

theorem Fock.lowerOp_comm (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) := by sorry

theorem Fock.lowerOp_raiseOp (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + if a = b then P else 0 := by sorry

theorem Fock.canonical_commutation (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    raiseOp η a (raiseOp η b P) = raiseOp η b (raiseOp η a P) ∧
      lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) ∧
      lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + if a = b then P else 0 := by sorry

def pairSign (σ : ℤˣ) (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ := σ * ε i.1 * ε' i.2

structure FockDualPair (ε : R → ℤˣ) (ε' : C → ℤˣ) (ι : Sort*) where

  globalSign : ℤˣ

  rowShift : ℤ

  columnShift : ℤ

  varEquiv : R × C ≃ ι

abbrev FockDualPair.std [Fintype R]
    (ε : R → ℤˣ) (ε' : C → ℤˣ) (γ γ' : ℤ) : FockDualPair ε ε' (R × C) where
  globalSign := 1
  rowShift := γ
  columnShift := γ' + Fintype.card R
  varEquiv := Equiv.refl (R × C)

variable [Fintype R]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε')
  (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

abbrev swap : FockDualPair ε' ε ι where
  globalSign := -T.globalSign
  rowShift := T.columnShift
  columnShift := T.rowShift
  varEquiv := (Equiv.prodComm C R).trans T.varEquiv

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype ι] in
theorem swap_swap : T.swap.swap = T := by sorry

abbrev varSign : R × C → ℤˣ := pairSign T.globalSign ε ε'

@[simp]
abbrev indexSign : ι → ℤˣ := T.varSign ∘ T.varEquiv.symm

def vacuumWeight (s : ℤˣ) : ℤ := T.rowShift - #{c : C | T.globalSign * s * ε' c ≠ 1}

abbrev relWeight (r : R) : ℤ := l.lowestKType r - T.vacuumWeight (ε r)

@[simp]
abbrev centredParam (r : R) : ℤ := l r - 2 * T.rowShift + Fintype.card C

section

omit [Fintype ι]

theorem _root_.New.Fock.glOp_commutator [DecidableEq ι] (η : ι → ℤˣ) (i j k m : ι) :
    glOp η i j * glOp η k m - glOp η k m * glOp η i j =
      (if j = k then glOp η i m else 0) - if i = m then glOp η k j else 0 := by sorry

theorem _root_.New.Fock.glOp_neg (η : ι → ℤˣ) (i j : ι) :
    glOp (-η) i j = (if η i = η j then -1 else 1 : ℂ) • (lowerOp η i * raiseOp η j) := by sorry

def oscRowsUnit (a b : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (if ε a = ε b then 1 else T.globalSign : ℂ) •
      ∑ c : C, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) +
    if a = b then ↑T.rowShift else 0

omit [Fintype R] in

theorem sum_glOp_commutator (a b c d : R) :
    (∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (b, x))) *
          ∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (d, x)) -
        (∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (d, x))) *
          ∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (b, x)) =
      (if b = c then ∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (d, x)) else 0) -
        if a = d then ∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (b, x)) else 0 := by sorry

end

theorem _root_.New.ite_units_eq_mul_ite_units_eq (σ s t u : ℤˣ) :
    (if s = t then 1 else σ : ℂ) * (if t = u then 1 else σ : ℂ) =
      (if s = u then 1 else σ : ℂ) := by sorry

omit [Fintype R] [Fintype ι] in

theorem oscRowsUnit_commutator (a b c d : R) :
    T.oscRowsUnit a b * T.oscRowsUnit c d - T.oscRowsUnit c d * T.oscRowsUnit a b =
      (if b = c then T.oscRowsUnit a d else 0) - if a = d then T.oscRowsUnit c b else 0 := by sorry

theorem _root_.New.single_mul_single_sub_single_mul_single (a b c d : R) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y - Matrix.single c d y * Matrix.single a b x =
      (if b = c then Matrix.single a d (x * y) else 0) -
        if a = d then Matrix.single c b (x * y) else 0 := by sorry

def oscRows : GlModule R (MvPolynomial ι ℂ) where
  ρ := liftLinear ℂ fun a b : R ↦ LinearMap.id.smulRight (T.oscRowsUnit a b)
  map_bracket X Y := by

    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X X' hX hX' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hX, hX']
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add Y Y' hY hY' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hY, hY']
      | h_std_basis c d y =>
        have h_commutator :
            (x • T.oscRowsUnit a b) * (y • T.oscRowsUnit c d) -
                (y • T.oscRowsUnit c d) * (x • T.oscRowsUnit a b) =
              (if b = c then (x * y) • T.oscRowsUnit a d else 0) -
                if a = d then (x * y) • T.oscRowsUnit c b else 0 := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, ← smul_sub,
            oscRowsUnit_commutator, smul_sub, smul_ite_zero, smul_ite_zero]
        rw [single_mul_single_sub_single_mul_single, map_sub, apply_ite (liftLinear ℂ _),
          apply_ite (liftLinear ℂ _)]
        simpa using h_commutator.symm

section

omit [Fintype ι]

theorem oscRows_apply (X : Matrix R R ℂ) :
    T.oscRows X = ∑ a : R, ∑ b : R, X a b • T.oscRowsUnit a b := by sorry

theorem oscRows_E (a b : R) : T.oscRows.E a b = T.oscRowsUnit a b := by sorry

def fockLaplacian (a b : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ c : C with T.varSign (a, c) = -1, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c))

def polarisation (a b : R) (s : ℤˣ) : MvPolynomial ι ℂ :=
  ∑ c : C with T.varSign (b, c) = s, X (T.varEquiv (a, c)) * pderiv (T.varEquiv (b, c)) Φ

abbrev IsMatchedPair (r : R) (c : C) : Prop :=
  T.centredParam l r = -T.swap.centredParam l' c ∧
    |(Fintype.card R - Fintype.card C : ℤ)| < T.varSign (r, c) * T.centredParam l r

def IsTermwiseHarmonic : Prop :=
  ∀ (a b : R) (c : C), ε a ≠ ε b → pderiv (T.varEquiv (a, c)) (pderiv (T.varEquiv (b, c)) Φ) = 0

def IsLaplaceHarmonic : Prop := ∀ a b : R, ε a ≠ ε b → T.fockLaplacian a b Φ = 0

structure IsPreJointHarmonic : Prop where

  ne_zero : Φ ≠ 0

  isCompactPrimitive_cols : T.swap.oscRows.IsCompactPrimitive l' Φ

  isLaplaceHarmonic : T.IsLaplaceHarmonic Φ

  isKHighest_rows : l.IsKHighest T.oscRows l.lowestKType Φ

  isLaplaceHarmonic_swap : T.swap.IsLaplaceHarmonic Φ

structure IsJointHighest (ν : R → ℤ) (ν' : C → ℤ) : Prop where

  ne_zero : Φ ≠ 0

  isKHighest_cols : l'.IsKHighest T.swap.oscRows ν' Φ

  isTermwiseHarmonic : T.IsTermwiseHarmonic Φ

  isKHighest_rows : l.IsKHighest T.oscRows ν Φ

  isTermwiseHarmonic_swap : T.swap.IsTermwiseHarmonic Φ

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem swap_indexSign : T.swap.indexSign = -T.indexSign := by sorry

theorem swap_oscRows_E (a b : C) :
    T.swap.oscRows.E a b =
      (if ε' a = ε' b then 1 else T.globalSign : ℂ) •
          -∑ r : R, lowerOp T.indexSign (T.varEquiv (r, a)) * raiseOp T.indexSign
            (T.varEquiv (r, b)) +
        if a = b then ↑T.columnShift else 0 := by sorry

end

end FockDualPair

export FockDualPair (vacuumWeight oscRowsUnit oscRows oscRows_E fockLaplacian polarisation
  IsMatchedPair IsTermwiseHarmonic swap_oscRows_E)

structure IsMatch : Prop where

  hasGap_row : l.HasGap (500 * (Fintype.card R + Fintype.card C) ^ 3)

  hasGap_column : l'.HasGap (500 * (Fintype.card C + Fintype.card R) ^ 3)

  left (r : R) :
    (∃ c : C, T.IsMatchedPair l l' r c) ∨ |T.centredParam l r| < Fintype.card R - Fintype.card C

  right (c : C) :
    (∃ r : R, T.IsMatchedPair l l' r c) ∨
      |T.swap.centredParam l' c| < Fintype.card C - Fintype.card R

structure IsJointHarmonic : Prop extends IsMatch T l l' where

  isJointHighest : T.IsJointHighest l l' Φ l.lowestKType l'.lowestKType

end OscillatorDefs

section FischerDecomposition

open MvPolynomial Finset InnerProductSpace Fock Submodule Int Complex ComplexOrder Pi

section

variable {R C : Type} {ι : Type _} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {T : FockDualPair (R := R) (C := C) ε ε' ι}

theorem FockDualPair.IsMatchedPair.swap {l' : HCParam ε'} {l : HCParam ε} {r : R} {c : C}
    (hrc : T.IsMatchedPair l l' r c) : T.swap.IsMatchedPair l' l c r := by sorry

theorem IsMatch.swap {l' : HCParam ε'} {l : HCParam ε} (hm : IsMatch T l l') :
    IsMatch T.swap l' l := by sorry

variable [DecidableEq R] [DecidableEq C]

theorem FockDualPair.IsJointHighest.swap [Fintype ι]
    {l' : HCParam ε'} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    {ν : R → ℤ} {ν' : C → ℤ} (hP : T.IsJointHighest l l' P ν ν') :
    T.swap.IsJointHighest l' l P ν' ν := by sorry

theorem IsJointHarmonic.swap [Fintype ι] {l' : HCParam ε'} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    (hP : IsJointHarmonic T l l' P) : IsJointHarmonic T.swap l' l P := by sorry

namespace Fischer

theorem oscRows_E_eq_polarisation_sub {a b : R} {P : MvPolynomial ι ℂ} (hab : ε a = ε b) :
    T.oscRows.E a b P =
      T.polarisation P a b 1 - T.polarisation P b a (-1) +
        (if a = b then (T.vacuumWeight (ε a) : ℂ) else 0) • P := by sorry

scoped instance : NormedAddCommGroup (MvPolynomial ι ℂ) :=
  Core.toNormedAddCommGroup
    (cd :=
      ⟨⟨⟨(fockPairing ℂ <| map (starRingEnd ℂ) ·)⟩,

          by simp [map_fockPairing, fockPairing_comm, map_leftInverse conj_conj _],

          by
            simp
            grind [fockPairing_star_self_pos, zero_re, pos_iff],

          by simp, by
            simp [← C_mul']
            simp [C_mul']⟩,

        by grind [fockPairing_star_self_pos, inner]⟩)

scoped instance : InnerProductSpace ℂ (MvPolynomial ι ℂ) := .ofCore _

@[scoped simp]
theorem inner_X_mul {b : ι} {P Q : MvPolynomial ι ℂ} :
    ⟪X b * P, Q⟫_ℂ = ⟪P, pderiv b Q⟫_ℂ ∧ ⟪P, X b * Q⟫_ℂ = ⟪pderiv b P, Q⟫_ℂ := by sorry

def polyDegreeLE (j : ℤ) : Submodule ℂ (MvPolynomial ι ℂ) :=
  restrictSupport ℂ {d : ι →₀ ℕ | d.degree ≤ j}

variable [Fintype ι] in
instance {j : ℤ} : Module.Finite ℂ (polyDegreeLE (ι := ι) j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ι", "inst._@.Lib.DiscreteSeries.Theta.FockDualPair.1905241650._hygCtx._hyg.39", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem X_mul_mem_polyDegreeLE {c : ι} {k m : ℤ} {Q : MvPolynomial ι ℂ} (hQ : Q ∈ polyDegreeLE k)
    (h_le : k + 1 ≤ m) : X c * Q ∈ polyDegreeLE m := by sorry

theorem pderiv_mem_polyDegreeLE {c : ι} {k m : ℤ} {Q : MvPolynomial ι ℂ} (hQ : Q ∈ polyDegreeLE k)
    (h_le : k - 1 ≤ m) : pderiv c Q ∈ polyDegreeLE m := by sorry

theorem glOp_mem_polyDegreeLE {a : ι} {η : ι → ℤˣ} {i j : ℤ} {b : ι} {P : MvPolynomial ι ℂ}
    (hP : P ∈ polyDegreeLE j) (h_deg : j + η a ≤ i + η b) : glOp η a b P ∈ polyDegreeLE i := by sorry

abbrev perpInDegree (j : ℤ) (G : Submodule ℂ (MvPolynomial ι ℂ)) : Submodule ℂ (MvPolynomial ι ℂ) :=
  (polyDegreeLE (ι := ι) j ⊓ G)ᗮ ⊓ polyDegreeLE j

theorem eq_zero_of_mem_perpInDegree {N : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ}
    {P : MvPolynomial ι ℂ} (hP : P ∈ perpInDegree j N) (hN : P ∈ N) : P = 0 := by sorry

theorem fockLaplacian_eq_zero {a : R} {G : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ} {b : R}
    {P Q : MvPolynomial ι ℂ} (ih : ∀ k : ℤ, k < j → polyDegreeLE k ≤ G)
    (hP : P ∈ perpInDegree j G) (hab : ε a ≠ ε b) (hQ : Q = T.fockLaplacian a b P)
    (hG : Q ∈ G → T.oscRows.E b a Q ∈ G) : Q = 0 := by sorry

theorem isLaplaceHarmonic_of_isKHighest {ν : R → ℤ} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    (hP : l.IsKHighest T.oscRows ν P)
    (h_zero : ∀ a b : R, ε a ≠ ε b →
      l.IsKHighest T.oscRows (ν + single a 1 - single b 1) (T.fockLaplacian a b P) →
      T.fockLaplacian a b P = 0) :
    T.IsLaplaceHarmonic P := by sorry

theorem mapsTo_perpInDegree {a : R} {N G : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ} {b : R}
    (hab : ε a = ε b) (hN : N ≤ G.comap (T.oscRows.E b a)) :
    Set.MapsTo (T.oscRows.E a b) (perpInDegree j G) (perpInDegree j N) := by sorry

end Fischer

end

end FischerDecomposition

end New

end
