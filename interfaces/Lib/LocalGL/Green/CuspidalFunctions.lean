import Lib.General.LinearAlgebra.MatrixPolynomials
import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.LocalGL.Green.HallAlgebra

namespace New.Hall

open Module Finset StableSubspace Submodule LinearMap ComplexConjugate End Polynomial

open scoped Classical in

lemma crapo_complementation {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [Fintype L] {μ : L → ℂ} (h_sum : ∀ X ≠ ⊥, ∑ U : L with U ≤ X, μ U = 0) (h_ne : μ ⊤ ≠ 0)
    (W : L) : IsComplemented W := by sorry

variable {k V K : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {g : End k V} {o : SimClass k} (B : Hall k) [Field K] [Algebra k K] (η : K → ℂ)

lemma moebius_mul_constOne : moebius * constOne = (1 : Hall k) := by sorry

lemma sum_moebius_simClassOf_endOnSub :
    ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) = (1 : Hall k) (simClassOf g) := by sorry

lemma isSemisimple_of_moebius_ne_zero (h_mu_ne : moebius (simClassOf g) ≠ 0) : g.IsSemisimple := by sorry

@[simp]
lemma moebius_eq_one_of_dim_eq_zero (h_dim : o.dim = 0) : moebius o = 1 := by sorry

@[simp ↓]
lemma blockAverage_mulMoebius (a b : SimClass k) :
    B.mulMoebius.blockAverage a b =
      moebius a * moebius b * B (simClassOf (b.out.snd.prodMap a.out.snd)) := by sorry

@[simp]
lemma conj_moebius : ∀ c : SimClass k, conj (moebius c) = moebius c := by sorry

@[simp]
lemma greenCuspidal_mul_constOne : greenCuspidal k η * constOne = -brauerLift k η := by sorry

lemma greenCuspidal_eq_zero_of_dim_lt_one (c : SimClass k) :
    c.dim < 1 → greenCuspidal k η c = 0 := by sorry

lemma isCuspidal_greenCuspidal : (greenCuspidal k η).IsCuspidal := by sorry

end New.Hall

namespace New

section CuspidalSupport

open Polynomial Hall LinearMap Module Multiset Submodule StableSubspace

variable {k K V : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  (η η' : K → ℂ) [AddCommGroup V] [Module k V] [Module.Finite k V] {g : End k V}

omit [Finite k] in

lemma charpoly_eq_pow_of_isNilpotent {P : k[X]} (hP_irred : Irreducible P) (hP_monic : Monic P)
    (h_nilp : IsNilpotent (aeval g P)) :
    charpoly g = P ^ (finrank k V / P.natDegree) := by sorry

lemma Hall.IsCuspidal.exists_charpoly_eq_pow {F : Hall k} (h_cusp : IsCuspidal F)
    (hF_ne : F (simClassOf g) ≠ 0) :
    ∃ (P : k[X]) (j : ℕ), Irreducible P ∧ charpoly g = P ^ j := by sorry

lemma greenCuspidal_simClassOf_eq_mul {a : ℂ}
    (h_scale : ∀ z : K,
      g.charpoly.aroots K =
        Multiset.map (fun i : ℕ ↦ z ^ Nat.card k ^ i) (Multiset.range (finrank k V)) →
      z ^ Nat.card k ^ finrank k V = z → a * η z = η' z) :
    greenCuspidal k η' (simClassOf g) = a * greenCuspidal k η (simClassOf g) := by sorry

end CuspidalSupport

section CuspidalAtScalars

open Module Matrix Finset Hall Polynomial Fintype Algebra minpoly Lagrange Submodule StableSubspace
  GeneralLinearGroup

attribute [local instance low] Fintype.ofFinite

variable {k K F V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field F] [Finite F]
  [Algebra k F]
  (z : PowerBasis k F) [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
  [Module.Finite k V] [Module.Finite F V]

lemma card_GL_eq_prod {n R : Type*} [Fintype n] [DecidableEq n] [Field R] :
    Nat.card (GL n k) =
      ∏ i ∈ range (Fintype.card n), (Nat.card k ^ i * (Nat.card k ^ (i + 1) - 1) : R) := by sorry

open Classical in

private lemma sum_moebius_endOnQuot_eq_zero_of_ne_top [Finite V] {g : Module.End k V}
    (U : StableSubspace g) (hU : (U : Submodule k V) ≠ ⊤) :
    ∑ W : StableSubspace g with (U : Submodule k V) ≤ W.1,
      moebius (simClassOf W.endOnQuot) = 0 := by sorry

lemma moebius_and_greenCuspidal_lsmul (η : K → ℂ) :
    let N : ℂ[X] := nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)
    let g : Module.End k V := lsmul k k V z.gen
    moebius (simClassOf g) = N.eval 0 ∧
    greenCuspidal k η (simClassOf g) =
      -(((minpoly k z.gen).aroots K).map η).sum * N.derivative.eval 1 := by sorry

lemma moebius_simClassOf_lsmul :
    moebius (simClassOf (lsmul k k V z.gen)) =
      (nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)).eval 0 := by sorry

private lemma greenCuspidal_simClassOf_lsmul (η : K → ℂ) :
    greenCuspidal k η (simClassOf (lsmul k k V z.gen)) =
      -(((minpoly k z.gen).aroots K).map η).sum *
        (nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)).derivative.eval 1 := by sorry

lemma mulMoebius_greenCuspidal_lsmul (η : K → ℂ) [Nontrivial V] :
    (greenCuspidal k η).mulMoebius (simClassOf (lsmul k k V z.gen)) * (Nat.card V - 1 : ℕ) =
      (((minpoly k z.gen).aroots K).map η).sum *
        Nat.card {e : V ≃ₗ[k] V // ∀ x : V, e (z.gen • x) = z.gen • e x} := by sorry

end CuspidalAtScalars

section CuspidalInnerProduct

open Polynomial Finset Hall Module LinearMap minpoly IntermediateField
  GeneralLinearGroup IsGalois LinearEquiv FiniteField ComplexConjugate Fintype IsTorsionBySet

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

omit [Finite k] in

lemma exists_conj_mulLeft_eq {L : Type*} [Field L] [Finite L] [Algebra k L] {g : End k L} {P : k[X]}
    {j : ℕ} (hg : g.IsSemisimple) (hP : Irreducible P) (h_charpoly : g.charpoly = P ^ j) :
    ∃ (e : L ≃ₗ[k] L) (y : L), e.conjAlgEquiv k (Algebra.lmul k L y) = g := by sorry

lemma rankInner_greenCuspidal_mulMoebius {L : Type*} [Field L] [Finite L] [Algebra k L]
    (φ : L →ₐ[k] K) (B : Hall k) :
    rankInner (finrank k L) (greenCuspidal k η) B.mulMoebius =
      finMean fun z : Lˣ ↦ conj (η (φ z)) * B (simClassOf (mulLeft k z.val)) := by sorry

instance : Fact (ringChar k).Prime := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.LocalGL.Green.CuspidalFunctions.1411376634._hygCtx._hyg.3", "inst._@.Lib.LocalGL.Green.CuspidalFunctions.1411376634._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end CuspidalInnerProduct

end New
