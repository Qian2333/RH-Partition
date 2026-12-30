import Lib.Shimura.GoodReduction.TorsionSizes
import Lib.Shimura.Uniformisation.HolomorphicFamilies

noncomputable section

section HermitianAction

open Complex ComplexConjugate QuotientAddGroup LinearMap LinearEquiv NeZero Algebra.IsAlgebraic

namespace New.ThetaTori

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  (L : Submodule ℤ V) (B : LatticeForm L) (F : R →+* V →L[ℂ] V)
  (β : R) [IsDomain R] [Module.Finite ℤ R]

structure IsHermitianAction where

  map_mem (a : R) : ∀ l ∈ L, F a l ∈ L

  conj_symm (x y : V) : B x y = conj (B y x)

  pos : ∀ x ≠ (0 : V), 0 < (B x x).re

  adjoint (a : R) (x y : V) : B (F a x) y = B x (F (star a) y)

  riemannForm_integral : ∀ᵉ (l ∈ L) (m ∈ L), ∃ n : ℤ, B.riemannForm l m = n

  star_eq_one_sub : star β = 1 - β

variable {L B F β} {x y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R) [NeZero a]

instance : NeZero (star a) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.Lib.Shimura.GoodReduction.GaussSums.2110957919._hygCtx._hyg.7", "inst._@.Lib.Shimura.GoodReduction.GaussSums.2110957919._hygCtx._hyg.10", "a", "inst._@.Lib.Shimura.GoodReduction.GaussSums.2110957919._hygCtx._hyg.58"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [StarRing R] [IsDomain R] [Module.Finite ℤ R] in

lemma action_comm (r s : R) (x : V) : F r (F s x) = F s (F r x) := by sorry

omit [StarRing R] in

lemma action_injective : (⇑(F a)).Injective := by sorry

omit [StarRing R] in

@[simp]
lemma action_isInvertible : (F a).IsInvertible := by sorry

namespace IsHermitianAction

@[simp]
abbrev multiplier (_ : IsHermitianAction L B F β) : V → ℂ := canonicalMultiplier B (F β)

@[simp]
abbrev normShift (_ : IsHermitianAction L B F β) : V → (V → ℂ) →ₗ[ℂ] V → ℂ :=
  normalizedShift B (F β)

def divLattice (_ : IsHermitianAction L B F β) (a : R) : AddSubgroup V :=
  L.toAddSubgroup.comap (F a).toAddMonoidHom

abbrev MulKernel : Type := h.divLattice a ⧸ L.toAddSubgroup.addSubgroupOf (h.divLattice a)

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
@[simp]
lemma map_divLattice_mem (z : h.divLattice a) : F a z ∈ L := by sorry

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in

lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.val ∈ L ↔ z = 0 := by sorry

section

omit [IsDomain R] [Module.Finite ℤ R]

lemma riemannForm_apply_beta_eq_sub (h : IsHermitianAction L B F β) (u w : V) :
    B.riemannForm (F β u) w = B.riemannForm u w - B.riemannForm u (F β w) := by sorry

lemma isAppellHumbert (h : IsHermitianAction L B F β) : IsAppellHumbert B h.multiplier := by sorry

lemma riemannPhase_eq_one (h : IsHermitianAction L B F β) {a : R} (hx : x ∈ B.dualLattice)
    (hy : F (star a) y ∈ L) :
    B.riemannPhase (F a x) y = 1 := by sorry

lemma normShift_normShift_of_mem (h : IsHermitianAction L B F β) {u w : V} (hu : u ∈ L)
    (hw : w ∈ L) (g : V → ℂ) : h.normShift u (h.normShift w g) = h.normShift (u + w) g := by sorry

lemma normShift_map_out (h : IsHermitianAction L B F β) {a : R}
    (hf : ∀ l ∈ L, h.normShift (F a l) f = f) (z : h.divLattice a) :
    h.normShift (F a ((z : h.MulKernel a).out : V)) f = h.normShift (F a (z : V)) f := by sorry

lemma multiplier_eq_exp (h : IsHermitianAction L B F β) :
    h.multiplier x = exp (B x (F (star β) x) - B x x / 2) := by sorry

lemma nsmul (h : IsHermitianAction L B F β) {m : ℕ} (hm : m ≠ 0) :
    IsHermitianAction L (m • B) F β := by sorry

end

variable [IsFullRankLattice L]

include h

lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det := by sorry

instance : Fintype (h.MulKernel a) :=

  AddSubgroup.fintypeOfIndexNeZero (ne_of_apply_ne _ ((h.card_mulKernel a).trans_ne
    (by simp [det_eq_zero_iff_ker_ne_bot, ker_eq_bot, action_injective])))

lemma normShift_sum_eq_char_smul (hf : ∀ l ∈ L, h.normShift (F a l) f = f)
    (ξ : AddChar (h.MulKernel a) ℂ) (y : h.divLattice a) {s : V → ℂ}
    (hs : s = ∑ k : h.MulKernel a, ξ (-k) • h.normShift (F a k.out) f) :
    h.normShift (F a y) s = ξ y • s := by sorry

end IsHermitianAction

end New.ThetaTori

end HermitianAction

namespace New.ThetaTori.IsHermitianAction

open Complex ComplexConjugate Matrix Module MeasureTheory ComplexOrder QuotientAddGroup Fintype Fock

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
  (h : IsHermitianAction L B F β) {x y : V}

lemma sum_conj_pow_four_eq_sum_pow_four [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]
    {κ r : R} [NeZero κ] (q : h.MulKernel κ → ℂ)
    (hq : ∀ x : h.divLattice κ, q x = exp (B x (F r x))) :
    (∑ z : h.MulKernel κ, conj (q z)) ^ 4 = (∑ z : h.MulKernel κ, q z) ^ 4 := by sorry

include h

lemma exp_eq_of_mem_lattice {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L) (hst : s = t + B x y - B y x) :
    exp s = exp t := by sorry

lemma poincareSeries_add (l : V) (hl : l ∈ L) :
    h.isAppellHumbert.poincareSeries (x + l) y =
      (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareSeries x y := by sorry

lemma isContPeriodic_poincareSeries [IsFullRankLattice L] (a : R) (w : V) :
    IsContPeriodic L.toAddSubgroup fun x : V ↦
      h.isAppellHumbert.poincareSeries (F (star a) (x + w)) (F a (x + w)) := by sorry

private lemma exp_mul_sub_eq_of_sub_mem {c κ : R} (hκ : κ = c - star c) (x : h.divLattice κ)
    (y : V) (hxy : (x : V) - y ∈ L) :
    exp (B x (F (κ * (star β * κ - c)) x)) = exp (B y (F (κ * (star β * κ - c)) y)) := by sorry

variable [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]

seal Finset.sum in

private lemma hasSum_poincareSeries_mulKernel {c κ : R} [NeZero κ] (hκ : κ = c - star c) (x : V) :
    HasSum (fun l : L ↦ ∑ z : h.MulKernel κ,
        exp (B z.out (F (κ * (star β * κ - c)) z.out)) *
          exp (B ((l : V) + x + z.out) (F (κ * c) ((l : V) + x + z.out))))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by sorry

lemma isSelfAdjoint_quotMean_pow (c : R) {κ : R} [NeZero κ] (hκ : κ = c - star c) :
    IsSelfAdjoint
      ((quotMean L.toAddSubgroup
          (fun x : V ↦ h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) *
        conj (F (star c)).det) ^ 4) := by sorry

end New.ThetaTori.IsHermitianAction

end
