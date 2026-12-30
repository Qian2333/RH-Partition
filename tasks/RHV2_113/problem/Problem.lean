import Lib.Shimura.ComplexTheta.DimensionFormula

noncomputable section

namespace New.ThetaTori

open Function Complex NNReal Module Filter Submodule Set Quotient ZSpan thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

def torsionPoints (L : Submodule ℤ V) : Submodule ℤ V :=
  ((torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ).copy {a : V | ∃ n ≠ (0 : ℕ), n • a ∈ L}
    (by simp [← mk_smul])

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

structure IsAmpleType (χ : V → ℂ) extends isAppellHumbert : IsAppellHumbert B χ,
  isPosRiemann : IsPosRiemann B where

  finite_order : ∃ n ≠ (0 : ℕ), ∀ l ∈ L, χ l ^ n = 1

def LatticeForm.sizeAt (f : V → ℂ) (x : torsionPoints L) : ℝ≥0 := v (B.thetaShift x f 0)

abbrev LatticeForm.thetaNorm (v : Valuation ℂ ℝ≥0) (f : V → ℂ) : ℝ≥0 := iSup (B.sizeAt v f)

inductive LatticeForm.sizes : Set (torsionPoints L → ℝ≥0)

  | of_mem_thetaSpace {χ f : V → ℂ} : IsAmpleType B χ → f ∈ B.thetaSpace χ → sizes (B.sizeAt v f)

def HasMultiplicativeNorm (L : Submodule ℤ V) : Prop :=
  ∀ ⦃B C : LatticeForm L⦄ ⦃φ ψ : ↥(torsionPoints L) → ℝ≥0⦄, φ ∈ B.sizes v →
    ψ ∈ C.sizes v →
    iSup (φ * ψ) = iSup φ * iSup ψ

structure HasGoodReduction (χ : V → ℂ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where

  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L

  val_eq_one : v r = 1

  one_lt : 1 < r

  hasMultiplicativeNorm : HasMultiplicativeNorm v L

def LatticeForm.HasShiftBound (w : ↥(torsionPoints L)) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ B.sizes v, ∀ y : ↥(torsionPoints L),
    φ y ^ 2 ≤ C * ⨆ x : ↥(torsionPoints L), φ x * φ (x + w)

open LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

@[simp]
lemma sizeAt_mul : (B + B').sizeAt v (f * g) = B.sizeAt v f * B'.sizeAt v g := by sorry

lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n := by sorry

lemma valuation_eq_one_of_pow_eq_one {ζ : ℂ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : v ζ = 1 := by sorry

lemma _root_.New.IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ)
    (a b : torsionPoints L) :
    v (exp (Real.pi * I * B.riemannForm a b)) = 1 := by sorry

lemma _root_.New.IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ)
    (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w) := by sorry

lemma factorsThrough_mkQ_of_mem_sizes (hφ : φ ∈ B.sizes v) :
    FactorsThrough φ fun x : ↥(torsionPoints L) ↦ L.mkQ x := by sorry

lemma mul_shift_mem_sizes (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v) (w : ↥(torsionPoints L)) :
    (fun x : ↥(torsionPoints L) ↦ φ x * ψ (x + w)) ∈ (B + B').sizes v := by sorry

variable [IsFullRankLattice L]

lemma finite_range_nsmul_torsion {α : Type*} {p : torsionPoints L → α} (hn : n ≠ 0)
    (hp : p.FactorsThrough fun x : ↥(torsionPoints L) ↦ L.mkQ x) :
    (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := by sorry

lemma isCocompact_of_isFullRankLattice : L.toAddSubgroup.IsCocompact := by sorry

lemma eq_zero_of_small_mesh (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 := by sorry

lemma eq_zero_of_torsionPoints (hf : Differentiable ℂ f) (h_zero : ∀ x : torsionPoints L, f x = 0) :
    f = 0 := by sorry

omit [IsFullRankLattice L] in

lemma LatticeForm.HasShiftBound.of_doubling {ι : Sort*} (B : ι → LatticeForm L)
    (w : ι → torsionPoints L) (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, (B i).HasShiftBound v (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, (B i).HasShiftBound v (w i) D) →
      ∀ i : ι, (B i + B i).HasShiftBound v (w i) (D * C)) :
    ∀ i : ι, (B i).HasShiftBound v (w i) C := by sorry

lemma bddAbove_of_mem_sizes (hφ : φ ∈ B.sizes v) : BddAbove (range φ) := by sorry

lemma le_iSup_of_mem_sizes (hφ : φ ∈ B.sizes v) (x : ↥(torsionPoints L)) : φ x ≤ iSup φ := by sorry

lemma mul_le_iSup_of_hasShiftBound (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v)
    (h_shift : (B + B').HasShiftBound v (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : ↥(torsionPoints L), φ z * ψ (z + w) := by sorry

omit [IsFullRankLattice L] in
lemma IsAmpleType.nsmul (h_ample : IsAmpleType B χ) (hn : n ≠ 0) : IsAmpleType (n • B) (χ ^ n) := by sorry

lemma IsAmpleType.thetaNorm_pos (h_ample : IsAmpleType B χ) (hf : f ∈ B.thetaSpace χ)
    (h_ne : f ≠ 0) : 0 < B.thetaNorm v f := by sorry

lemma LatticeForm.HasShiftBound.of_isPosRiemann_sub (h_ample : IsAmpleType B χ)
    (h_pos : IsPosRiemann (B + -B'))
    (h_shift : ∀ f ∈ B.thetaSpace χ, ∀ y : ↥(torsionPoints L),
      B.sizeAt v f y ^ 2 ≤
        C * ⨆ x : ↥(torsionPoints L), B.sizeAt v f x * B.sizeAt v f (x + w)) :
    B'.HasShiftBound v w C := by sorry

omit [IsFullRankLattice L] in

lemma IsAmpleType.eventually_isPosRiemann_smul_sub (h_ample : IsAmpleType B χ) (A : LatticeForm L) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ IsPosRiemann (m • B + -A) := by sorry

end New.ThetaTori

end
