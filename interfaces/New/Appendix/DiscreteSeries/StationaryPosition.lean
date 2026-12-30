import Lib.General.Algebra.ResidueSums
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import New.Appendix.DiscreteSeries.Positions

noncomputable section

open Finset Lagrange

namespace New.DiscreteSeries

section Polynomials

open Polynomial

variable {L L' d : ℕ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ} {D : ℝ}

structure AreOppositeNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) : Prop where

  strictAnti : StrictAnti μ

  strictMono : StrictMono μ'

  lt (i : Fin L) (j : Fin L') : μ i < μ' j

def polyVec (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (F : ℝ[X]) (i : Fin L) : ℝ :=
  F.eval (μ i) / √|(derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)|

def isometryScale (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (j : Fin L') : ℝ :=
  √|(nodal univ μ).eval (μ' j) / (derivative (nodal univ μ')).eval (μ' j)|

def alternatingSignForm (x y : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (-1) ^ (i : ℕ) * (x i * y i)

lemma mul_polyVec (F : ℝ[X]) (i : Fin L) : μ i * polyVec μ μ' F i = polyVec μ μ' (X * F) i := by sorry

lemma pow_mul_polyVec (F : ℝ[X]) (a : ℕ) (i : Fin L) :
    μ i ^ a * polyVec μ μ' F i = polyVec μ μ' (X ^ a * F) i := by sorry

lemma eval_nodal_eq_mul_erase (j : Fin L') (a : ℝ) :
    (nodal univ μ').eval a = (a - μ' j) * (nodal (univ.erase j) μ').eval a := by sorry

lemma mul_polyVec_erase (j : Fin L') (i : Fin L) :
    μ i * polyVec μ μ' (nodal (univ.erase j) μ') i =
      μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i + polyVec μ μ' (nodal univ μ') i := by sorry

namespace AreOppositeNodes

lemma neg_one_pow_mul_eval_nodal_pos (h : AreOppositeNodes μ μ') (i : Fin L) :
    0 < (-1) ^ L' * (nodal univ μ').eval (μ i) := by sorry

lemma eval_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) : (nodal univ μ').eval (μ i) ≠ 0 := by sorry

lemma eval_nodal_pos (h : AreOppositeNodes μ μ') (j : Fin L') : 0 < (nodal univ μ).eval (μ' j) := by sorry

lemma polyVec_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) :
    polyVec μ μ' (nodal univ μ') i ≠ 0 := by sorry

lemma alternatingSignForm_polyVec (h : AreOppositeNodes μ μ') (F₁ F₂ : ℝ[X]) :
    alternatingSignForm (polyVec μ μ' F₁) (polyVec μ μ' F₂) =
      (-1) ^ L' * ∑ i : Fin L, (F₁ * F₂).eval (μ i) /
        ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) := by sorry

lemma alternatingSignForm_polyVec_X_pow_mul (h : AreOppositeNodes μ μ') (F : ℝ[X]) (a : ℕ) :
    alternatingSignForm (polyVec μ μ' F) (polyVec μ μ' (X ^ a * nodal univ μ')) =
      (-1) ^ L' *
        ∑ i : Fin L, (X ^ a * F).eval (μ i) / (derivative (nodal univ μ)).eval (μ i) := by sorry

lemma alternatingSignForm_polyVec_X_pow_mul_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) {a b : ℕ} (hab : a + b ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (X ^ a * nodal univ μ'))
      (polyVec μ μ' (X ^ b * nodal univ μ')) =
      if a + b = 2 * d then (-1) ^ L' else 0 := by sorry

lemma alternatingSignForm_polyVec_erase_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (j : Fin L') {a : ℕ} (ha : a ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (X ^ a * nodal univ μ')) =
      0 := by sorry

lemma alternatingSignForm_polyVec_nodal_erase (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then
        (-1) ^ (L' + 1) * ((derivative (nodal univ μ')).eval (μ' j) / (nodal univ μ).eval (μ' j))
      else 0 := by sorry

lemma isometryScale_mul_alternatingSignForm (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    isometryScale μ μ' j * isometryScale μ μ' j' *
      alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
        (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then (-1) ^ (j : ℕ) else 0 := by sorry

end AreOppositeNodes

structure AreSeparatedNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (D : ℝ) : Prop where

  one_le : 1 ≤ D

  pairwise_left : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|

  pairwise_right : Pairwise fun i j : Fin L' ↦ 1 ≤ |μ' i - μ' j|

  one_le_abs_sub (i : Fin L) (j : Fin L') : 1 ≤ |μ i - μ' j|

  abs_sub_le (i : Fin L) (j : Fin L') : |μ i - μ' j| ≤ D

  abs_le (i : Fin L) : |μ i| ≤ D

lemma one_le_abs_derivative_nodal (hμ : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|) (i : Fin L) :
    1 ≤ |(derivative (nodal univ μ)).eval (μ i)| := by sorry

lemma abs_eval_nodal_le {s : Finset (Fin L)} {a : ℝ} (hD : 1 ≤ D)
    (ha : ∀ i : Fin L, |a - μ i| ≤ D) : |(nodal s μ).eval a| ≤ D ^ L := by sorry

namespace AreSeparatedNodes

lemma polyVec_sq_le (h : AreSeparatedNodes μ μ' D) {F G : ℝ[X]} {i : Fin L}
    (hG : |G.eval (μ i)| ≤ |(nodal univ μ').eval (μ i)|) :
    polyVec μ μ' (F * G) i ^ 2 ≤ F.eval (μ i) ^ 2 * |G.eval (μ i)| := by sorry

lemma abs_polyVec_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1) {a : ℕ}
    (ha : a ≤ 2 * d) (i : Fin L) :
    |polyVec μ μ' (X ^ a * nodal univ μ') i| ≤ D ^ L := by sorry

lemma abs_isometryScale_mul_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1)
    (j : Fin L') (i : Fin L) :
    |isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i| ≤ D ^ L := by sorry

end AreSeparatedNodes

end Polynomials

section Matrices

open Matrix ComplexConjugate

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
  {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B D : ℝ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ}

def positionVec (e : X ⊕ Fin L ≃ n) (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (d : ℕ) :
    Matrix n (Fin (d + 1)) ℂ :=
  (fromRows 0 (of fun (i : Fin L) (a : Fin (d + 1)) ↦
    (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ))).submatrix e.symm id

def positionIsometry [DecidableEq X] (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (μ : Fin L → ℝ)
    (μ' : Fin L' → ℝ) : Matrix n m ℂ :=
  (fromBlocks 1 0 0 (of fun (i : Fin L) (j : Fin L') ↦
    (↑(isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i) : ℂ))).submatrix
    e.symm e'.symm

omit [Fintype n] [DecidableEq n] [Fintype X] in

lemma positionVec_apply_inl (x : X) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inl x)) a = 0 := by sorry

omit [Fintype n] [DecidableEq n] [Fintype X] in

lemma positionVec_apply_inr (i : Fin L) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inr i)) a =
      (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ) := by sorry

omit [Fintype n] [Fintype m] [DecidableEq m] [Fintype X] in

lemma positionIsometry_apply_inl [DecidableEq X] (i : n) (x : X) :
    positionIsometry e e' μ μ' i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0 := by sorry

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in

lemma positionIsometry_apply_inl_inr [DecidableEq X] (x : X) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inl x)) (e' (Sum.inr j)) = 0 := by sorry

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in

lemma positionIsometry_apply_inr_inr [DecidableEq X] (i : Fin L) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inr i)) (e' (Sum.inr j)) =
      ((isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i : ℝ) : ℂ) := by sorry

lemma alternatingSignForm_const_mul_left (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm (fun i : Fin L ↦ c * x i) y = c * alternatingSignForm x y := by sorry

lemma alternatingSignForm_const_mul_right (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm x (fun i : Fin L ↦ c * y i) = c * alternatingSignForm x y := by sorry

omit [Fintype n] [DecidableEq n] [Fintype X] in

lemma AreSeparatedNodes.norm_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (a : Fin (d + 1)) : ‖positionVec e μ μ' d i a‖ ≤ D ^ L := by sorry

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in

lemma AreSeparatedNodes.norm_positionIsometry_le [DecidableEq X] (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (j : m) : ‖positionIsometry e e' μ μ' i j‖ ≤ D ^ L := by sorry

lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply {α β : Type} (hl : IsSteep l B e)
    (A : Matrix n α ℂ) (A' : Matrix n β ℂ) (a : α) (b : β) :
    (Aᴴ * signMatrix ε * A') a b =
      ∑ x : X, conj (A (e (Sum.inl x)) a) * A' (e (Sum.inl x)) b +
        ∑ i : Fin L, (-1) ^ i.val * (conj (A (e (Sum.inr i)) a) * A' (e (Sum.inr i)) b) := by sorry

lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply_of_real {α β : Type} (hl : IsSteep l B e)
    {A : Matrix n α ℂ} {A' : Matrix n β ℂ} {a : α} {b : β} {f g : Fin L → ℝ}
    (hA_inl : ∀ x : X, A (e (Sum.inl x)) a = 0)
    (hA_inr : ∀ i : Fin L, A (e (Sum.inr i)) a = (f i : ℂ))
    (hA'_inr : ∀ i : Fin L, A' (e (Sum.inr i)) b = (g i : ℂ)) :
    (Aᴴ * signMatrix ε * A') a b = (alternatingSignForm f g : ℂ) := by sorry

omit [Fintype n] [Fintype X] [DecidableEq n] in

lemma AreOppositeNodes.linearIndependent_positionVec (h : AreOppositeNodes μ μ') (hd : d < L) :
    LinearIndependent ℂ (positionVec e μ μ' d).col := by sorry

lemma IsSteep.gram_positionVec (hl : IsSteep l B e) (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (a b : Fin (d + 1)) :
    ((positionVec e μ μ' d)ᴴ * signMatrix ε * positionVec e μ μ' d) a b =
      if a.val + b.val = 2 * d then (-1) ^ L' else 0 := by sorry

omit [Fintype m] [DecidableEq m] in

lemma IsSteep.gram_positionIsometry_inr [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1) (j j' : Fin L') :
    ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionIsometry e e' μ μ')
      (e' (Sum.inr j)) (e' (Sum.inr j')) = if j = j' then (-1) ^ j.val else 0 := by sorry

lemma IsSteep.isPosition [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (h_pos : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val) :
    IsPosition ε η d (positionVec e μ μ' d) (positionIsometry e e' μ μ') := by sorry

omit [Fintype X] in

lemma intDiagonal_mul_positionVec (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i) :
    intDiagonal l.lowestKType * initCols (positionVec e μ μ' d) =
      (positionVec e μ μ' d).submatrix id Fin.succ := by sorry

omit [Fintype X] in

lemma AreSeparatedNodes.norm_pow_mulVec_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    {a : ℕ} (ha : a ≤ 2 * d) (i : n) :
    ‖(intDiagonal l.lowestKType ^ a *ᵥ (positionVec e μ μ' d).col 0) i‖ ≤ D ^ L := by sorry

variable [DecidableEq X]

omit [Fintype X] in

lemma exists_intDiagonal_mul_positionIsometry
    (h_zero : ∀ x : X, l.lowestKType (e (Sum.inl x)) = 0)
    (h_zero' : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    (hμ' : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) = μ' j) :
    ∃ C : Matrix (Fin (d + 1)) m ℂ, intDiagonal l.lowestKType * positionIsometry e e' μ μ' =
      positionIsometry e e' μ μ' * intDiagonal k.lowestKType +
        positionVec e μ μ' d * C := by sorry

lemma IsPosition.formAdjoint_mul_mul_eq {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}
    (h : IsPosition ε η d v i₀) {M : Matrix n n ℂ} {M' : Matrix m m ℂ}
    {C : Matrix (Fin (d + 1)) m ℂ} (hC : M * i₀ = i₀ * M' + v * C) :
    formAdjoint ε η i₀ * M * i₀ = M' := by sorry

theorem IsSteep.exists_isStationary {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
    {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B B' : ℝ} (hl : IsSteep l B e) (hB : 1 ≤ B)
    (hL : L = L' + 2 * d + 1) (hX_sign : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (hX_zero : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val)
    (h_mono : StrictMono fun j : Fin L' ↦ k.lowestKType (e' (Sum.inr j))) (hB' : 0 ≤ B')
    (h_mem : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) ∈ Set.Icc 0 B') :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationary l k e e' d v i₀ ∧
      (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' ∧
      (∀ (i : n) (a : Fin (d + 1)), ‖v i a‖ ≤ (3 * B + B') ^ L) ∧
      (∀ (i : n) (j : m), ‖i₀ i j‖ ≤ (3 * B + B') ^ L) ∧
      ∀ a : ℕ, a ≤ 2 * d → ∀ i : n,
        ‖(intDiagonal l.lowestKType ^ a *ᵥ v.col 0) i‖ ≤ (3 * B + B') ^ L := by sorry

end Matrices

end New.DiscreteSeries

end
