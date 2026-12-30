import Lib.Weil.Periods.StringPowers
import New.UpperBound.Seesaw.AdmissibleCombinations

open Matrix Pointwise Valued

noncomputable section

namespace New

open Seesaw

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N (X ⊕ Unit) s} {Y' : Grading V' N (X' ⊕ Unit) (s - 1)} {a π : (𝔸f E)ˣ}
  {u : unitary (𝔸f E)} {P : Finset (FinPlace E)}

def lineIdele (a : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (b : Fin s) : (𝔸f E)ˣ :=
  Unitary.toUnits u * if Odd s then 1 else if 2 * b.val < s then a⁻¹ else star a

def powerIdele (a : (𝔸f E)ˣ) (s i : ℕ) : (𝔸f E)ˣ := a ^ (s - i : ℤ) * star a ^ (-1 - i : ℤ)

lemma powerIdele_eq_mul (hs : 0 < s) (i : ℕ) : powerIdele a s i = a * powerIdele a (s - 1) i := by sorry

lemma powerIdele_mul_zpow (i : ℕ) (n : ℤ) : powerIdele a s i * (a * star a) ^ n =
    a ^ (s - i + n : ℤ) * star a ^ (-1 - i + n : ℤ) := by sorry

lemma toUnits_divStar_pow (k : ℕ) :
    Unitary.toUnits (divStar a ^ k) = a ^ (k : ℤ) * star a ^ (-k : ℤ) := by sorry

lemma lineIdele_divStar_pow (b : Fin s) :
    lineIdele a (divStar a ^ ((s + 2) / 2)) b = powerIdele a s b *
      (a * star a) ^ (b - (if 2 * b.val < s then s else s - 1 : ℤ) / 2 : ℤ) := by sorry

lemma eq_rev_iff (b : Fin s) : b = b.rev ↔ 2 * b.val + 1 = s := by sorry

lemma odd_of_eq_rev {b : Fin s} (hb : b = b.rev) : Odd s := by sorry

lemma eq_of_eq_rev {b b' : Fin s} (hb : b = b.rev) (hb' : b' = b'.rev) : b = b' := by sorry

open scoped Classical in

lemma Seesaw.IsSplitSquarefree.v_algebraMap (hπ : IsSplitSquarefree P N π) (w : FinPlace E) :
    v (algebraMap E (𝔸f E) N w) = if w ∈ P ∨ star w ∈ P then WithZero.exp (-1) else 1 := by sorry

lemma Seesaw.IsSplitSquarefree.algebraMap_mem_Ô (hπ : IsSplitSquarefree P N π) :
    algebraMap E (𝔸f E) N ∈ Ô E := by sorry

omit [Fintype X] in

lemma Grading.lineIdele_inv_mul_stringSum_mem_iff
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (r : 𝔸f E) (t : ℕ → 𝔸f E) (b : Fin s) :
    r * ((lineIdele a (divStar a ^ ((s + 2) / 2)) b)⁻¹.val *
        Y.stringSum t (Y.indexEquiv (.inr b))) ∈ Ô E ↔
      r * (if 2 * b.val < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s b)⁻¹.val * t b) ∈ Ô E := by sorry

omit [DecidableEq ι] in

lemma gradedLatticeBasis_mulVec_apply_inl (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (c : ι → 𝔸f E)
    (i : X ⊕ Unit) :
    (gradedLatticeBasis e a π u *ᵥ c) (e (.inl i)) =
      (if Odd s ∧ i = .inr () then (star π)⁻¹.val else 1) * c (e (.inl i)) := by sorry

omit [DecidableEq ι] in

lemma gradedLatticeBasis_mulVec_apply_inr (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (c : ι → 𝔸f E) (b : Fin s) :
    (gradedLatticeBasis e a π u *ᵥ c) (e (.inr b)) =
      (if b = b.rev then u.val * (star π * π)⁻¹.val else 0) * c (e (.inl (.inr ()))) +
        (lineIdele a u b).val * c (e (.inr b)) := by sorry

namespace Grading.SpansLattice

omit [Fintype X] in

lemma exists_gradedLatticeBasis_mulVec_eq (hL : Y.SpansLattice a π u) (y : ι → 𝔸f E) :
    ∃ c : ι → 𝔸f E, gradedLatticeBasis Y.indexEquiv a π u *ᵥ c = y ∧
      (y ∈ V.lattice 1 ↔ ∀ i : ι, c i ∈ Ô E) := by sorry

lemma mem_lattice_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u) :
    y ∈ V.lattice 1 ↔
      (∀ i : X, y (Y.indexEquiv (.inl (.inl i))) ∈ Ô E) ∧
      (if Odd s then star π.val else 1) * y (Y.indexEquiv (.inl (.inr ()))) ∈ Ô E ∧
      ∀ b : Fin s, (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) -
        (if b = b.rev then π⁻¹.val * y (Y.indexEquiv (.inl (.inr ()))) else 0) ∈ Ô E := by sorry

lemma isGraded (hL : Y.SpansLattice a π u) : Y.IsGraded (V.lattice 1) := by sorry

lemma mem_latticeMinus_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u) :
    y ∈ Y.latticeMinus 1 ↔ Y.stringProj y = y ∧
      ∀ b : Fin s, (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) ∈ Ô E := by sorry

lemma mem_latticePlus_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) :
    y ∈ Y.latticePlus 1 ↔ Y.stringProj y = y ∧ ∀ b : Fin s,
      (if b = b.rev then algebraMap E (𝔸f E) N else 1) *
        ((lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b))) ∈ Ô E := by sorry

lemma mem_lattice_and_stringProj_eq_zero_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hs : Odd s) :
    y ∈ V.lattice 1 ∧ Y.stringProj y = 0 ↔ Y.stringProj y = 0 ∧
      (∀ i : X, y (Y.indexEquiv (.inl (.inl i))) ∈ Ô E) ∧
      π⁻¹.val * y (Y.indexEquiv (.inl (.inr ()))) ∈ Ô E := by sorry

lemma stringSum_mem_latticeMinus_iff (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (t : ℕ → 𝔸f E) :
    Y.stringSum t ∈ Y.latticeMinus 1 ↔ ∀ i : ℕ, i < s →
      (if 2 * i < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s i)⁻¹.val * t i) ∈ Ô E := by sorry

lemma stringSum_mem_latticePlus_iff (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hπ : IsSplitSquarefree P N π)
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (t : ℕ → 𝔸f E) :
    Y.stringSum t ∈ Y.latticePlus 1 ↔ ∀ i : ℕ, i < s →
      (if 2 * i + 1 < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s i)⁻¹.val * t i) ∈ Ô E := by sorry

lemma map_stringMapFin_latticePlus (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hL' : Y'.SpansLattice a π (divStar a ^ ((s - 1 + 2) / 2))) (hπ : IsSplitSquarefree P N π)
    (hconst_eq : Y'.genericConst = Y.genericConst)
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w)) :
    (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      a.val • Y'.latticeMinus 1 := by sorry

lemma exists_pole_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    ∃ (m : Fin s) (w : FinPlace E), m = m.rev ∧ (w ∈ P ∨ star w ∈ P) ∧
      1 < v (((lineIdele a u m)⁻¹.val * y (Y.indexEquiv (.inr m))) w) := by sorry

lemma odd_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    Odd s := by sorry

lemma exists_place_generates_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    ∃ w : FinPlace E, (w ∈ P ∨ star w ∈ P) ∧ ∀ z ∈ Y.latticePlus 1,
      ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • y) ∈ Y.latticeMinus 1 := by sorry

lemma odd_and_exists_place_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    Odd s ∧
      ∃ w : FinPlace E, (w ∈ P ∨ star w ∈ P) ∧ ∀ z ∈ Y.latticePlus 1,
        ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • y) ∈ Y.latticeMinus 1 := by sorry

end Grading.SpansLattice

end New

end
