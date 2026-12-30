import Lib.Weil.Periods.PointLattice

open Matrix

noncomputable section

namespace New.Grading

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s)

def powerCoeff (i : ℕ) : E :=
  if 2 * i < s then Y.genericConst.val ^ (i - s / 2 : ℤ) else -N * Y.genericConst.val ^
    (i - (s - 1) / 2 : ℤ)

def stringPower (i : ℕ) (k : ι) : E :=
  (Y.indexEquiv.symm k).elim 0 fun b : Fin s ↦ if b.val = i then Y.powerCoeff i else 0

lemma powerCoeff_of_lt {i : ℕ} {n : ℤ} (hi : 2 * i < s) (hn : n = i - s / 2) :
    Y.powerCoeff i = Y.genericConst.val ^ n := by sorry

lemma powerCoeff_of_le {i : ℕ} {n : ℤ} (hi : s ≤ 2 * i) (hn : n = i - (s - 1) / 2) :
    Y.powerCoeff i = -N * Y.genericConst.val ^ n := by sorry

lemma powerCoeff_ne_zero (i : ℕ) : Y.powerCoeff i ≠ 0 := by sorry

lemma stringPower_eq_single (i : Fin s) :
    Y.stringPower i = Pi.single (Y.indexEquiv (.inr i)) (Y.powerCoeff i) := by sorry

lemma stringPower_eq_zero {i : ℕ} (hi : s ≤ i) : Y.stringPower i = 0 := by sorry

lemma shift_factor_mul_powerCoeff (i : ℕ) :
    Y.genericConst * (if 2 * i + 1 = s then -N else if 2 * (i + 1) = s then -N * Y.genericConst else
      1) *
      Y.powerCoeff i = Y.powerCoeff (i + 1) := by sorry

lemma shift_mulVec_stringPower (i : Fin s) :
    Y.shift *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y.stringPower (i + 1) := by sorry

lemma form_stringPower (i l : Fin s) :
    star (Y.stringPower i) ⬝ᵥ V.J *ᵥ Y.stringPower l = if i.val + l + 1 = s then -N else 0 := by sorry

def middlePower : ι → E := Y.stringPower (s / 2)

lemma middlePower_eq_single (n : Fin s) (hn : 2 * n.val + 1 = s) :
    Y.middlePower = Pi.single (Y.indexEquiv (.inr n)) 1 := by sorry

lemma middlePower_apply_eq_zero (hs : Odd s) {k : ι} (hk : Y.gradeOf k ≠ 0) :
    Y.middlePower k = 0 := by sorry

lemma form_middlePower (hs : Odd s) : star Y.middlePower ⬝ᵥ V.J *ᵥ Y.middlePower = -N := by sorry

lemma stringMap_factor_mul_powerCoeff (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : ℕ) :
    (if Odd s ↔ 2 * i + 1 < s then 1 else Y.genericConst.val) * (if 2 * i + 1 = s then -N else 1) *
      Y.powerCoeff i = Y'.powerCoeff i := by sorry

lemma stringMap_mulVec_stringPower (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y'.stringPower i := by sorry

def stringSum (t : ℕ → 𝔸f E) : ι → 𝔸f E :=
  ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y.stringPower i

variable {Y}

lemma stringProj_stringSum [Fintype X] (t : ℕ → 𝔸f E) :
    Y.stringProj (Y.stringSum t) = Y.stringSum t := by sorry

lemma stringSum_apply_inr (t : ℕ → 𝔸f E) (b : Fin s) :
    Y.stringSum t (Y.indexEquiv (.inr b)) = algebraMap E (𝔸f E) (Y.powerCoeff b) * t b := by sorry

lemma exists_stringSum_eq [Fintype X] {y : ι → 𝔸f E} (hy : Y.stringProj y = y) :
    ∃ t : ℕ → 𝔸f E, Y.stringSum t = y := by sorry

lemma stringMapFin_stringPower {Y' : Grading V' N X' (s - 1)}
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMapFin Y' (algebraMap E (𝔸f E) ∘ Y.stringPower i) =
      algebraMap E (𝔸f E) ∘ Y'.stringPower i := by sorry

lemma stringMapFin_stringSum {Y' : Grading V' N X' (s - 1)} (hc : Y'.genericConst = Y.genericConst)
    (t : ℕ → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringSum t) = Y'.stringSum t := by sorry

end New.Grading

end
