import Lib.DiscreteSeries.FlenstedJensen.Defs

noncomputable section

section LagrangeWeights

open Finset Polynomial Lagrange

namespace New.DiscreteSeries

section Residues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {F : ℝ[X]}

lemma eval_derivative_nodal (x : ι → ℝ) (i : ι) :
    (derivative (nodal univ x)).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by sorry

theorem sum_eval_div_eval_derivative_nodal (hx : Function.Injective x) (hF : F.Monic)
    (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / (derivative (nodal univ x)).eval (x i) =
      if F.natDegree + 1 = Fintype.card ι then 1 else 0 := by sorry

theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Function.Injective x) {c : ℝ}
    (hc : ∀ i : ι, c ≠ x i) (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / ((x i - c) * (derivative (nodal univ x)).eval (x i)) =
      -(F.eval c / (nodal univ x).eval c) := by sorry

end Residues

section Signs

variable {M : ℕ} {x : Fin M → ℝ}

private lemma prod_erase_eq_prod_Ioi_mul_prod_Iio (f : Fin M → ℝ) (i : Fin M) :
    ∏ j ∈ univ.erase i, f j = (∏ j ∈ Ioi i, f j) * ∏ j ∈ Iio i, f j := by sorry

lemma derivative_nodal_sign_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by sorry

lemma derivative_nodal_sign_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by sorry

end Signs

end New.DiscreteSeries

end LagrangeWeights

end
