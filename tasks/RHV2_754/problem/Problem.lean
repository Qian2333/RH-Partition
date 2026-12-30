import New.Reduction.Lattices.Colength
import New.UpperBound.Divisibility.SetupAtLevel
import New.UpperBound.Objects.Rows

noncomputable section

namespace New

open Finset

lemma colengthDvd_span_pow_monomials {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] (N : O)
    {k a : ℕ} (i : Fin k) :
    ColengthDvd ⊤
      (Submodule.span O (Set.range fun α : Monomials (Fin k) a ↦ Pi.single α (N ^ α.val i)))
      (N ^ ∑ α : Monomials (Fin k) a, α.val i) := by sorry

lemma mul_sum_monomials_apply {k a : ℕ} (i : Fin k) :
    k * ∑ α : Monomials (Fin k) a, α.val i = a * Fintype.card (Monomials (Fin k) a) := by sorry

end New

namespace New.Data

open Matrix Finset Equiv IsSplitLevel

variable {P : Parameters} (D : Data P)

noncomputable def sumDegreeOf (a : D.X 0) : ℕ :=
  ∑ i : StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount, ∑ τ : D.Φ,
    tableauWeight i.2 τ a

lemma sumDegreeOf_eq (a b : D.X 0) : D.sumDegreeOf a = D.sumDegreeOf b := by sorry

lemma mul_sumDegreeOf_le (u : D.X 0) :
    D.k * D.sumDegreeOf u ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) := by sorry

variable [PadicPlace D.N]

lemma integralFormsAt_one_le :
    integralFormsAt D.SourceForm 1 ≤ integralFormsAt D.SourceForm (D.dualPointN 0) := by sorry

seal Finset.univ in

lemma exists_mul_dualPointN_mem_integralAbove (c : Gf D.E (D.X 0)) :
    ∃ γ : U (stdSpace D.E (D.X 0)).J,
      stdEmbFin γ * c * D.dualPointN 0 ∈ integralAbove (D.X 0) D.N ∧
      (D.diagPoint 0 D.nonInducedPlaces)⁻¹ * (stdEmbFin γ * c * D.diagPointN 0) ∈
        integralAbove (D.X 0) D.N := by sorry

lemma colengthDvd_integralFormsAt_diagPointN :
    ColengthDvd (integralFormsAt D.SourceForm (D.dualPointN 0))
      (integralFormsAt D.SourceForm (D.diagPointN 0)) (D.N ^ D.sumDegreeOf (.inr ())) := by sorry

seal Finset.univ in

lemma upOperator_mem_integralFormsAt {φ : D.FormX 0}
    (hφ : φ ∈ integralFormsAt D.SourceForm (D.diagPointN 0)) :
    upOperator (D.formRepAtN 0) φ ∈ integralFormsAt D.SourceForm (D.dualPointN 0) := by sorry

lemma colengthDvd_comap_upOperator_pow (i : ℕ) :
    ColengthDvd (integralFormsAt D.SourceForm 1)
      ((integralFormsAt D.SourceForm (D.diagPointN 0)).comap
        ((upOperator (D.formRepAtN 0) ^ i).restrictScalars embValRing))
      (D.N ^ (D.sumDegreeOf (.inr ()) * (i + 1))) := by sorry

lemma exists_colengthDvd_upIntegralForms_pow :
    ∃ e : ℕ,
      e ≤ D.m * D.f * D.b * Module.finrank ℂ D.SourceForm ∧
      ColengthDvd (integralFormsAt D.SourceForm 1) D.upIntegralForms (D.N ^ e) := by sorry

end New.Data

end
