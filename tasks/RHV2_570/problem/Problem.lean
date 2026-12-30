import Lib.Weil.Periods.BesselIntegral
import Lib.Weil.Periods.Equivariant

open MeasureTheory Measure

noncomputable section

lemma New.isMulRightInvariant_of_prod {A B : Type*} [Group A] [MeasurableSpace A] [MeasurableMul A]
    [Group B] [MeasurableSpace B] [MeasurableMul B] {μ : Measure A} {η : Measure B}
    [SigmaFinite μ] [SigmaFinite η] [NeZero μ] [NeZero η]
    (h_prod : (μ.prod η).IsMulRightInvariant) :
    μ.IsMulRightInvariant ∧ η.IsMulRightInvariant := by sorry

namespace New.Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

private lemma mem_besselReal_iff {x : GInf E ε} :
    x ∈ Y.besselReal ↔ ((x, 1) : G E ε) ∈ Y.besselGroup := by sorry

private lemma mem_besselFin_iff {t : Gf E ι} :
    t ∈ Y.besselFin ↔ ((1, t) : G E ε) ∈ Y.besselGroup := by sorry

lemma mk_mem_besselGroup (z : Y.besselReal × Y.besselFin) :
    (((z.1 : GInf E ε), (z.2 : Gf E ι)) : G E ε) ∈ Y.besselGroup := by sorry

lemma fst_mem_besselReal (r : Y.besselGroup) : (r : G E ε).1 ∈ Y.besselReal := by sorry

def besselProdEquiv : Y.besselReal × Y.besselFin ≃ₜ* Y.besselGroup where
  toFun z := ⟨(z.1.1, z.2.1), Y.mk_mem_besselGroup z⟩
  invFun r := (⟨r.1.1, Y.fst_mem_besselReal r⟩, ⟨r.1.2, Y.snd_mem_besselFin r.2⟩)
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma isHaarMeasure_map_besselProdEquiv :
    ((haar.prod haar).map Y.besselProdEquiv : Measure Y.besselGroup).IsHaarMeasure := by sorry

theorem isMulRightInvariant_haar_besselReal_besselFin [Fintype X] :
    (haar : Measure Y.besselReal).IsMulRightInvariant ∧
    (haar : Measure Y.besselFin).IsMulRightInvariant := by sorry

lemma exists_integral_eq_mul_integral_besselReal (K : Subgroup (Gf E ι)) [hK : IsLevel K] :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (t₀ : Y.besselFin) {f : Y.besselGroup → ℂ} {a : Y.besselReal → ℂ},
      (∀ (s : Y.besselReal) (t : Y.besselFin), f (Y.besselProdEquiv (s, t₀ * t)) =
        a s * (K : Set (Gf E ι)).indicator 1 (t : Gf E ι)) →
      Integrable f haar →
        Integrable a haar ∧
        ∫ r : Y.besselGroup, f r ∂haar = c * ∫ s : Y.besselReal, a s ∂haar := by sorry

end New.Grading

end
