import Lib.CM.FormalGroup.PrimeNotation
import Lib.CM.Integrality.IsogenyIntegrality

open PowerSeries IsLocalRing ComplexConjugate

namespace New

lemma order_subst {k : Type*} [Field k] {g : k⟦X⟧} (hg : constantCoeff g = 0) (f : k⟦X⟧) :
    order (subst g f : k⟦X⟧) = f.order * g.order := by sorry

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

noncomputable def reducedOrder (f : ℂ_[p]⟦X⟧) : ℕ∞ :=
  let expansion : (valRingCp p)⟦X⟧ :=
    Function.invFun (fun g ↦ subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) f
  (expansion.map (residue (valRingCp p))).order

lemma constantCoeff_taylorVia_translatedY : constantCoeff (taylorVia ιₚ C.translatedY) = 0 := by sorry

lemma coeff_one_taylorVia_translatedY : coeff 1 (taylorVia ιₚ C.translatedY) = 1 := by sorry

lemma exists_eq_subst_of_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) := by sorry

lemma reducedOrder_subst_translatedY (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order := by sorry

lemma reducedOrder_mul {f g : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hg : g ∈ C.integralSeriesRing) :
    C.reducedOrder (f * g) = C.reducedOrder f + C.reducedOrder g := by sorry

lemma reducedOrder_subst {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst T (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order * C.reducedOrder T := by sorry

lemma reducedOrder_eq_zero {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hf₀ : ‖constantCoeff f‖ = 1) : C.reducedOrder f = 0 := by sorry

lemma reducedOrder_eq_one {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (hT₁ : ‖coeff 1 T‖ = 1) : C.reducedOrder T = 1 := by sorry

variable [PrimeSevenModEight d]

lemma reducedOrder_translatedX : C.reducedOrder (taylorVia ιₚ C.translatedX) = 2 := by sorry

noncomputable def insepDegree (α : ℂ) : ℕ∞ :=
  C.reducedOrder (rescale (ιₚ α) (taylorVia ιₚ C.translatedY))

lemma rescale_translatedY_mem_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) :
    rescale (ιₚ α) (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by sorry

lemma reducedOrder_rescale {α : ℂ} (hα : α ∈ quadInt d) {f : ℂ_[p]⟦X⟧}
    (hf : f ∈ C.integralSeriesRing) :
    C.reducedOrder (rescale (ιₚ α) f) = C.reducedOrder f * C.insepDegree α := by sorry

lemma insepDegree_mul {α β : ℂ} (hα : α ∈ quadInt d) (hβ : β ∈ quadInt d) :
    C.insepDegree (α * β) = C.insepDegree α * C.insepDegree β := by sorry

lemma insepDegree_eq_one {α : ℂ} (hα : α ∈ quadInt d) (hα_unit : ‖ιₚ α‖ = 1) :
    C.insepDegree α = 1 := by sorry

lemma insepDegree_pow {α : ℂ} (hα : α ∈ quadInt d) (n : ℕ) :
    C.insepDegree (α ^ n) = C.insepDegree α ^ n := by sorry

lemma norm_torsionValue_sigma_sq_t : ‖ιₚ (C.torsionValue 2 (C.σ ^ 2) C.t)‖ = 1 := by sorry

lemma isTorsion_t_div {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.IsTorsion (C.t / α) := by sorry

lemma exists_rescale_sigma_sq_eq {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ R : Polynomial ℂ,
      (∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1) ∧
      (∃ i ≤ ν, ‖ιₚ (R.coeff i)‖ = 1) ∧
      rescale (ιₚ α) (taylorVia ιₚ (C.σ ^ 2)) =
        taylorVia ιₚ C.θ ^ (2 * ν) * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by sorry

omit [PrimeSevenModEight d] in

lemma taylorVia_sigma_sq :
    taylorVia ιₚ (C.σ ^ 2) = taylorVia ιₚ C.translatedX * taylorVia ιₚ C.θ ^ 2 := by sorry

lemma exists_rescale_theta_eq_pow_mul_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ v ∈ C.integralSeriesRing, constantCoeff v = 1 ∧
      rescale (ιₚ α) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ ν * v := by sorry

lemma reducedOrder_aeval_translatedX_le {R : Polynomial ℂ} (hR : ∀ j : ℕ, ‖ιₚ (R.coeff j)‖ ≤ 1)
    {i : ℕ} (hi : ‖ιₚ (R.coeff i)‖ = 1) :
    C.reducedOrder ((R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)) ≤ 2 * i := by sorry

lemma insepDegree_le {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.insepDegree (p := p) α ≤ ν := by sorry

lemma insepDegree_piPrime_le : C.insepDegree (p := p) (piPrime d p) ≤ primeNorm d p := by sorry

end CMLattice

end New
