import Lib.CM.Integrality.IsogenyIntegrality
import Lib.General.Algebra.SeriesBounds
import Lib.General.NumberTheory.PadicLimitsValuation

section NegLogTheta

open PowerSeries WithPiTopology ComplexConjugate

namespace New

lemma continuous_rescale {p : ℕ} [Fact p.Prime] (f : ℂ_[p]⟦X⟧) :
    Continuous fun a : ℂ_[p] ↦ rescale a f := by sorry

lemma continuous_expSubst_smul {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : Continuous fun s : ℂ_[p] ↦ expSubst (s • g) := by sorry

lemma IsSeriesGenerator.isClosed {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) : IsClosed (B : Set ℂ_[p]⟦X⟧) := by sorry

lemma coeff_two_subst {p : ℕ} [Fact p.Prime] {T f : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) :
    coeff 2 (f.subst T) = coeff 1 f * coeff 2 T + coeff 2 f * coeff 1 T ^ 2 := by sorry

lemma IsSeriesGenerator.norm_coeff_two_le_one {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧}
    {T f : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) (hf : f ∈ B) (hf₁ : coeff 1 f = 0) : ‖coeff 2 f‖ ≤ 1 := by sorry

lemma expSubst_mul_expSubst_neg_eq_one {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : expSubst g * expSubst (-g) = 1 := by sorry

lemma expSubst_natCast_smul_eq_pow {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) (n : ℕ) : expSubst ((n : ℂ_[p]) • g) = expSubst g ^ n := by sorry

namespace CMLattice
variable {d : ℕ} (C : CMLattice d)

lemma deriv_theta_zero : deriv C.θ 0 = 0 := by sorry

lemma deriv_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) : deriv C.θ z ^ 2 =
    C.θ z * deriv (deriv C.θ) z + (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2 := by sorry

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

noncomputable def negLogTheta : ℂ_[p]⟦X⟧ := -logOf (taylorVia ιₚ C.θ)

lemma constantCoeff_taylorVia_theta : constantCoeff (taylorVia ιₚ C.θ) = 1 := by sorry

lemma constantCoeff_taylorVia_translatedX : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by sorry

lemma constantCoeff_negLogTheta : constantCoeff C.negLogTheta = 0 := by sorry

lemma taylorVia_theta_eq_expSubst : taylorVia ιₚ C.θ = expSubst (-C.negLogTheta) := by sorry

lemma derivative_taylorVia_theta :
    d⁄dX (taylorVia ιₚ C.θ) = -(taylorVia ιₚ C.θ * d⁄dX C.negLogTheta) := by sorry

lemma coeff_one_negLogTheta : coeff 1 C.negLogTheta = 0 := by sorry

lemma derivative_taylorVia_theta_sq : d⁄dX (taylorVia ιₚ C.θ) ^ 2 =
    taylorVia ιₚ C.θ * d⁄dX (d⁄dX (taylorVia ιₚ C.θ)) +
      (PowerSeries.C (ιₚ (-deriv (deriv C.θ) 0)) + taylorVia ιₚ C.translatedX) *
        taylorVia ιₚ C.θ ^ 2 := by sorry

lemma derivative_derivative_negLogTheta : d⁄dX (d⁄dX C.negLogTheta) =
    .C (2 * coeff 2 C.negLogTheta) + taylorVia ιₚ C.translatedX := by sorry

lemma expSubst_sub_rescale_eq (δ s : ℂ_[p]) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) =
      expSubst (s • C.negLogTheta) * rescale δ (taylorVia ιₚ C.θ) := by sorry

lemma expSubst_smul_negLogTheta_sub_rescale_eq {n : ℕ} {δ : ℂ_[p]} {u : ℂ_[p]⟦X⟧}
    (h_rescale : rescale δ (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ n * u) :
    expSubst ((n : ℂ_[p]) • C.negLogTheta - rescale δ C.negLogTheta) = u := by sorry

lemma X_sq_dvd_taylorVia_translatedX : X ^ 2 ∣ taylorVia ιₚ C.translatedX := by sorry

lemma coeff_two_taylorVia_translatedX : coeff 2 (taylorVia ιₚ C.translatedX) = 1 := by sorry

lemma expSubst_sub_rescale_mem_of_mem_quadInt [PrimeSevenModEight d] {a : ℂ} (ha : a ∈ quadInt d) :
    expSubst (ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta) ∈
      C.integralSeriesRing := by sorry

lemma mem_integralSeriesRing_of_mem_normPairClosure {F : ℂ_[p] → ℂ_[p] → ℂ_[p]⟦X⟧}
    (hF : Continuous F.uncurry)
    (h_base : ∀ a ∈ quadInt d, F (ιₚ a) (ιₚ (a * conj a)) ∈ C.integralSeriesRing) {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) : F δ s ∈ C.integralSeriesRing := by sorry

variable [PrimeSevenModEight d]

lemma rescale_translatedY_mem_of_mem_normPairClosure {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) :
    rescale δ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by sorry

lemma expSubst_sub_rescale_mem {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ normPairClosure d) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) ∈ C.integralSeriesRing := by sorry

lemma mul_coeff_two_negLogTheta_mem_valRingCp {a : ℂ} (ha : a ∈ quadInt d) :
    ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta ∈ valRingCp p := by sorry

lemma norm_sqrt_mul_coeff_two_negLogTheta_le_one :
    ‖ιₚ (.I * √d) * (2 * coeff 2 C.negLogTheta)‖ ≤ 1 := by sorry

end CMLattice

end New

end NegLogTheta

section LogTheta

open PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

@[simp] lemma mvPowerSeries_constantCoeff_eq (g : ℂ_[p]⟦X⟧) :
    MvPowerSeries.constantCoeff g = constantCoeff g := by sorry

end New

end LogTheta

section EulerAdditionFormula

open MvPowerSeries Finset Fin

namespace New

section LinearForms
variable {R X : Type} [CommRing R] [Fintype X]

lemma hasSubst_linearSeries (c : X → R) : PowerSeries.HasSubst (linearSeries c) := by sorry

lemma pderiv_linearSeries (c : X → R) (x : X) : pderiv x (linearSeries c) = C (c x) := by sorry

lemma pderiv_subst_linearSeries (c : X → R) (g : PowerSeries R) (x : X) :
    pderiv x (g.subst (linearSeries c)) =
      c x • (PowerSeries.derivative g).subst (linearSeries c) := by sorry

lemma rescale_subst_linearSeries_eq_mul (a c : X → R) (g : PowerSeries R) :
    rescale a (g.subst (linearSeries c)) = g.subst (linearSeries (a * c)) := by sorry

end LinearForms

section AdditionFormula
variable {A : Type} [CommRing A] (a x₀ y₀ x₁ y₁ u : A)

def eulerAddition : A :=
  (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
    u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) * (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁))

variable {a x₀ y₀ x₁ y₁ u}

lemma eulerAddition_mem {S : Subring A} (ha : a ∈ S) (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ S) (hx₁ : x₁ ∈ S)
    (hy₁ : y₁ ∈ S) (hu : u ∈ S) : eulerAddition a x₀ y₀ x₁ y₁ u ∈ S := by sorry

lemma derivation_eulerAddition {R : Type} [CommRing R] [Algebra R A] (D : Derivation R A A)
    (h₀ : y₀ ^ 2 + a * x₀ * y₀ = x₀ ^ 3 + x₀) (h₁ : y₁ ^ 2 + a * x₁ * y₁ = x₁ ^ 3 + x₁)
    (hu : u * (1 - x₀ * x₁) = 1) (ha : D a = 0)
    (hx₀ : D x₀ = 2 * y₀ + a * x₀) (hy₀ : D y₀ = 1 + 3 * x₀ ^ 2 - a * y₀)
    (hx₁ : D x₁ = -(2 * y₁ + a * x₁)) (hy₁ : D y₁ = -(1 + 3 * x₁ ^ 2 - a * y₁)) :
    D (eulerAddition a x₀ y₀ x₁ y₁ u) = 0 := by sorry

end AdditionFormula

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

lemma constantCoeff_translatedY_subst_linearSeries (c : X → ℂ_[p]) :
    constantCoeff ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) = 0 := by sorry

lemma hasSubst_translatedY_subst (μ : I → X → ℂ_[p]) :
    HasSubst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) := by sorry

noncomputable def multiSeriesRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  ((substAlgHom (a := (taylorVia ιₚ C.translatedY).subst ∘ linearSeries ∘ μ)
    (C.hasSubst_translatedY_subst μ)).toRingHom.comp (seriesToCp (p := p))).range

lemma mem_multiSeriesRing_iff : H ∈ C.multiSeriesRing μ ↔ ∃ G : MvPowerSeries I (valRingCp p),
    (seriesToCp G).subst
      (fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = H := by sorry

lemma C_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : MvPowerSeries.C c ∈ C.multiSeriesRing μ := by sorry

lemma smul_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) :
    c • H ∈ C.multiSeriesRing μ := by sorry

lemma constantCoeff_subst_translatedY_subst (μ : I → X → ℂ_[p]) (G : MvPowerSeries I ℂ_[p]) :
    constantCoeff (G.subst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
      constantCoeff G := by sorry

lemma norm_constantCoeff_le_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ) :
    ‖constantCoeff H‖ ≤ 1 := by sorry

lemma exists_mul_eq_one_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ)
    (h_unit : ‖constantCoeff H‖ = 1) : ∃ K ∈ C.multiSeriesRing μ, H * K = 1 := by sorry

lemma taylorVia_curve_eq_subst_linearSeries (c : X → ℂ_[p]) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries c) ^ 2 +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c) *
          (taylorVia ιₚ C.translatedY).subst (linearSeries c) =
      (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 3 +
        (taylorVia ιₚ C.translatedX).subst (linearSeries c) := by sorry

lemma pderiv_translatedX_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedX).subst (linearSeries c)) =
      c j • (2 * (taylorVia ιₚ C.translatedY).subst (linearSeries c) +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c)) := by sorry

lemma pderiv_translatedY_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) =
      c j • (1 + 3 * (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 2 -
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedY).subst (linearSeries c)) := by sorry

variable {C}

lemma subst_mem_multiSeriesRing (μ : I → X → ℂ_[p]) [PrimeSevenModEight d] {v : PowerSeries ℂ_[p]}
    (hv : v ∈ C.integralSeriesRing) (i : I) :
    v.subst (linearSeries (μ i)) ∈ C.multiSeriesRing μ := by sorry

omit [PadicPlace p] in

lemma eq_of_pderiv_sub_eq_of_rescale_eq {E F : MvPowerSeries (Fin 2) ℂ_[p]}
    (h_deriv : E.pderiv 0 - E.pderiv 1 = F.pderiv 0 - F.pderiv 1)
    (h_zero : E.rescale ![0, 1] = F.rescale ![0, 1]) : E = F := by sorry

variable (C)

lemma translatedY_add_mem_multiSeriesRing [PrimeSevenModEight d] :
    (taylorVia ιₚ C.translatedY).subst (linearSeries 1) ∈ C.multiSeriesRing !![1, 0; 0, 1] := by sorry

end CMLattice

end New

end EulerAdditionFormula
