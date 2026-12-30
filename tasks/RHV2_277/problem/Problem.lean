import Lib.Analytic.EntireLFunction
import Lib.CM.ConjugateCurve
import Lib.CM.Integrality.IsogenyIntegrality
import Lib.CM.KroneckerLimit
import Lib.ClassField.HeckeL.EulerProduct
import Lib.ClassField.Places.ValuationSubrings

section QuadraticZeta

open NumberField Ideal ClassGroup Nat Equiv Complex CharP DirichletCharacter

namespace New.QuadField

variable {d : ℕ} [PrimeSevenModEight d]

lemma eq_d_of_span_eq_sq {p : ℕ} (hp : Fact p.Prime) (C : Ideal (𝓞 (QuadField d)))
    (hC : span {(p : 𝓞 (QuadField d))} = C ^ 2) :
    p = d := by sorry

lemma classGroup_sq_bijective :
    Function.Bijective fun c : ClassGroup (𝓞 (QuadField d)) ↦ c ^ 2 := by sorry

open scoped Classical in

lemma eulerFactor_mul_eq_prod_inv {p : ℕ} [hp : Fact p.Prime] {w J : FinPlace (QuadField d)}
    (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal)
    (h_split : w = J ∧ w.q = p ^ 2 ∨
      w.q = p ∧ J.q = p ∧ span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal) (s : ℝ) :
    (1 - (p : ℂ) ^ (-s : ℂ))⁻¹ * (1 - chiK d p * (p : ℂ) ^ (-s : ℂ))⁻¹ =
      (∏ v ∈ {w, J}, (1 - (v.q : ℂ) ^ (-s : ℂ)))⁻¹ := by sorry

seal Finset.prod in

lemma eulerProd_one_eq_zeta_mul {s : ℝ} (hs : 1 < s) :
    eulerProd (K := QuadField d) 1 s = riemannZeta s * entireL (quadTwist (N := 1) 1 d) s := by sorry

end New.QuadField

end QuadraticZeta

namespace New

open Complex NumberField Real FractionalIdeal Finset Prod QuadField ClassGroup IsAlgClosed Nat

variable {d : ℕ} [PrimeSevenModEight d]

lemma CMLattice.exists_latticeModule_eq_scaledIdeal_sq (D : CMLattice d) :
    ∃ (w : ℂˣ) (𝔠 : nonZeroDivisors (Ideal (𝓞 (QuadField d)))),
      D.latticeModule = scaledIdeal d (w, FractionalIdeal.mk0 (QuadField d) 𝔠 ^ 2) := by sorry

lemma CMLattice.exists_finAdele_taylorVia_twistedTranslate_theta (C : CMLattice d)
    (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ} (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) {Ω : ℂ}
    {e : ℕ} (he : e ≠ 0) (hΩ : Ω * e ∈ (C.galConjugate σ).Λ)
    (h_le : ∀ v ∈ (C.galConjugate σ).Λ,
      ∃ a : 𝓞 (QuadField d), Ω * ((a : QuadField d) / e : QuadField d) = v) :
    ∃ β : 𝔸f (QuadField d), ∀ x : QuadField d,
      ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
        ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
          taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
            taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ) := by sorry

structure CMLattice.IsComplexMultiplicationData (C : CMLattice d) (σ : Gal(ℂ/QuadField d))
    (Ω₀ Ω : ℂˣ) (𝔠 : Ideal (𝓞 (QuadField d))) (β : 𝔸f (QuadField d)) : Prop where

  ideal_ne_bot : 𝔠 ≠ ⊥

  mem_lattice_iff (z : ℂ) : z ∈ (C.galConjugate σ).Λ ↔
    ∃ a ∈ 𝔠 ^ 2, Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = z

  area_eq : (C.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √d / 2

  exists_mul_mem_latticeModule : ∃ e : ℕ+, Ω.val * e ∈ (C.galConjugate σ).latticeModule

  taylorVia_twistedTranslate_theta (x : QuadField d) :
    ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
      ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
        taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
          taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ)

lemma CMLattice.complex_multiplication_theta (C : CMLattice d) (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) :
    ∃ (Ω : ℂˣ) (𝔠 : Ideal (𝓞 (QuadField d))) (β : 𝔸f (QuadField d)),
      C.IsComplexMultiplicationData σ Ω₀ Ω 𝔠 β := by sorry

lemma hasSum_ideal_classes {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    {𝔟 : ι → (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ} (f : ℚ → ℝ)
    (h_classes : ∀ C : ClassGroup (𝓞 K), ∃! c : ι, ClassGroup.mk K (𝔟 c) = C)
    (hf_zero : f 0 = 0) {S : ι → ℝ}
    (hS : ∀ c : ι,
      HasSum (fun y : (𝔟 c).val.val ↦ f (|Algebra.norm ℚ y.val| / absNorm (𝔟 c).val)) (S c)) :
    HasSum (fun I : Ideal (𝓞 K) ↦ Nat.card (𝓞 K)ˣ * f I.absNorm) (∑ c : ι, S c) := by sorry

lemma CMLattice.norm_prod_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      scaledIdeal d (f c) * (A c).latticeModule ≤ (B c).latticeModule)
    (h_one : 1 ∈ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).2.val) :
    ‖ιₚ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).1‖ ≤ 1 := by sorry

omit [PrimeSevenModEight d] in

lemma QuadField.scaledIdeal_inv_mul_le_iff
    (x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ)
    {M M' : Submodule (𝓞 (QuadField d)) ℂ} :
    scaledIdeal d x⁻¹ * M' ≤ M ↔ M' ≤ scaledIdeal d x * M := by sorry

lemma CMLattice.prod_norm_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      (B c).latticeModule = scaledIdeal d (f c) * (A c).latticeModule)
    (h_prod : ∏ c : ClassGroup (𝓞 (QuadField d)), (f c).2 = 1) :
    ∏ c : ClassGroup (𝓞 (QuadField d)), ‖ιₚ (f c).1‖ = 1 := by sorry

lemma CMLattice.scaledIdeal_map_mul_galConjugate_le (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_le : scaledIdeal d x * C.latticeModule ≤ D.latticeModule) :
    scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule ≤
      (D.galConjugate σ).latticeModule := by sorry

lemma CMLattice.latticeModule_galConjugate_eq_mul (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_lattice : D.latticeModule = scaledIdeal d x * C.latticeModule) :
    (D.galConjugate σ).latticeModule =
      scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule := by sorry

lemma CMLattice.riemannZeta₁_mul_entireL_eq_sum {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {v : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hE : ∀ c : ClassGroup (𝓞 (QuadField d)), (E c).latticeModule = scaledIdeal d (v c))
    (hv : ∀ g : ClassGroup (𝓞 (QuadField d)),
      ∃! c : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (v c).2 = g)
    {s : ℝ} (hs : 1 < s) {F : ClassGroup (𝓞 (QuadField d)) → ℝ}
    (hF : ∀ c : ClassGroup (𝓞 (QuadField d)), HasSum (fun l : (E c).periodPair.lattice ↦
      (s - 1) * (‖l.val‖ ^ 2 / (2 / √d) / (E c).periodPair.area) ^ (-s)) (F c)) :
    riemannZeta₁ s * (Nat.card (𝓞 (QuadField d))ˣ * entireL (quadTwist (N := 1) 1 d) s) =
      ↑(∑ c : ClassGroup (𝓞 (QuadField d)), F c) := by sorry

lemma CMLattice.sum_kronecker_terms {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {v : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hE : ∀ c : ClassGroup (𝓞 (QuadField d)), (E c).latticeModule = scaledIdeal d (v c))
    (hv : ∀ g : ClassGroup (𝓞 (QuadField d)),
      ∃! c : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (v c).2 = g) :
    ∑ c : ClassGroup (𝓞 (QuadField d)),
        (2 * eulerMascheroniConstant - Real.log ((E c).area / (2 / √d) / π ^ 2) -
          Real.log ‖(E c).a₁ ^ 4 - 64‖ / 6) =
      classNumber (QuadField d) * (2 * eulerMascheroniConstant - chowlaSelbergConst d) := by sorry

lemma QuadField.exists_mk_eq_and_prod_eq_one :
    ∃ 𝔠 : ClassGroup (𝓞 (QuadField d)) →
        (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ,
      (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞) ∧
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1 := by sorry

lemma CMLattice.prod_area_mul_norm_disc_galConjugate (σ : Gal(ℂ/QuadField d)) {C : CMLattice d}
    {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d} {μ : ClassGroup (𝓞 (QuadField d)) → ℂˣ}
    {𝔠 : ClassGroup (𝓞 (QuadField d)) →
      (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)),
      (D 𝒞).latticeModule = scaledIdeal d (μ 𝒞, 𝔠 𝒞) * C.latticeModule)
    (h_prod : ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1) {u : ℂ}
    (hu : u ^ (12 * classNumber (QuadField d)) =
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), μ 𝒞 ^ 12 * ((D 𝒞).a₁ ^ 4 - 64)) :
    ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)),
        ((D 𝒞).galConjugate σ).area * ‖((D 𝒞).galConjugate σ).a₁ ^ 4 - 64‖ ^ (6⁻¹ : ℝ) =
      ((C.galConjugate σ).area * ‖σ u‖ ^ 2) ^ classNumber (QuadField d) := by sorry

lemma CMLattice.chowla_selberg (C : CMLattice d) :
    ∃ u : ℂ,

      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ = 1) ∧

      ∀ σ : Gal(ℂ/QuadField d),
        (C.galConjugate σ).area * ‖σ u‖ ^ 2 = π * rexp (chowlaSelbergConst d) * (2 * π / √d) := by sorry

end New
