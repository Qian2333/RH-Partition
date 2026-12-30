import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.General.LinearAlgebra.HermitianMatrices

section KernelVanishing

open MeasureTheory Complex BoundedContinuousFunction

namespace New.DiscreteSeries

lemma eq_zero_of_anticommute {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {U X : A}
    (hU : ‖1 - U‖ ≤ 1 / 2) (h_anti : U * X = -(X * U)) : X = 0 := by sorry

lemma integrable_mul_translate {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G] {k : G → ℂ} (hk : Integrable k)
    (φ : G →ᵇ ℂ) (y : G) : Integrable fun g : G ↦ k g * φ (y * g) := by sorry

lemma norm_integral_mul_translate_le {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {k : G → ℂ} (hk : Integrable k) (φ : G →ᵇ ℂ) (y : G) :
    ‖∫ g : G, k g * φ (y * g)‖ ≤ ‖hk.toL1‖ * ‖φ‖ := by sorry

lemma norm_integral_mul_translate_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ} (he : Integrable e) (φ : G →ᵇ ℂ) (y b : G) :
    ‖(∫ g : G, e g * φ (y * g)) - ∫ g : G, e g * φ (y * b * g)‖ ≤
      ‖(he.sub (he.comp_mul_left b⁻¹)).toL1‖ * ‖φ‖ := by sorry

lemma norm_integral_mul_phase_sub_le {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {e : G → ℂ} {H ℓ : G → ℝ} (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g)
    (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) (θ : ℝ) (φ : G →ᵇ ℂ) (y : G) :
    ‖∫ g : G, e g * ((circleMap 0 1 (H (y * g) * θ) - circleMap 0 1 (H y * θ)) * φ (y * g))‖ ≤
      |θ| * (∫ g : G, ‖e g‖ * ℓ g) * ‖φ‖ := by sorry

lemma exists_kernel_operator {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G] {e : G → ℂ} (he : Integrable e) :
    ∃ T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ, ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g) := by sorry

lemma kernel_operator_idempotent {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsHaarMeasure] {e : G → ℂ} (h_ker : IsIdempotentKernel e)
    {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g)) (φ : G →ᵇ ℂ) :
    T (T φ) = T φ := by sorry

lemma exists_left_translation_operator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasureSpace G] {e : G → ℂ} {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {D : Subgroup (G × ℂˣ)} {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) :
    ∃ U : V →L[ℂ] V, ∀ (φ : V) (y : G), (U φ).1 y = φ.1 (a * y) := by sorry

lemma norm_one_sub_left_translation_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ}
    (he : Integrable e) {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {D : Subgroup (G × ℂˣ)} {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) {b : G → G} (hb : ∀ y : G, (y * b y * y⁻¹, z) ∈ D)
    (hb_dist : ∀ y : G, ‖(he.sub (he.comp_mul_left (b y)⁻¹)).toL1‖ < 1 / 2)
    {U : V →L[ℂ] V} (hU : ∀ (φ : V) (y : G), (U φ).1 y = φ.1 (a * y)) : ‖1 - U‖ ≤ 1 / 2 := by sorry

lemma eq_zero_of_map_phase_mul_eq_zero {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {e : G → ℂ} {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g)) {H ℓ : G → ℝ}
    (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) {θ : ℝ}
    (hθ : |θ| * ∫ g : G, ‖e g‖ * ℓ g < 1) {χ φ : G →ᵇ ℂ}
    (hχ : ∀ g : G, χ g = circleMap 0 1 (H g * θ)) (h_fix : T φ = φ) (h_zero : T (χ * φ) = 0) :
    φ = 0 := by sorry

lemma eq_zero_of_mem_fixed_invariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ}
    (he : Integrable e) {H ℓ : G → ℝ} (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH : Continuous H)
    (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) {D : Subgroup (G × ℂˣ)}
    (hD_shift : ∀ w ∈ D, ∀ g : G, H (w.1 * g) = -Real.log ‖(w.2 : ℂ)‖ + H g)
    {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ} (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    (hTV : ∀ φ : G →ᵇ ℂ, (∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g) → T φ ∈ V)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) (hτ : Real.log ‖(z : ℂ)‖ ≠ 0) {b : G → G}
    (hb : ∀ y : G, (y * b y * y⁻¹, z) ∈ D)
    (hb_dist : ∀ y : G, ‖(he.sub (he.comp_mul_left (b y)⁻¹)).toL1‖ < 1 / 2) (ψ : V) : ψ = 0 := by sorry

theorem integral_idempotentKernel_mul_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsHaarMeasure] {e : G → ℂ} (H ℓ : G → ℝ) (D : Subgroup (G × ℂˣ))
    (h_ker : IsIdempotentKernel e) (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH : Continuous H)
    (hH_lip : ∀ x g : G, |H (x * g) - H x| ≤ ℓ g)
    (hD_shift : ∀ z ∈ D, ∀ g : G, H (z.1 * g) = -Real.log ‖(z.2 : ℂ)‖ + H g)
    (hD_near : ∀ W ∈ nhds (1 : G), ∃ c : ℂˣ,
      Real.log ‖(c : ℂ)‖ ≠ 0 ∧ ∀ x : G, ∃ b ∈ W, (x * b * x⁻¹, c) ∈ D)
    (f : G →ᵇ ℂ) (hf : ∀ r : G, (r, 1) ∈ D → ∀ g : G, f (r * g) = f g) (x : G) :
    ∫ g : G, e g * f (x * g) = 0 := by sorry

end New.DiscreteSeries

end KernelVanishing

section Dilations

open Matrix Submodule New U Norms.L2Operator

lemma New.DiscreteSeries.exists_isStarProjection_mul_eq_zero_iff {n m : Type} [Fintype n]
    (B : Matrix m n ℂ) :
    ∃ p : Matrix n n ℂ, IsStarProjection p ∧
      ∀ {l : Type} (v : Matrix n l ℂ), p * v = 0 ↔ B * v = 0 := by sorry

theorem New.DiscreteSeries.exists_conj_mem_dilationGroup {n m : Type} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} {A : Matrix n m ℂ} [hJ : IsHermitianInvolution J] (hA : Aᴴ * (J * A) = 0)
    (x : U J) {c : ℝ} (hc : 0 < c) :
    ∃ y : U J,
      dist (y : Matrix n n ℂ) 1 ≤ c ∧
      (x * y * x⁻¹, Units.mk0 (1 + c : ℂ) (mod_cast (add_pos one_pos hc).ne')) ∈
        dilationGroup A := by sorry

end Dilations
