import Lib.DiscreteSeries.Bessel.Basic

namespace New.Filling

open Matrix Finset

noncomputable def besselCharMatrix {A : Type*} {𝔰 : Shape} [CommRing A] (T : 𝔰.Form A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  of fun y x ↦
    ∑ a : Fin 𝔰.ϱ,
      ((if .inl a = x then (if 𝔰.besselFrame a.succ = y then 1 else 0) else 0) +
        if eStar a = y then T.splitGram (𝔰.besselFrame a.succ) x else 0)

variable {A : Type} {𝔰 : Shape} [CommRing A] {T : 𝔰.Form A} [StarRing A]

lemma trace_besselCharMatrix_mul (u : T.G) :
    (besselCharMatrix T * u.val.val).trace = simpleRootSum u + star (simpleRootSum u⁻¹) := by sorry

lemma simpleRootSum_inv (u : T.G) (hu : u ∈ besselS) : simpleRootSum u⁻¹ = -simpleRootSum u := by sorry

end New.Filling

section BesselSchurBound

open MeasureTheory ContinuousLinearMap InnerProductSpace ENNReal

namespace New

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G]
  {F : G → E}
  [BorelSpace G] [(volume : Measure G).IsHaarMeasure] {x z ψ c : G → ℂ} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ν : Measure G} [SFinite ν] {S : Subgroup G}
  {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G] [ρ.IsInvInvariant] {d : ℝ}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [(volume : Measure G).IsHaarMeasure] [InnerProductSpace ℂ E] [CompleteSpace E] [SFinite ν] in

lemma lintegral_enorm_sq (hF_int : Integrable F ν) (h_top : MemLp F ∞ ν) :
    ∫⁻ y : G, ‖F y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y : G, ‖F y‖ ^ 2 ∂ν) := by sorry

theorem IsIdempotentKernel.integral_inv_mul_translate [(volume : Measure G).IsMulRightInvariant]
    [LocallyCompactSpace G] [PolishSpace G] (hψ : IsIdempotentKernel ψ) (g y : G) :
    ∫ a : G, ψ a⁻¹ * ψ (g * (a * y)) = ψ g / ψ 1 * ψ y := by sorry

theorem convolve_star (hψ : IsIdempotentKernel ψ) (hx_conv : convolve ψ x = x) :
    convolve (fun y : G ↦ ⟪x y⁻¹, 1⟫_ℂ) ψ = fun y : G ↦ ⟪x y⁻¹, 1⟫_ℂ := by sorry

variable [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]

theorem integrable_convolve (hx : Integrable x) (hz : Integrable z) :
    Integrable (convolve x z) := by sorry

theorem IsBoundedMeasurable.continuous_convolve (hF : IsBoundedMeasurable F)
    (hx : Integrable x) : Continuous (convolve F x) := by sorry

theorem IsBoundedMeasurable.convolve_right (hF : IsBoundedMeasurable F) (hx : Integrable x) :
    IsBoundedMeasurable (convolve F x) := by sorry

omit [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]
  [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in

theorem IsBoundedMeasurable.integrable_smul (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (y : G) : Integrable fun a : G ↦ x a • F (y * a) := by sorry

theorem IsBoundedMeasurable.convolve_assoc (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (hz : Integrable z) : convolve (convolve F x) z = convolve F (convolve x z) := by sorry

section Translates

omit [CompleteSpace E] [SFinite ν] in

theorem IsBoundedMeasurable.identDistrib_norm_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (g : G) :
    ProbabilityTheory.IdentDistrib (fun y : G ↦ ‖F (y * g)‖) (fun y : G ↦ ‖F y‖) ν ν := by sorry

omit [CompleteSpace E] in

theorem IsBoundedMeasurable.integrable_prod_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) :
    Integrable (fun p : G × G ↦ x p.1⁻¹ • F (p.2 * p.1)) (volume.prod ν) := by sorry

theorem IsBoundedMeasurable.integral_inner_convolve (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) {h : G → E} (hh : IsBoundedMeasurable h) :
    ∫ y : G, ⟪h y, convolve F x y⟫_ℂ ∂ν =
      ∫ a : G, x a⁻¹ * ∫ y : G, ⟪h y, F (y * a)⟫_ℂ ∂ν := by sorry

theorem IsBoundedMeasurable.integral_inner_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F) {d : ℝ}
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hF_conv : convolve F ψ = F) (a b : G) :
    ∫ y : G, ⟪F (y * a), F (y * b)⟫_ℂ ∂ν = ψ (a⁻¹ * b) / d * (∫ y : G, ‖F y‖ ^ 2 ∂ν : ℝ) := by sorry

end Translates

theorem IsBoundedMeasurable.integral_smul_convolve (hF : IsBoundedMeasurable F)
    (hx : Integrable x) (hz : Integrable z) :
    ∫ g : G, z g • convolve F x g = convolve F (convolve x fun a : G ↦ z a⁻¹) 1 := by sorry

theorem IsBoundedMeasurable.inner_convolve (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (u : E) (g : G) : ⟪u, convolve F x g⟫_ℂ = ∫ a : G, x a⁻¹ * ⟪u, F (g * a)⟫_ℂ := by sorry

omit [MeasureSpace G] [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [PolishSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in

theorem continuous_of_inner_eq {w : G → E} {k : G → ℂ} (hk : Continuous k)
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = k (a⁻¹ * b)) : Continuous w := by sorry

theorem IsIdempotentKernel.integral_mul_conj_translate (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) (a b : G) :
    ∫ g : G, x (a⁻¹ * g) * starRingEnd ℂ (x (b⁻¹ * g)) =
      ψ (a⁻¹ * b) / d * (∫ g : G, ‖x g‖ ^ 2 : ℝ) := by sorry

section Orbit

omit [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in

theorem IsIdempotentKernel.isBoundedMeasurable_of_inner_eq (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) : IsBoundedMeasurable w := by sorry

theorem IsIdempotentKernel.inner_convolve_eq (hx : Integrable x) (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) (a g : G) :
    ⟪w a, convolve w x g⟫_ℂ = q / d * x (a⁻¹ * g) := by sorry

theorem IsIdempotentKernel.norm_convolve_sq (hx : Integrable x) (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) :
    ‖convolve w x 1‖ ^ 2 = (∫ y : G, ‖x y‖ ^ 2) / d * q := by sorry

theorem IsIdempotentKernel.integrable_inner_convolve (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    Integrable fun g : G ↦ ⟪u, convolve w x g⟫_ℂ := by sorry

theorem IsIdempotentKernel.integral_inner_convolve_mul (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) {u u' : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) (hu' : u' ∈ Submodule.span ℂ (Set.range w)) :
    ∫ g : G, ⟪u, convolve w x g⟫_ℂ * ⟪convolve w x g, u'⟫_ℂ =
      (‖convolve w x 1‖ ^ 2 / d : ℝ) * ⟪u, u'⟫_ℂ := by sorry

omit [CompleteSpace E] in

theorem enorm_sq_le_of_forall_mem_inner_sq_le {H : Submodule ℂ E} {V : E} {B : ℝ≥0∞}
    (hV : V ∈ closure (H : Set E)) (h_le : ∀ u ∈ H, ‖⟪u, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖u‖ₑ ^ 2) :
    ‖V‖ₑ ^ 2 ≤ B := by sorry

theorem IsIdempotentKernel.enorm_integral_convolve_sq_le (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) (hz : Integrable z) :
    ‖∫ g : G, z g • convolve w x g‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖convolve w x 1‖ ^ 2 / d) * ∫⁻ y : G, ‖z y‖ₑ ^ 2 := by sorry

end Orbit

omit [SFinite ν] [CompleteSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G] [BorelSpace G]
  [(volume : Measure G).IsHaarMeasure] [InnerProductSpace ℂ E] in

theorem IsBoundedMeasurable.memLp_two {f : G → E} (hf : IsBoundedMeasurable f)
    (h_int : Integrable f ν) : MemLp f 2 ν := by sorry

omit [IsTopologicalGroup G] [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [PolishSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure] in

theorem IsIdempotentKernel.apply_one_nonneg (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) :
    0 ≤ d := by sorry

theorem IsBoundedMeasurable.lintegral_sq_convolve_convolve_le
    (hν : orbitMeasure ρ volume = ν) (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    {d : ℝ} (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hF_conv : convolve F ψ = F)
    (hψ_bdd : IsBoundedMeasurable ψ) (hx_conv : convolve ψ x = x) (hz : Integrable z) :
    ∫⁻ y : G, ‖convolve (convolve F x) (fun a : G ↦ z a⁻¹) y‖ₑ ^ 2 ∂ν ≤
      ENNReal.ofReal ((∫ y : G, ‖x y‖ ^ 2) / d) *
        (ENNReal.ofReal d⁻¹ * ∫⁻ y : G, ‖F y‖ₑ ^ 2 ∂ν) * ∫⁻ y : G, ‖z y‖ₑ ^ 2 := by sorry

end New

end BesselSchurBound

namespace New.IsBesselFunction

open MeasureTheory RealPlace

variable {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}

lemma enorm_integral_besselS_mul (hW : IsBesselFunction rep W) {s : 𝔰.G₁} (hs : s ∈ besselS)
    (β : 𝔰.G₁ → ℂ) (g : 𝔰.G₁) {μ : Measure 𝔰.G₁} :
    ‖∫ y : 𝔰.G₁, β y • W (s * g * y) ∂μ‖ₑ = ‖∫ y : 𝔰.G₁, β y • W (g * y) ∂μ‖ₑ := by sorry

lemma enorm_besselS_mul (hW : IsBesselFunction rep W) {s : 𝔰.G₁} (hs : s ∈ besselS)
    (y : 𝔰.G₁) : ‖W (s * y)‖ₑ = ‖W y‖ₑ := by sorry

end New.IsBesselFunction
