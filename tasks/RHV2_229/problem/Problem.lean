import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.Uniformisation.HolomorphicFamilies

section LieExponential

open Filter Topology Submodule AddSubgroup tangentConeAt Ultrafilter

lemma New.hasStrictFDerivAt_chart_add {G V : Type*} [AddCommGroup G] [FinComplexSpace V] {φ : G → V}
    {ψ : V → G} (ψ_zero : ψ 0 = 0) (h_right : φ ∘ ψ =ᶠ[𝓝 0] id)
    (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) :
    HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) (ContinuousLinearMap.coprod 1 1)
      0 := by sorry

lemma New.exists_chart_nsmul_approx {G V : Type*} [AddCommGroup G] [FinComplexSpace V] {φ : G → V}
    {ψ : V → G} (h0 : φ 0 = 0) (ψ_zero : ψ 0 = 0) {C : Set G} (zero_mem : 0 ∈ C)
    (hC : ∀ x ∈ C, ψ (φ x) = x) (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (b : V) (n : ℕ),
      (1 + ε) * ‖(n : ℝ) • b‖ < r →
      ‖φ (n • ψ b) - (n : ℝ) • b‖ ≤ ε * ‖(n : ℝ) • b‖ ∧ n • ψ b ∈ C := by sorry

lemma New.isFullRankLattice_ker_of_isolated {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FinComplexSpace V] (e : V →+ G)
    (isolated : ∀ᶠ v : V in 𝓝[≠] 0, e v ≠ 0) (e_open : 𝓝 (0 : G) ≤ Filter.map e (𝓝 0)) :
    IsFullRankLattice e.ker.toIntSubmodule := by sorry

private lemma tendsto_norm_natCast_hyperfilter :
    Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by sorry

private def New.IsExpLimit {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [FinComplexSpace V]
    (ψ : V → G) (v : V) (x : G) : Prop :=
  ∃ b : ℕ → V, Tendsto (fun n : ℕ ↦ (n : ℝ) • b n) (hyperfilter ℕ) (𝓝 v) ∧
    Tendsto (fun n : ℕ ↦ n • ψ (b n)) (hyperfilter ℕ) (𝓝 x)

private lemma New.isExpLimit_add {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (ψ_zero : ψ 0 = 0) {C : Set G} (hC_inv : ∀ x ∈ C, ψ (φ x) = x)
    (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {v w : V} {x y : G} (hx : IsExpLimit ψ v x) (hy : IsExpLimit ψ w y) :
    IsExpLimit ψ (v + w) (x + y) := by sorry

private lemma New.eventually_norm_sub_le_of_isExpLimit {G V : Type*} [AddCommGroup G]
    [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (ψ_zero : ψ 0 = 0) {C : Set G} (zero_mem : (0 : G) ∈ C) (C_closed : IsClosed C)
    (hC_inv : ∀ x ∈ C, ψ (φ x) = x) (hC_cont : ∀ x ∈ C, ContinuousAt φ x)
    (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : V in 𝓝 0, ∀ {x : G}, IsExpLimit ψ v x → ψ (φ x) = x ∧ ‖φ x - v‖ ≤ ε * ‖v‖ := by sorry

private lemma New.analyticAt_chart_comp_of_hasFDerivAt {G V : Type*} [AddCommGroup G]
    [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) (e : V →+ G)
    (e_chart : ∀ᶠ v : V in 𝓝 0, ψ (φ (e v)) = e v)
    (e_deriv : HasFDerivAt (φ ∘ e) (ContinuousLinearMap.id ℂ V) 0) :
    AnalyticAt ℂ (φ ∘ e) 0 := by sorry

private lemma New.isExpLimit_fderiv_apply {G V P : Type*} [AddCommGroup G] [TopologicalSpace G]
    [FinComplexSpace V] [FinComplexSpace P] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (h_left : ∀ᶠ x : G in 𝓝 0, ψ (φ x) = x) (γ : P →+ G) (γ_cont : ContinuousAt γ 0)
    (γ_diff : DifferentiableAt ℂ (φ ∘ γ) 0) (z : P) :
    IsExpLimit ψ (fderiv ℂ (φ ∘ γ) 0 z) (γ z) := by sorry

lemma New.exists_lie_exponential {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FinComplexSpace V] {φ : G → V} {ψ : V → G}
    (h0 : φ 0 = 0) (h_left : ∀ᶠ x : G in 𝓝 0, ψ (φ x) = x)
    (hφ_cont : ∀ᶠ x : G in 𝓝 0, ContinuousAt φ x) (h_right : φ ∘ ψ =ᶠ[𝓝 0] id)
    (hψ : ContinuousAt ψ 0) (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) :
    ∃ e : V →+ G,

      IsFullRankLattice e.ker.toIntSubmodule ∧

      ψ ∘ φ ∘ e =ᶠ[𝓝 0] e ∧
      AnalyticAt ℂ (φ ∘ e) 0 ∧
      HasFDerivAt (φ ∘ e) (ContinuousLinearMap.id ℂ V) 0 ∧

      e.range.FiniteIndex ∧

      ∀ {P : Type*} [FinComplexSpace P] (γ : P →+ G), ContinuousAt γ 0 →
        DifferentiableAt ℂ (φ ∘ γ) 0 → ∃ F : P →L[ℂ] V, ∀ z : P, e (F z) = γ z := by sorry

end LieExponential

namespace New

open CategoryTheory AlgebraicGeometry Topology PointFn ProjSpace IsLocalRing Matrix Over Spec
  Function AnalyticAt TopologicalSpace ContinuousLinearMap.HasRightInverse ContinuousLinearEquiv
  MvPolynomial

attribute [local instance low] Fintype.ofFinite

variable {A : Over (Spec (CommRingCat.of ℂ))} {T : Type*} {ι : Type} {d : ℕ}
  {t₀ : T} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N : LineBundle A.left ι}

instance : TopologicalSpace (ComplexPoint A) :=
  .induced (fun x U f O ↦ IsRegularOn f U ∧ IsOpen O ∧ LandsIn x.1 U ∧ f _ x.1 ∈ O) inferInstance

lemma continuousAt_complexPoint_iff :
    ContinuousAt γ t₀ ↔ HasGermAt (fun g : T → ℂ ↦ ContinuousAt g t₀) (fun t : T ↦ (γ t).1) t₀ := by sorry

lemma exists_zero_set_chart {ι σ : Type} [Finite ι] [Finite σ] {d : ℕ} {F : (ι → ℂ) → σ → ℂ}
    {p₀ : ι → ℂ} (hF : ∀ p : ι → ℂ, AnalyticAt ℂ F p) (hF0 : F p₀ = 0)
    (h_onto : Function.Surjective (fderiv ℂ F p₀)) (h_dim : Nat.card ι - Nat.card σ = d) :
    ∃ (c : (ι → ℂ) → Fin d → ℂ) (g : (Fin d → ℂ) → ι → ℂ),
      (∀ p : ι → ℂ, AnalyticAt ℂ c p) ∧
      c p₀ = 0 ∧ AnalyticAt ℂ g 0 ∧
      (∀ᶠ z : Fin d → ℂ in 𝓝 0, F (g z) = 0 ∧ c (g z) = z) ∧
      ∀ᶠ p : ι → ℂ in 𝓝 p₀, F p = 0 → g (c p) = p := by sorry

private lemma ofSection_aeval_eq_eval {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    (e : U ≤ A.hom ⁻¹ᵁ V) {ι σ : Type} [Finite ι] [Finite σ]
    [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (h_alg : algebraMap Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) = (A.hom.appLE V U e).hom)
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (y : ComplexPoint A) (hy : LandsIn y.left U)
    (q : P.Ring) :
    PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) y.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) y.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q) := by sorry

private lemma surjective_fderiv_relations {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    {ι σ : Type} [Finite ι] [Finite σ] [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (x : ComplexPoint A) (hx : LandsIn x.left U)
    (h_eval : ∀ q : P.Ring, PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) x.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q)) :
    Function.Surjective (fderiv ℂ
      (fun (p : ι → ℂ) (j : σ) ↦ MvPolynomial.eval p
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom (P.relation j)))
      (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)) := by sorry

private lemma concreteCategory_hom_eq_hom {R S : CommRingCat} (f : R ⟶ S) :
    ConcreteCategory.hom f = f.hom := by sorry

private lemma exists_point_of_relations_eq_zero {V : (Spec (CommRingCat.of ℂ)).Opens}
    {U : A.left.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (e : U ≤ A.hom ⁻¹ᵁ V)
    {ι σ : Type} [Finite ι] [Finite σ] [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (h_alg : algebraMap Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) = (A.hom.appLE V U e).hom)
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (p : ι → ℂ)
    (hp : ∀ j : σ, MvPolynomial.eval p
      (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom (P.relation j)) = 0) :
    ∃ y : ComplexPoint A, LandsIn y.left U ∧
      (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) y.left) = p := by sorry

lemma exists_holomorphic_chart (hd : SmoothOfRelativeDimension d A.hom) (x : ComplexPoint A) :
    ∃ᵉ (φ : ComplexPoint A → Fin d → ℂ) (ψ : (Fin d → ℂ) → ComplexPoint A),
      φ x = 0 ∧

      (∀ᶠ y : ComplexPoint A in 𝓝 x, ψ (φ y) = y ∧ ContinuousAt φ y) ∧

      φ ∘ ψ =ᶠ[𝓝 0] id ∧

      HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0 ∧

      ∀ {P : Type} [FinComplexSpace P] {γ : P → ComplexPoint A} {w : P}, γ w = x →
        HolomorphicAt (fun z : P ↦ (γ z).1) w →
        AnalyticAt ℂ (φ ∘ γ) w ∧
        ∀ v : P, IsFirstOrderConst (fun z : P ↦ (γ z).1) w v → fderiv ℂ (φ ∘ γ) w v = 0 := by sorry

lemma LineBundle.IsProjEmbedding.compactSpace_complexPoint (hN : N.IsProjEmbedding A.hom) :
    CompactSpace (ComplexPoint A) := by sorry

private lemma isTopologicalAddGroup_complexPoint [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) : IsTopologicalAddGroup (ComplexPoint A) := by sorry

private lemma holomorphicAt_of_analyticAt_chart_comp [IsAbelianScheme A]
    {φ : ComplexPoint A → Fin d → ℂ} {ψ : (Fin d → ℂ) → ComplexPoint A} (hφ0 : φ 0 = 0)
    (hψ_hol : HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0)
    (e : (Fin d → ℂ) →+ ComplexPoint A) (he_an : AnalyticAt ℂ (φ ∘ e) 0)
    (he_near : ψ ∘ φ ∘ e =ᶠ[𝓝 0] e) :
    HolomorphicAt (fun z : Fin d → ℂ ↦ (e z).left) 0 := by sorry

lemma LineBundle.IsProjEmbedding.nonempty_uniformisation [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom) :
    Nonempty (Uniformisation A (Fin d → ℂ)) := by sorry

end New
