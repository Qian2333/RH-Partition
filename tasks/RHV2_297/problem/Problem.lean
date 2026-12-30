import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.LinearAlgebra.PolarDecomposition

section ExpSurjective

open Matrix Complex Norms.L2Operator spectrum

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

theorem New.exists_expU_eq_maxCompactU (k : maxCompactU ε) :
    ∃ X : unitaryLie (signMatrix ε),
      expU X = (k : USign ε) ∧ (X : Matrix n n ℂ) ∈ blockDiagAlg ε := by sorry

theorem New.exists_eq_expU_mul_expU (g : USign ε) :
    ∃ X Y : unitaryLie (signMatrix ε), g = expU X * expU Y := by sorry

end ExpSurjective

namespace New

open Matrix Finset Complex Topology Circle Filter DiscreteSeries MeasureTheory Metric
  ComplexConjugate Norms.L2Operator ContinuousLinearMap U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

@[simp]
noncomputable abbrev lowerMask : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε i = ε j

noncomputable def lowerLiePart (c : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (signMatrix ε) (signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • entryMask Eq).restrictScalars ℝ

lemma lowerLiePart_mem_unitaryLie (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ unitaryLie (signMatrix ε) := by sorry

theorem exists_borel_chart (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) {E : Matrix n n ℂ → Matrix n n ℂ}
    (E_deriv : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0)
    (E_zero : E 0 = 1) (hL_mem : ∀ Z : Matrix n n ℂ, E (L Z) ∈ blockDiagAlg ε)
    (hL_lower : ∀ Z : Matrix n n ℂ, lowerMask ε o (L Z) = lowerMask ε o Z) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      (HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0) ∧
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε →
        letI a : Matrix n n ℂ := E (L (ψ y))
        letI b : Matrix n n ℂ := 1 + (1 - L) (ψ y)
        IsBorelMatrix o b ∧ (a ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε) ∧ y = a * b := by sorry

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem hasFDerivAt_of_rays [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → X)
    (D : E → E →L[ℂ] X) (hD_cont : Continuous D)
    (h_ray : ∀ (Y : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f (s • Y)) (D (t • Y) Y) t) :
    HasFDerivAt f (D 0) 0 := by sorry

@[fun_prop]
theorem DiscreteSeries.continuous_weightMinors {X : Type*} {w : n → ℤ} [TopologicalSpace X]
    {f : X → Matrix n n ℂ} (hf : Continuous f) (h_det : ∀ a : X, (f a).det ≠ 0) :
    Continuous fun a : X ↦ weightMinors w (f a) := by sorry

@[simp]
theorem kTypeNormSq_pos (w : HCParam ε) : 0 < w.kTypeNormSq := by sorry

@[simp]
theorem isBorelMatrix_diagonal (s : Circle) :
    IsBorelMatrix o (diagonal fun i : n ↦ (s : ℂ) ^ o i) := by sorry

theorem exists_analytic_path (hε : ε' = 1 ∨ ε' = ε) (g : USign ε)
    (hg : (g : Matrix n n ℂ) ∈ blockDiagAlg ε') :
    ∃ c : ℝ → USign ε,
      c 0 = 1 ∧
      c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg ε' := by sorry

theorem IsHolOfWeight.continuous {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) : Continuous F := by sorry

theorem IsHolOfWeight.apply_mul_diagTorus {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) (t : n → Circle) :
    F (h * fun _ : Φ ↦ diagTorus ε t) = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by sorry

theorem isHolOfWeight_weightMinors {u : Φ → n → ℤ} (ho : o.Injective) (a : Matrix n n ℂ)
    (hu : ∀ τ : Φ, IsKDominant ε' o (u τ)) (ha_det : a.det ≠ 0) :
    IsHolOfWeight ε o u (fun g : Φ → USign ε ↦ ∏ τ : Φ, weightMinors (u τ) (a * g τ)) ε' := by sorry

theorem IsBorelMatrix.exists_eq_diagonal_exp (ho : o.Injective) {t : USign ε}
    (ht : IsBorelMatrix o t) :
    ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) := by sorry

theorem HCParam.IsKHighest.apply_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ)
    (hY_block : Y ∈ blockDiagAlg ε') (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : n, u a * Y a a) • x := by sorry

theorem HCParam.IsKHighest.coef_mul_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (h t : USign ε) (ht : IsBorelMatrix o t) :
    c (h * t) x = diagChar u t • c h x := by sorry

theorem HCParam.IsKHighest.diagChar_smul_coeffMap_eq (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) {h h' : USign ε} {b b' : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (h_eq : (h' : Matrix n n ℂ) * b' = h * b) :
    diagChar u b' • c h' x = diagChar u b • c h x := by sorry

variable [CompleteSpace X]

lemma exp_lowerLiePart_zero_mem_blockDiagAlg (Z : Matrix n n ℂ) :
    NormedSpace.exp (lowerLiePart ε ε' o 0 Z) ∈ blockDiagAlg ε' := by sorry

lemma HCParam.IsKHighest.apply_lowerLiePart_zero (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ) :
    ρ (lowerLiePart ε ε' o 0 Y) x = ρ (lowerMask ε' o Y) x := by sorry

lemma lowerMask_lowerLiePart_zero (Z : Matrix n n ℂ) :
    lowerMask ε' o (lowerLiePart ε ε' o 0 Z) = lowerMask ε' o Z := by sorry

theorem HCParam.IsKHighest.differentiableAt_coeffMap_expU (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (hc_cont : ∀ y : M, Continuous fun h : USign ε ↦ c h y) (h : USign ε) :
    DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦
      c (h * expU ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩) x) 0 := by sorry

theorem HCParam.IsKHighest.isHolOfWeight_coeffMap (ho : o.Injective) {ρ : Φ → GlModule n M}
    {u : Φ → n → ℤ} {x : Φ → M} {c : Φ → USign ε → M →ₗ[ℂ] X}
    (hx : ∀ τ : Φ, (toHCParam ε' (-o)).IsKHighest (ρ τ) (u τ) (x τ))
    (hc : ∀ τ : Φ, (ρ τ).IsCoeffMap (c τ)) (ℓ : ContinuousMultilinearMap ℂ (fun _ : Φ ↦ X) ℂ)
    (hc_cont : ∀ (τ : Φ) (y : M), Continuous fun h : USign ε ↦ c τ h y) :
    IsHolOfWeight ε o u (fun h : Φ → USign ε ↦ ℓ fun τ : Φ ↦ c τ (h τ) (x τ)) ε' := by sorry

variable (ε o) in

structure IsCircleFactorization (w : n → ℤ) (x : Matrix n n ℂ) (A : ℂ → Matrix n n ℂ)
    (b : Matrix n n ℂ) : Prop where

  mem_blockDiagAlg : b ∈ blockDiagAlg ε

  isBorelMatrix : IsBorelMatrix o b

  analyticAt : ∀ s : ℂ, AnalyticAt ℂ A s

  apply_zero : A 0 = 1

  weightMinors_eq : weightMinors w x = diagChar w b

  diagonal_mul_eq : ∀ s : Circle,
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x = A s * (diagonal (fun i : n ↦ (s : ℂ) ^ o i) * b)

lemma diagonal_mul_one_add_lowerMask (s : Circle) (Z : Matrix n n ℂ) :
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * (1 + lowerMask ε o Z) =
      (1 + of fun i j : n ↦ (s : ℂ) ^ (o i - o j).toNat * lowerMask ε o Z i j) *
        diagonal fun i : n ↦ (s : ℂ) ^ o i := by sorry

lemma isBorelMatrix_one_add_lowerMask (ho : o.Injective) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (1 + lowerMask ε o Z) := by sorry

lemma eventually_exists_isCircleFactorization (ho : o.Injective) {w : n → ℤ}
    {P : Set (Matrix n n ℂ)} (hw : IsKDominant ε o w) (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ blockDiagAlg ε →
      ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
        IsCircleFactorization ε o w x A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ P := by sorry

theorem circle_mean_of_isCircleFactorization (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (hF' : ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ), (∀ τ : Φ, IsBorelMatrix o (b τ)) →
      (∀ τ : Φ, (h τ : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
      F' (fun τ : Φ ↦ h τ * b τ) = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h)
    {g : Φ → USign ε} (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    {A : Φ → ℂ → Matrix n n ℂ} {b : Φ → Matrix n n ℂ}
    (h_factor : ∀ τ : Φ, IsCircleFactorization ε' o (u τ) (g τ) (A τ) (b τ))
    (hA : ∀ s ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F' fun τ : Φ ↦ A τ s)
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by sorry

theorem IsHolOfWeight.circle_mean_weightMinors (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {g : Φ → USign ε} (hF : IsHolOfWeight ε o u F ε')
    (hε : ε' = 1 ∨ ε' = ε) (hu : ∀ τ : Φ, IsKDominant ε' o (u τ))
    (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by sorry

theorem IsHolOfWeight.integral_mul_conj_weightMinors {F : (Unit → USign ε) → ℂ} (ho : o.Injective)
    {w : HCParam ε} (hw : IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε)
    (F_cont : Continuous F) :
    ∫ k : maxCompactU ε, F (fun _ : Unit ↦ k) * conj (weightMinors w k) ∂haarK ε =
      w.kTypeNormSq * F 1 := by sorry

end New
