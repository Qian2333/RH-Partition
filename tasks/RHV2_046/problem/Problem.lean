import Lib.General.LinearAlgebra.HermitianMatrices
import Lib.General.Measure.HaarNormalisation

noncomputable section

namespace New

section SkewCoordinates

open Matrix LinearMap Algebra Fintype IsHermitianInvolution Topology

variable {n : Type _} [Fintype n] [DecidableEq n] {J x : Matrix n n ℂ} [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

theorem det_mulLeft_mulRight_real {m : Type _} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ)
    (Q : Matrix n n ℂ) :
    (mulRightLinearMap m ℝ Q ∘ₗ mulLeftLinearMap n ℝ P).det =
      ‖det P‖ ^ (2 * card n) * ‖(det Q : ℂ)‖ ^ (2 * card m) := by sorry

theorem exists_U_coe_eq (h_form : xᴴ * J * x = J) : ∃ g : U J, g = x := by sorry

lemma isClosedEmbedding_U : IsClosedEmbedding fun g : U J ↦ (g : Matrix n n ℂ) := by sorry

theorem continuous_U_iff_matrix {X : Type*} [TopologicalSpace X] {f : X → U J} :
    Continuous f ↔ Continuous fun x : X ↦ (f x : Matrix n n ℂ) := by sorry

section

omit [Fintype n]

@[simp]
theorem skewCoords_skewOfReal : skewCoords (skewOfReal y) = y := by sorry

@[simp]
theorem conjTranspose_skewOfReal : (skewOfReal y)ᴴ = -skewOfReal y := by sorry

@[simp]
lemma skewOfReal_skewCoords (hx : xᴴ = -x) : skewOfReal (skewCoords x) = x := by sorry

end

end SkewCoordinates

section LogDerivative

open Matrix MeasureTheory Module Real Complex LinearMap Fintype Norms.L2Operator
  IsHermitianInvolution

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {V W : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Φ : V → U J) (p : V)

abbrev DifferentiableAtU : Prop := DifferentiableAt ℝ (fun x : V ↦ (Φ x : Matrix n n ℂ)) p

noncomputable def logDerivU : V →ₗ[ℝ] Matrix n n ℂ :=
  mulLeft ℝ ((Φ p : Matrix n n ℂ)ᴴ * J) ∘ₗ
    (fderiv ℝ (fun x : V ↦ (Φ x : Matrix n n ℂ)) p).toLinearMap

variable {Φ p} [IsHermitianInvolution J] [FiniteDimensional ℝ W]

theorem conjTranspose_logDerivU (h_diff : DifferentiableAtU Φ p) (v : V) :
    (logDerivU Φ p v)ᴴ = -logDerivU Φ p v := by sorry

theorem abs_det_skew_congruence (e : Matrix n n ℝ ≃ₗ[ℝ] V) (C : Matrix n n ℂ)
    (L : V →ₗ[ℝ] Matrix n n ℝ) :
    |(e.toLinearMap ∘ₗ skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal (n := n) ∘ₗ L).det| =
      ‖C.det‖ ^ (2 * card n) * |(e.toLinearMap ∘ₗ L).det| := by sorry

theorem Haar.det_eq_mul_of_fst_eq_of_snd_eq [FiniteDimensional ℝ V]
    {T : End ℝ (V × W)} (A : End ℝ V) (B : End ℝ W)
    (hA : ∀ v : V × W, (T v).1 = A v.1) (hB : ∀ w : W, (T (0, w)).2 = B w) :
    T.det = A.det * B.det := by sorry

variable [FiniteDimensional ℝ V]

variable [MeasureSpace V] [BorelSpace V] [(volume (α := V)).IsAddHaarMeasure] [MeasureSpace W]
  [BorelSpace W] [(volume (α := W)).IsAddHaarMeasure]
  {a b : ℝ} {q : V → ℝ} {q' : W → ℝ} [h_gauss : HasGaussianIntegral (V := V) a q]

instance : (volume (α := V × W)).IsAddHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["V", "W", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.17", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.26", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.29", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.43", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.55", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.58", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.61", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.67", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.70", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.2088729416._hygCtx._hyg.73"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance {m : Type} [Fintype m] :
    HasGaussianIntegral (V := Matrix m n V) (a * card n * card m) fun x : Matrix m n V ↦
      ∑ i : m, ∑ j : n, q (x i j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.3", "V", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.17", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.20", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.49", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.55", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.61", "a", "q", "h_gauss", "m", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1467238390._hygCtx._hyg.100"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def circleScalar (t : ℝ) : U J :=
  U.of isUnit (Complex.exp (t * I) • 1) (by simp [smul_smul, mul_conj'])

include h_gauss

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  [(volume (α := V)).IsAddHaarMeasure] in

theorem lintegral_gaussian_eq_one : ∫⁻ x : V, ‖rexp (-π * q x)‖ₑ = 1 := by sorry

theorem HasGaussianIntegral.measurePreserving (e : V ≃ₗ[ℝ] W)
    [h_gauss' : HasGaussianIntegral b q'] (he : ∀ x : V, q' (e x) = q x) :
    MeasurePreserving e := by sorry

theorem HasGaussianIntegral.exists_measurePreserving_equiv (f : Matrix n n ℝ →ₗ[ℝ] V)
    (hf : ∀ y : Matrix n n ℝ, q (f y) = ∑ i : n, ∑ j : n, y i j ^ 2)
    (h_rank : finrank ℝ (Matrix n n ℝ) = finrank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] Matrix n n ℝ, MeasurePreserving e ∧ ⇑e.symm = f := by sorry

end LogDerivative

section CompactDualMeasure

open Matrix MeasureTheory Measure Set IsHermitianInvolution Norms.L2Operator ComplexOrder Fintype
  Haar

section

variable {n : Type} [Fintype n] [DecidableEq n] (J J' : Matrix n n ℂ) [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

def cayleyDenom : Matrix n n ℂ := 1 - (2⁻¹ : ℂ) • (J⁻¹ * skewOfReal y)

theorem gram_two_smul_inv_cayleyDenom_sub_one :
    ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1)ᴴ * J * ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1) = J := by sorry

attribute [local simp] cayleyDenom in

@[simps! -isSimp coe_val]
def cayleyChart : U J :=
  U.of IsHermitianInvolution.isUnit ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1)
    (by simpa using gram_two_smul_inv_cayleyDenom_sub_one J y)

abbrev cayleyDensity : ℝ := ((‖J.det‖ * ‖(cayleyDenom J y).det‖ ^ 2) ^ card n)⁻¹

@[simp]
abbrev sphereDensity (k : ℕ) (r : ℝ) : ℝ := 2 * Real.pi ^ k / (k - 1).factorial * r ^ (k - 1)

def volU (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, sphereDensity (i + 1) 1

def haarU : Measure (U J) :=
  Measure.map ({y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J))
    ((volume.withDensity fun y ↦ ENNReal.ofReal (cayleyDensity J y / volU (card n))).comap (↑))

instance measureSpaceU : MeasureSpace (U J) := ⟨haarU J⟩

@[simp]
lemma volU_pos (j : ℕ) : 0 < volU j := by sorry

@[simp]
lemma det_cayleyDenom_one_ne_zero : (cayleyDenom 1 y).det ≠ 0 := by sorry

section

variable {J J' y} [IsHermitianInvolution J']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[fun_prop]
theorem measurable_cayleyChart : Measurable (cayleyChart J) := by sorry

omit [IsHermitianInvolution J] in
@[fun_prop]
theorem continuous_cayleyDenom : Continuous (cayleyDenom J) := by sorry

omit [IsHermitianInvolution J] in

theorem measurableSet_det_cayleyDenom_ne_zero :
    MeasurableSet {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0} := by sorry

theorem logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y ∧
    ∀ v : Matrix n n ℝ, logDerivU (cayleyChart J) y v =
      (cayleyDenom J y)⁻¹ᴴ * skewOfReal v * (cayleyDenom J y)⁻¹ := by sorry

def cayleyChartInv (g : U J) : Matrix n n ℝ :=
  skewCoords ((2 : ℂ) • (J * (1 - (2 : ℂ) • ((g : Matrix n n ℂ) + 1)⁻¹)))

theorem cayleyChart_injOn :
    {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.InjOn (cayleyChart J) := by sorry

theorem cayleyChart_cayleyChartInv (g : U J) (h_unit : IsUnit ((g : Matrix n n ℂ) + 1)) :
    (cayleyDenom J (cayleyChartInv g)).det ≠ 0 ∧ cayleyChart J (cayleyChartInv g) = g := by sorry

theorem measurableEmbedding_cayleyChart :
    MeasurableEmbedding
      ({y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J)) := by sorry

theorem lintegral_eq_cayleyChart (f : U J → ENNReal) :
    lintegral volume f =
      ∫⁻ y : Matrix n n ℝ in {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0},
        ENNReal.ofReal (cayleyDensity J y / volU (card n)) * f (cayleyChart J y) := by sorry

theorem cayleyChart_jacobian (a b : GL n ℂ) (ε : ℝˣ)
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (e : V ≃ₗ[ℝ] Matrix n n ℝ)
    {y : V → Matrix n n ℝ} {p : V} {L : V →L[ℝ] Matrix n n ℝ} (hy : HasFDerivAt y L p)
    {Φ : V → U J'} (h_det : (cayleyDenom J (y p)).det ≠ 0)
    (h_near : ∀ᶠ q : V in nhds p, (Φ q : Matrix n n ℂ) = a * cayleyChart J (y q) * b) :
    DifferentiableAtU Φ p ∧
      |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| =
        |(e.symm ∘ₗ L.toLinearMap).det| * cayleyDensity J (y p) := by sorry

theorem differentiableAtU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y := by sorry

theorem abs_det_skewCoords_comp_logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J y := by sorry

theorem abs_det_logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y ∧
    |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J y := by sorry

omit [IsHermitianInvolution J] in

theorem differentiableAt_cayleyChartInv_mul {Φ : V → U J} {p : V} (hΦ : DifferentiableAtU Φ p)
    (c : U J) (h_unit : IsUnit ((c : Matrix n n ℂ) * (Φ p : Matrix n n ℂ) + 1)) :
    DifferentiableAt ℝ (fun q : V ↦ cayleyChartInv (c * Φ q)) p := by sorry

theorem ae_isUnit_circleScalar_mul_add_one (x : Matrix n n ℂ) :
    ∀ᵐ t : ℝ, IsUnit (((circleScalar t : U J) : Matrix n n ℂ) * x + 1) := by sorry

theorem Haar.lintegral_chart_rotate_le [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(volume (α := V)).IsAddHaarMeasure] (e : V ≃ₗ[ℝ] Matrix n n ℝ) (he : MeasurePreserving e)
    {A : Set V} {Φ : V → U J} (hA : MeasurableSet A) (hΦ_inj : A.InjOn Φ)
    (hΦ_diff : ∀ p ∈ A, DifferentiableAtU Φ p) {w : V → ℝ}
    (hw : ∀ p ∈ A, |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| = w p) :
    ∀ᵐ t : ℝ, ∀ f : U J → ENNReal,
      ∫⁻ p : V in A, ENNReal.ofReal (w p / volU (card n)) * f (circleScalar t * Φ p) ≤
        lintegral volume f := by sorry

theorem lintegral_comp_le_haarU (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (hφ : ∀ g : U J, (φ g : GL n ℂ) = a * g * b)
    (f : U J' → ENNReal) :
    ∫⁻ g : U J, f (φ g) ≤ ∫⁻ g : U J', f g := by sorry

theorem measurePreserving_haarU (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (hφ : ∀ g : U J, (φ g : GL n ℂ) = a * g * b) :
    MeasurePreserving φ := by sorry

end

instance : (volume (α := U J)).IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1322212813._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1322212813._hygCtx._hyg.6", "J", "inst._@.Lib.DiscreteSeries.Haar.CayleyChart.1322212813._hygCtx._hyg.21"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

end CompactDualMeasure

end New

end
