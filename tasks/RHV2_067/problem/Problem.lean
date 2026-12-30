import Lib.DiscreteSeries.Haar.CayleyChart

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology

variable {ι n n₁ n₂ : Type}

def joinCols (e : n₁ ⊕ n₂ ≃ n) : (Matrix ι n₁ ℂ × Matrix ι n₂ ℂ) ≃ₗ[ℝ] Matrix ι n ℂ where
  toFun p := (fromCols p.1 p.2).submatrix id e.symm
  invFun Y := (Y.submatrix id (e ∘ Sum.inl), Y.submatrix id (e ∘ Sum.inr))
  map_add' := by simp [← ext_iff, e.surjective.forall]
  map_smul' := by simp [← ext_iff, e.surjective.forall]
  left_inv := by simp [Function.LeftInverse, Prod.ext_iff, ← ext_iff]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse, ← ext_iff, e.surjective.forall]

@[fun_prop]
theorem continuous_joinCols [Fintype ι] [Fintype n₁] [Fintype n₂] (e : n₁ ⊕ n₂ ≃ n) :
    Continuous (joinCols (ι := ι) e) := by sorry

theorem measurePreserving_joinCols [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
    (e : n₁ ⊕ n₂ ≃ n) : MeasurePreserving (joinCols (ι := ι) e) := by sorry

theorem measurePreserving_fromRows {l m k : Type} [Fintype l] [Fintype m] [Fintype k] :
    MeasurePreserving fun p : Matrix l k ℂ × Matrix m k ℂ ↦ fromRows p.1 p.2 := by sorry

theorem mul_joinCols {l : Type} [Fintype ι] (e : n₁ ⊕ n₂ ≃ n) (A : Matrix l ι ℂ)
    (x : Matrix ι n₁ ℂ) (y : Matrix ι n₂ ℂ) :
    A * joinCols e (x, y) = joinCols e (A * x, A * y) := by sorry

def toCol (κ R : Type) [TopologicalSpace R] : (κ → R) ≃ₜ Matrix κ Unit R :=
  .piCongrRight fun _ ↦ (Homeomorph.funUnique Unit R).symm

@[simp]
theorem toCol_apply {κ R : Type} [TopologicalSpace R] (v : κ → R) (i : κ) (u : Unit) :
    toCol κ R v i u = v i := by sorry

theorem measurePreserving_toCol (κ R : Type) [Fintype κ] [TopologicalSpace R] [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] : MeasurePreserving (toCol κ R) := by sorry

def toCorner (κ : Type) : ((κ → ℂ) × ℝ) ≃ₜ Matrix κ Unit ℂ × Matrix Unit Unit ℝ :=
  (toCol κ ℂ).prodCongr ((Homeomorph.funUnique Unit ℝ).symm.trans (toCol Unit ℝ))

theorem toCorner_apply {κ : Type} (v : κ → ℂ) (r : ℝ) :
    toCorner κ (v, r) = (toCol κ ℂ v, toCol Unit ℝ fun _ : Unit ↦ r) := by sorry

theorem measurePreserving_toCorner [Fintype n] : MeasurePreserving (toCorner n) := by sorry

def joinCol (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) : Matrix ι n ℂ :=
  joinCols e (p.1, toCol ι ℂ p.2)

@[simp]
theorem joinCol_inl (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) (i : ι) (a : n₁) :
    joinCol e p i (e (.inl a)) = p.1 i a := by sorry

@[simp]
theorem joinCol_inr (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) (i : ι) :
    joinCol e p i (e (.inr ())) = p.2 i := by sorry

@[fun_prop]
theorem continuous_joinCol [Fintype ι] [Fintype n₁] (e : n₁ ⊕ Unit ≃ n) :
    Continuous (joinCol (ι := ι) e) := by sorry

theorem measurePreserving_joinCol [Fintype ι] [Fintype n] [Fintype n₁] (e : n₁ ⊕ Unit ≃ n) :
    MeasurePreserving (joinCol (ι := ι) e) := by sorry

theorem mul_toCol {l : Type} [Fintype ι] (A : Matrix l ι ℂ) (v : ι → ℂ) :
    A * toCol ι ℂ v = toCol l ℂ (A *ᵥ v) := by sorry

theorem mul_joinCol {l : Type} [Fintype ι] (e : n₁ ⊕ Unit ≃ n) (A : Matrix l ι ℂ)
    (Y : Matrix ι n₁ ℂ) (v : ι → ℂ) : A * joinCol e (Y, v) = joinCol e (A * Y, A *ᵥ v) := by sorry

theorem toCorner_symm_apply {κ : Type} (B : Matrix κ Unit ℂ) (D : Matrix Unit Unit ℝ) :
    (toCorner κ).symm (B, D) = (fun a : κ ↦ B a (), D () ()) := by sorry

theorem volume_eq_dirac_of_isEmpty [Fintype ι] [Fintype n] {R : Type} [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] [IsEmpty n] (Y : Matrix ι n R) : volume = dirac Y := by sorry

theorem measurePreserving_conjTranspose [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n] :
    MeasurePreserving fun b : Matrix ι n ℂ ↦ bᴴ := by sorry

section Hermitian

variable [Fintype ι] [DecidableEq n]

@[fun_prop]
theorem _root_.Measurable.matrix_mul [Fintype n] {X : Type} [MeasurableSpace X] [Fintype n₁]
    {A : X → Matrix ι n₁ ℂ} {B : X → Matrix n₁ n ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x : X ↦ A x * B x := by sorry

@[fun_prop]
theorem measurable_matrix_det [Fintype n] : Measurable fun Z : Matrix n n ℂ ↦ Z.det := by sorry

@[fun_prop]
theorem measurable_matrix_inv [Fintype n] : Measurable fun Z : Matrix n n ℂ ↦ Z⁻¹ := by sorry

theorem lintegral_eq_abs_det_mul_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {T : V →ₗ[ℝ] V} (hT : T.det ≠ 0) {K : V → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ y : V, K y ∂μ = ENNReal.ofReal |T.det| * ∫⁻ y : V, K (T y) ∂μ := by sorry

theorem lintegral_eq_det_mul_comp_mul_mul [Fintype n]
    [DecidableEq ι] {P : Matrix ι ι ℂ} {Q : Matrix n n ℂ}
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) {K : Matrix ι n ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ y : Matrix ι n ℂ, K y =
      ‖P.det‖ₑ ^ (2 * card n) * ‖Q.det‖ₑ ^ (2 * card ι) * ∫⁻ y : Matrix ι n ℂ, K (P * y * Q) := by sorry

def hermOfReal (t : Matrix n n ℝ) : Matrix n n ℂ := -I • skewOfReal t

def gramCoords (J : Matrix ι ι ℂ) (Y : Matrix ι n ℂ) : Matrix n n ℝ :=
  skewCoords (I • (Yᴴ * J * Y))

@[simp]
theorem conjTranspose_hermOfReal (t : Matrix n n ℝ) : (hermOfReal t)ᴴ = hermOfReal t := by sorry

@[simp]
theorem skewCoords_I_smul_hermOfReal (t : Matrix n n ℝ) : skewCoords (I • hermOfReal t) = t := by sorry

theorem hermOfReal_gramCoords {J : Matrix ι ι ℂ} (hJ : J.IsHermitian) (Y : Matrix ι n ℂ) :
    hermOfReal (gramCoords J Y) = Yᴴ * J * Y := by sorry

@[fun_prop]
theorem continuous_gramCoords [Fintype n] (J : Matrix ι ι ℂ) :
    Continuous (gramCoords J : Matrix ι n ℂ → Matrix n n ℝ) := by sorry

@[fun_prop]
theorem continuous_hermOfReal [Fintype n] : Continuous (hermOfReal : Matrix n n ℝ → Matrix n n ℂ) := by sorry

theorem lintegral_eq_det_mul_comp_congruence [Fintype n] {C : Matrix n n ℂ} (hC : C.det ≠ 0)
    {G : Matrix n n ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t : Matrix n n ℝ, G (hermOfReal t) =
      ‖C.det‖ₑ ^ (2 * card n) * ∫⁻ t : Matrix n n ℝ, G (Cᴴ * hermOfReal t * C) := by sorry

theorem hasFDerivAt_gramCoords {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DecidableEq ι] (J : Matrix ι ι ℂ) {σ : V → Matrix ι ι ℂ} {σ' : V →L[ℝ] Matrix ι ι ℂ} {t : V}
    (hσ : HasFDerivAt σ σ' t) : ∃ D : V →L[ℝ] Matrix ι ι ℝ,
      HasFDerivAt (fun x : V ↦ gramCoords J (σ x)) D t ∧
      ∀ v : V, D v = skewCoords (I • ((σ t)ᴴ * J * σ' v + (σ' v)ᴴ * J * σ t)) := by sorry

theorem contDiff_gramCoords [DecidableEq ι] (J : Matrix ι ι ℂ) :
    ContDiff ℝ 1 (gramCoords J : Matrix ι ι ℂ → Matrix ι ι ℝ) := by sorry

def skewAddHerm : (Matrix n n ℝ × Matrix n n ℝ) ≃ₗ[ℝ] Matrix n n ℂ where
  toFun p := skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1
  invFun Z := (skewCoords (I • (Z + Zᴴ)), skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ)))
  map_add' p q := by simp [hermOfReal, smul_add, add_add_add_comm]
  map_smul' c p := by simp [hermOfReal, smul_comm c]
  left_inv p := by
    have hZ : (skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1)ᴴ =
        -skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1 := by simp [conjTranspose_smul]
    refine Prod.ext ((congrArg skewCoords ?_).trans (skewCoords_I_smul_hermOfReal p.1))
      ((congrArg skewCoords ?_).trans (skewCoords_skewOfReal p.2))
    all_goals
      rw [hZ]
      module
  right_inv Z := by
    have h_herm : (I • (Z + Zᴴ))ᴴ = -(I • (Z + Zᴴ)) := by simp [conjTranspose_smul, add_comm]
    have h_skew : ((2⁻¹ : ℂ) • (Z - Zᴴ))ᴴ = -((2⁻¹ : ℂ) • (Z - Zᴴ)) := by
      simp [conjTranspose_smul, ← smul_neg]
    change skewOfReal (skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ))) +
      (2⁻¹ : ℂ) • hermOfReal (skewCoords (I • (Z + Zᴴ))) = Z
    simp only [hermOfReal, skewOfReal_skewCoords h_herm, skewOfReal_skewCoords h_skew,
      smul_smul (-I), neg_mul, I_mul_I, neg_neg, one_smul]
    module

theorem skewAddHerm_apply (t s : Matrix n n ℝ) :
    skewAddHerm (t, s) = skewOfReal s + (2⁻¹ : ℂ) • hermOfReal t := by sorry

theorem skewAddHerm_symm_apply (Z : Matrix n n ℂ) :
    skewAddHerm.symm Z = (skewCoords (I • (Z + Zᴴ)), skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ))) := by sorry

omit [DecidableEq n] in

theorem exists_linearMap_scale_entries [Fintype n] (c : n → n → ℝ) :
    ∃ T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ,
      (∀ (y : Matrix n n ℝ) (a b : n), T y a b = c a b * y a b) ∧
      T.det = ∏ a : n, ∏ b : n, c a b := by sorry

theorem norm_sq_skewAddHerm_of_scale {t s t' s' : Matrix n n ℝ}
    (ht : ∀ a b : n, t' a b = 2 / (if a = b then 1 else √2) * t a b)
    (hs : ∀ a b : n, s' a b = 1 / (if a = b then 1 else √2) * s a b) (a b : n) :
    ‖skewAddHerm (t', s') a b‖ ^ 2 = ((t a b + t b a + s a b - s b a) ^ 2 +
      (s a b + s b a + t b a - t a b) ^ 2) / 4 := by sorry

variable [Fintype n]

theorem lintegral_eq_comp_skewAddHerm {K : Matrix n n ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Z : Matrix n n ℂ, K Z =
      (2 ^ card n)⁻¹ * ∫⁻ p : Matrix n n ℝ × Matrix n n ℝ, K (skewAddHerm p) := by sorry

theorem lintegral_eq_skewOfReal_add_hermOfReal {K : Matrix n n ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Z : Matrix n n ℂ, K Z =
      (2 ^ card n)⁻¹ * ∫⁻ t : Matrix n n ℝ, ∫⁻ s : Matrix n n ℝ,
        K (skewOfReal s + (2⁻¹ : ℂ) • hermOfReal t) := by sorry

theorem exists_measurePreserving_hermBlocks [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    [DecidableEq n₂] (e : n₁ ⊕ n₂ ≃ n) :
    ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ,
      MeasurePreserving φ ∧
      ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
        t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by sorry

end Hermitian

theorem exists_measurePreserving_hermCorner [Fintype n] [Fintype n₁] [DecidableEq n]
    [DecidableEq n₁] (e : n₁ ⊕ Unit ≃ n) :
    ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × (n₁ → ℂ) × ℝ,
      MeasurePreserving φ ∧
      ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        fun a : n₁ ↦ hermOfReal t (e (.inl a)) (e (.inr ())), t (e (.inr ())) (e (.inr ()))) := by sorry

end New

end
