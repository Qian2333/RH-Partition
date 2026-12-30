import Lib.DiscreteSeries.FlenstedJensen.FlagDensities

namespace New

open Matrix MeasureTheory Finset ComplexConjugate ComplexOrder DiscreteSeries Norms.L2Operator
  ContinuousMap

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

omit [DecidableEq n] in

theorem twoRho_lt_twoRho {l : n → ℤ} {a b : n} (hab : l a < l b) : twoRho l ⊤ a < twoRho l ⊤ b := by sorry

@[fun_prop]
theorem DiscreteSeries.analyticAt_matrix_inv {s : Matrix n n ℂ} (hs : s.det ≠ 0) :
    AnalyticAt ℂ (·⁻¹) s := by sorry

theorem fderiv_eq_of_borel_equivariant (ε : n → ℤˣ) {s v : Matrix n n ℂ} {f : Matrix n n ℂ → ℂ}
    {o w : n → ℤ} {D : Matrix n n ℂ →L[ℂ] ℂ} {i j : n} (hf : HasFDerivAt f D s) (h_le : o j ≤ o i)
    (h_sign : ε i = ε j) (c : Matrix n n ℂ → Matrix n n ℂ)
    (h_equivariant : ∀ᶠ x : Matrix n n ℂ in nhds s, ∀ b ∈ blockDiagAlg ε,
      IsBorelMatrix (-o) b → x = c b → f x = diagChar w b * f s)
    (h_direction : ∀ t : ℂ, s + t • v = c (1 + t • single i j 1)) :
    D v = (if i = j then (w i : ℂ) else 0) * f s := by sorry

theorem isAnalyticFamily_flenstedJensen (l : HCParam ε) {g : Matrix n n ℂ}
    {a : Matrix n n ℂ → Matrix n n ℂ} (ha : AnalyticAt ℂ a g)
    (h_acc : ((a g)⁻¹ * g).IsAccretive) :
    IsAnalyticFamily
      (fun (x : Matrix n n ℂ) (k : maxCompactU ε) ↦
        weightMinors l.lowestKType (a x * k) * conj (weightMinors l.lowestKType k) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * ((a x)⁻¹ * x) * k))
      g := by sorry

theorem HCParam.analyticAt_dsCoeff (g : USign ε) : AnalyticAt ℂ l.dsCoeff g := by sorry

grind_pattern twoRho_lt_twoRho => paramAddRho l a, paramAddRho l b

section

omit [DecidableEq n]

theorem HCParam.HasGap.paramAddRho_lt_iff {h : ℕ} (hl : l.HasGap h) {i j : n} :
    paramAddRho l i < paramAddRho l j ↔ l i < l j := by sorry

theorem HCParam.HasGap.isKDominant_neg_paramAddRho {h : ℕ} (hl : l.HasGap h) :
    IsKDominant 1 l (-paramAddRho l) := by sorry

theorem HCParam.HasGap.isKDominant_lowestKType {h : ℕ} (hl : l.HasGap h) :
    IsKDominant ε (-l) l.lowestKType := by sorry

end

noncomputable def HCParam.splittingIntegrand (l : HCParam ε) (g p r y : Matrix n n ℂ) : ℂ :=
  weightMinors l.lowestKType (p * y) * weightMinors l.lowestKType (yᴴ * r) /
    weightMinors (paramAddRho l) (yᴴ * (r * g⁻¹ * p) * y)

noncomputable def HCParam.splittingIntegral (l : HCParam ε) (g : Matrix n n ℂ)
    (pr : Matrix n n ℂ × Matrix n n ℂ) : ℂ :=
  ∫ k : maxCompactU ε, l.splittingIntegrand g pr.1 pr.2 (k : Matrix n n ℂ) ∂haarK ε

theorem flenstedJensen_eq_splittingIntegral {g a : Matrix n n ℂ} (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.flenstedJensen a (a⁻¹ * g) = l.splittingIntegral g (a, 1) / l.lowestKType.kTypeNormSq := by sorry

lemma DiscreteSeries.conjTranspose_mem_blockDiagAlg {X : Matrix n n ℂ} (hX : X ∈ blockDiagAlg ε) :
    Xᴴ ∈ blockDiagAlg ε := by sorry

lemma DiscreteSeries.isBorelMatrix_conjTranspose {o : n → ℤ} {X : Matrix n n ℂ}
    (hX : IsBorelMatrix (-o) X) : IsBorelMatrix o Xᴴ := by sorry

theorem splittingIntegrand_mul_borel {h : ℕ} (hl : l.HasGap h) {g p r y b : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) (hy : y.det ≠ 0)
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) :
    l.splittingIntegrand g p r (y * b) =
      ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * l.splittingIntegrand g p r y := by sorry

theorem splittingIntegral_mul_conjTranspose_mul {h : ℕ} (hl : l.HasGap h) {g p r x : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    l.splittingIntegral g (p * x, xᴴ * r) = l.splittingIntegral g (p, r) := by sorry

theorem analyticAt_splittingIntegral {l : HCParam ε} {g p r : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) :
    AnalyticAt ℂ (l.splittingIntegral g) (p, r) := by sorry

theorem apply_mul_zero_eq_zero_of_polarization {D : Matrix n n ℂ × Matrix n n ℂ →L[ℂ] ℂ}
    {S : Submodule ℂ (Matrix n n ℂ)} {p X : Matrix n n ℂ}
    (hD : ∀ Y ∈ S, D (p * Y, Yᴴ) = 0) (hX : X ∈ S) : D (p * X, 0) = 0 := by sorry

theorem fderiv_splittingIntegral_eq_zero {l : HCParam ε} {h : ℕ} (hl : l.HasGap h)
    {g p X : Matrix n n ℂ} (hp : p ∈ blockDiagAlg ε) (h_acc : (g⁻¹ * p).IsAccretive)
    (hX : X ∈ blockDiagAlg ε) :
    fderiv ℂ (l.splittingIntegral g) (p, 1) (X, 0) = 0 := by sorry

theorem flenstedJensen_eq_of_accretive {l : HCParam ε} {h : ℕ} (hl : l.HasGap h)
    {g a b : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive)
    (hb : b ∈ blockDiagAlg ε) (hb_acc : (b⁻¹ * g).IsAccretive) :
    l.flenstedJensen b (b⁻¹ * g) = l.flenstedJensen a (a⁻¹ * g) := by sorry

theorem dsCoeff_eq_flenstedJensen {l : HCParam ε} {m : ℕ} (hl : l.HasGap m) {g : USign ε}
    {a : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.dsCoeff g = l.flenstedJensen a (a⁻¹ * g) := by sorry

theorem flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose {h : ℕ} (hl : l.HasGap h)
    {g a p q z : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive)
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) (hz : z.IsAccretive)
    (h_split : g = p * z * qᴴ) :
    l.flenstedJensen a (a⁻¹ * g) =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by sorry

variable (ε) in

def splittable : Set (Matrix n n ℂ) :=
  {g : Matrix n n ℂ | ∃ a ∈ blockDiagAlg ε, (a⁻¹ * g).IsAccretive}

theorem mem_splittable_iff {g : Matrix n n ℂ} :
    g ∈ splittable ε ↔ ∃ p ∈ blockDiagAlg ε, ∃ q ∈ blockDiagAlg ε, ∃ z : Matrix n n ℂ,
      p.det ≠ 0 ∧ q.det ≠ 0 ∧ z.IsAccretive ∧ g = p * z * qᴴ := by sorry

theorem eventually_isAccretive_inv_mul {a g : Matrix n n ℂ} (h_acc : (a⁻¹ * g).IsAccretive) :
    ∀ᶠ x : Matrix n n ℂ in nhds g, (a⁻¹ * x).IsAccretive := by sorry

theorem isOpen_splittable : IsOpen (splittable ε) := by sorry

open scoped Classical in

noncomputable def HCParam.splitCoeff (l : HCParam ε) (g : Matrix n n ℂ) : ℂ :=
  if h_mem : g ∈ splittable ε then l.flenstedJensen h_mem.choose (h_mem.choose⁻¹ * g) else 0

theorem splitCoeff_eq_flenstedJensen {h : ℕ} (hl : l.HasGap h) {g a : Matrix n n ℂ}
    (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.splitCoeff g = l.flenstedJensen a (a⁻¹ * g) := by sorry

theorem splitCoeff_mul_mul_conjTranspose {h : ℕ} (hl : l.HasGap h) {p q z : Matrix n n ℂ}
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) (hp_det : p.det ≠ 0) (hq_det : q.det ≠ 0)
    (hz : z.IsAccretive) :
    l.splitCoeff (p * z * qᴴ) =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by sorry

theorem splitCoeff_eq_dsCoeff {h : ℕ} (hl : l.HasGap h) (g : USign ε) :
    l.splitCoeff g = l.dsCoeff g := by sorry

theorem dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose {m : ℕ} (hl : l.HasGap m) {g : USign ε}
    {p q z : Matrix n n ℂ} (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε)
    (hz : z.IsAccretive) (h_split : (g : Matrix n n ℂ) = p * z * qᴴ) :
    l.dsCoeff g =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by sorry

theorem analyticOnNhd_splitCoeff {h : ℕ} (hl : l.HasGap h) :
    AnalyticOnNhd ℂ l.splitCoeff (splittable ε) := by sorry

end New

namespace New.DiscreteSeries

open Matrix MeasureTheory ComplexConjugate ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h : ℕ}

theorem splitCoeff_triangular_mul_mul_triangular {l : HCParam ε} (hl : l.HasGap h)
    {b' g b : Matrix n n ℂ} (hb'_mem : b' ∈ blockDiagAlg ε) (hb' : IsBorelMatrix l b')
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) (hg : g ∈ splittable ε) :
    l.splitCoeff (b' * g * b) =
      diagChar l.lowestKType b' * diagChar l.lowestKType b * l.splitCoeff g := by sorry

theorem flenstedJensen_triangular_mul_mul_triangular {l : HCParam ε} (hl : l.HasGap h)
    {b' y b : Matrix n n ℂ} (hb'_mem : b' ∈ blockDiagAlg ε) (hb' : IsBorelMatrix l b')
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) (hy : y.IsAccretive)
    (hb'yb : (b' * y * b).IsAccretive) :
    l.flenstedJensen 1 (b' * y * b) =
      diagChar l.lowestKType b' * diagChar l.lowestKType b * l.flenstedJensen 1 y := by sorry

end New.DiscreteSeries

section PsiSmooth

open Set Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam (n := n) ε)

@[simps]
noncomputable def New.HCParam.dsCoeffSmooth : SmoothU ε ℂ :=
  ⟨(l.dsCoeff ·),

    have ⟨f, hf⟩ : ∃ f : SmoothPartitionOfUnity Unit (modelWithCornersSelf ℝ (Matrix n n ℂ))
          (Matrix n n ℂ) (range fun x : U (signMatrix ε) ↦ x),
        f.IsSubordinate fun _ : Unit ↦ {x : Matrix n n ℂ | AnalyticAt ℂ l.dsCoeff x} :=
      SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Matrix n n ℂ))
        isClosedEmbedding_U.isClosed_range _ (fun _ ↦ isOpen_analyticAt ℂ l.dsCoeff)
        (subset_iUnion_of_subset () (range_subset_iff.mpr analyticAt_dsCoeff))
    ⟨⟨_, (f.contMDiff_finsum_smul fun i _ hx ↦
        (hf i hx).restrictScalars.contDiffAt.contMDiffAt).contDiff⟩,
      funext (by simp [↓← finsum_smul, f.sum_eq_one])⟩⟩

@[fun_prop]
lemma New.continuous_dsCoeff {X : Type*} [TopologicalSpace X] {f : X → USign ε}
    (hf : Continuous f) : Continuous (fun x : X ↦ l.dsCoeff (f x)) := by sorry

end PsiSmooth

namespace New

open Matrix Filter Norms.L2Operator ContinuousMap GlModule U HCParam

variable {n : Type _} [Fintype n] {ε : n → ℤˣ} {h : ℕ}

theorem exists_equiv_fin_lt_iff {l : n → ℤ} (hl : l.Injective) :
    ∃ e : Fin (Fintype.card n) ≃ n, ∀ a b : Fin (Fintype.card n), l (e a) < l (e b) ↔ a < b := by sorry

theorem casimirValue_eq_casimirKValue_paramAddRho [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) :
    (l.casimirValue : ℂ) = (-l).compactForm.casimirKValue (paramAddRho l) := by sorry

theorem fderiv_flenstedJensen_integrand_single [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) {a : Matrix n n ℂ} {F : Matrix n n ℂ → C(maxCompactU ε, ℂ)} {y : USign ε}
    (k : maxCompactU ε)
    (hF : ∀ᶠ x : Matrix n n ℂ in nhds (y : Matrix n n ℂ), F x k =
      weightMinors l.lowestKType (a * k) * starRingEnd ℂ (weightMinors l.lowestKType k) /
        weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (a⁻¹ * x) * k))
    (hF_diff : DifferentiableAt ℂ F y) (h_acc : (a⁻¹ * y).IsAccretive) {i j : n} (hij : l i ≤ l j) :
    fderiv ℂ F y ((y : Matrix n n ℂ) * ((k : Matrix n n ℂ) * single i j 1 * (k : GL n ℂ)⁻¹.val)) k =
      (if i = j then (paramAddRho l i : ℂ) else 0) * F y k := by sorry

theorem apply_casimirK_rightDeriv_of_lowest_weight [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : SmoothU ε E)
    (L : E →L[ℂ] ℂ) (k : GL n ℂ) (g : USign ε)
    (h_lowest : ∀ a b : n, l a ≤ l b → ∀ᶠ y : USign ε in nhds g,
      L ((rightDeriv ε E (k.val * single a b 1 * k⁻¹.val) f).val y) =
        (if a = b then (paramAddRho l a : ℂ) else 0) * L (f.val y)) :
    L (((rightDeriv ε E).casimirK 1 f).val g) = l.casimirValue * L (f.val g) := by sorry

theorem casimir_dsCoeffSmooth [DecidableEq n] {l : HCParam (n := n) ε} [hl : l.HasGap h] :
    (rightDeriv ε ℂ).casimirK 1 l.dsCoeffSmooth = (l.casimirValue : ℂ) • l.dsCoeffSmooth := by sorry

end New
