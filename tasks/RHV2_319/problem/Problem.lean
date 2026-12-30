import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension

namespace New

section OpenFlagOrbit

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} {b c : Matrix n n ℂ}

def openOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y : Matrix n n ℂ | ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ y = g * b}

def IsFlagDensity {E : Type*} [SMul ℝ E] (o : n → ℤ) (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ) (b : Matrix n n ℂ), IsBorelMatrix o b →
    F (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 • F y

lemma IsBorelMatrix.unitary_eq_of_mul_eq (ho : o.Injective) (ε : n → ℤˣ) {g g' : USign ε}
    (hb : IsBorelMatrix o b) (hc : IsBorelMatrix o c) (h_eq : g * b = g' * c)
    (h_pos : ∀ i : n, 0 < c i i / b i i) : g = g' := by sorry

lemma IsBorelMatrix.mul_mul_inv_apply (ho : o.Injective) (hb : IsBorelMatrix o b)
    {y : Matrix n n ℂ} {i j : n} (hy : ∀ k l : n, o i - o j < o k - o l → y k l = 0) :
    (b * y * b⁻¹) i j = b i i * y i j * b⁻¹ j j := by sorry

lemma skewCoords_signMatrix_mul_lowerLiePart_apply (ho : o.Injective) (ε : n → ℤˣ)
    (Z : Matrix n n ℂ) (i j : n) :
    skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
      if o j < o i then ε i * ((Z i j).re + (Z i j).im) / √2
      else if o i < o j then ε j * ((Z j i).im - (Z j i).re) / √2
      else ε i * (Z i i).im := by sorry

section

omit [Fintype n]

lemma re_add_im_skewOfReal_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y i j).re + (skewOfReal y i j).im) / √2 = y i j := by sorry

lemma im_sub_re_skewOfReal_swap_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y j i).im - (skewOfReal y j i).re) / √2 = y i j := by sorry

lemma im_skewOfReal_diag (y : Matrix n n ℝ) (i : n) : (skewOfReal y i i).im = y i i := by sorry

end

omit [DecidableEq n] in

lemma prod_prod_ite_div_eq_prod_zpow_twoRho_sq (ho : o.Injective) {d : n → ℝ}
    (hd : ∀ i : n, d i ≠ 0) :
    (∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j) =
      (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by sorry

lemma abs_det_lowerLiePart (ho : o.Injective) (ε : n → ℤˣ) (hb : IsBorelMatrix o b)
    (h_pos : ∀ i : n, 0 < b i i) (ε' : n → ℤˣ) :
    |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o 2⁻¹ ∘ₗ
        mulLeftRight ℝ (b, b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| =
      ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by sorry

lemma exists_mul_isBorelMatrix_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {y : Matrix n n ℂ}
    (hy : y ∈ openOrbit ε o) :
    ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ (∀ i : n, 0 < b i i) ∧ g * b = y := by sorry

lemma exists_chart_exp_lowerLiePart_mul_borel (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ x : Matrix n n ℂ in nhds 1, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧
        (∀ i : n, 0 < b i i) ∧ x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b := by sorry

lemma openOrbit_mem_nhds (ε : n → ℤˣ) {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    openOrbit ε o ∈ nhds y := by sorry

lemma hasFDerivAt_unitary_factor_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    HasFDerivAt (fun x : Matrix n n ℂ ↦ (Φ x : Matrix n n ℂ))
      ((Φ y : Matrix n n ℂ) • lowerLiePart ε 1 o 2⁻¹ ∘L
        ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹) y := by sorry

lemma isOpen_openOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openOrbit ε o) := by sorry

lemma abs_det_logDerivU_unitary_factor (ho : o.Injective) {ε ε' : n → ℤˣ}
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    (x : GL n ℂ) {c : Matrix n n ℝ → USign ε'} {y : Matrix n n ℝ} (c_diff : DifferentiableAtU c y)
    (hy : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o) :
    |(skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y).det| =
      ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * |(skewCoords ∘ₗ logDerivU c y).det| := by sorry

lemma lintegral_openOrbit_le (ho : o.Injective) (ε ε' : n → ℤˣ) (x : GL n ℂ) (f : Matrix n n ℂ → ℝ)
    (hf : IsFlagDensity o f) :
    ∫⁻ g : USign ε', (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * g) ≤
      ∫⁻ g : USign ε, {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator
        (ENNReal.ofReal ∘ f) g := by sorry

lemma mem_openOrbit_one (o : n → ℤ) (y : GL n ℂ) : (y : Matrix n n ℂ) ∈ openOrbit 1 o := by sorry

end OpenFlagOrbit

section UnitaryIntegrals

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}

lemma lintegral_mul_left_eq_setLIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {f : Matrix n n ℂ → ℝ} (hf : IsFlagDensity o f) (x : GL n ℂ) :
    ∫⁻ g : USign ε, ENNReal.ofReal (f (x * g)) =
      ∫⁻ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o},
        ENNReal.ofReal (f k) := by sorry

lemma integrable_mul_left_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    Integrable fun g : USign ε ↦ F (x * g) := by sorry

lemma integral_mul_left_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ} (hF_density : IsFlagDensity o F)
    (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ g : USign ε, F (x * g) =
      ∫ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o}, F k := by sorry

lemma integrable_haar_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable fun g : USign ε ↦ F g := by sorry

lemma integral_haar_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    ∫ g : USign ε, F g =
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}, F k := by sorry

lemma integral_eq_sub_setIntegral_compl_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable (fun g : USign ε ↦ F g) ∧
    ∫ g : USign ε, F g = (∫ k : USign (1 : n → ℤˣ), F k) -
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}ᶜ, F k := by sorry

lemma integral_unitary_mul_left_of_density (ho : o.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ k : USign (1 : n → ℤˣ), F (x * k) = ∫ k : USign (1 : n → ℤˣ), F k := by sorry

end UnitaryIntegrals

section Densities

open Matrix MeasureTheory Finset

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

abbrev PosIndex (ε : n → ℤˣ) : Type := {i : n // ε i = 1}

abbrev NegIndex (ε : n → ℤˣ) : Type := {i : n // ¬ε i = 1}

noncomputable def signBlocks (ε : n → ℤˣ) (a : Matrix (PosIndex ε) (PosIndex ε) ℂ)
    (b : Matrix (NegIndex ε) (NegIndex ε) ℂ) : Matrix n n ℂ :=
  reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b)

section

variable {a a' : Matrix (PosIndex ε) (PosIndex ε) ℂ} {b b' : Matrix (NegIndex ε) (NegIndex ε) ℂ}

omit [DecidableEq n] in
theorem signBlocks_mul :
    signBlocks ε a b * signBlocks ε a' b' = signBlocks ε (a * a') (b * b') := by sorry

theorem det_signBlocks : (signBlocks ε a b).det = a.det * b.det := by sorry

section

omit [Fintype n]

theorem signBlocks_one : signBlocks ε 1 1 = 1 := by sorry

omit [DecidableEq n] in
theorem conjTranspose_signBlocks : (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by sorry

omit [DecidableEq n] in

theorem signBlocks_apply (i j : n) : signBlocks ε a b i j =
    if hi : ε i = 1 then if hj : ε j = 1 then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : ε j = 1 then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by sorry

end

theorem signBlocks_mem_blockDiagAlg : signBlocks ε a b ∈ blockDiagAlg ε := by sorry

omit [Fintype n] in
theorem signBlocks_eq_one_iff : signBlocks ε a b = 1 ↔ a = 1 ∧ b = 1 := by sorry

theorem signBlocks_preserves_form (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) :
    (signBlocks ε a b)ᴴ * signMatrix ε * signBlocks ε a b = signMatrix ε := by sorry

theorem isBorelMatrix_signBlocks {o : n → ℤ} (ha : IsBorelMatrix (fun i : PosIndex ε ↦ o i) a)
    (hb : IsBorelMatrix (fun i : NegIndex ε ↦ o i) b) : IsBorelMatrix o (signBlocks ε a b) := by sorry

omit [DecidableEq n] in

theorem diagChar_signBlocks (w : n → ℤ) : diagChar w (signBlocks ε a b) =
    diagChar (fun i : PosIndex ε ↦ w i) a * diagChar (fun i : NegIndex ε ↦ w i) b := by sorry

end

theorem exists_eq_signBlocks {y : Matrix n n ℂ} (hy : y ∈ blockDiagAlg ε) :
    ∃ (a : Matrix (PosIndex ε) (PosIndex ε) ℂ) (b : Matrix (NegIndex ε) (NegIndex ε) ℂ),
      y = signBlocks ε a b := by sorry

omit [Fintype n] [DecidableEq n] in

@[fun_prop] theorem continuous_signBlocks {X : Type*} [TopologicalSpace X]
    {a : X → Matrix (PosIndex ε) (PosIndex ε) ℂ} {b : X → Matrix (NegIndex ε) (NegIndex ε) ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x : X ↦ signBlocks ε (a x) (b x) := by sorry

noncomputable def signBlocksHom (ε : n → ℤˣ) :
    USign (1 : PosIndex ε → ℤˣ) × USign (1 : NegIndex ε → ℤˣ) →* maxCompactU ε :=
  MonoidHom.mk'
    (fun u ↦ ⟨U.of IsHermitianInvolution.isUnit (signBlocks ε u.1 u.2)
        (signBlocks_preserves_form (by simpa using mem_U.1 u.1.2) (by simpa using mem_U.1 u.2.2)),
      mem_maxCompactU.2 signBlocks_mem_blockDiagAlg⟩)
    fun u v ↦ Subtype.ext <| Subtype.ext <| Units.ext (by simp [signBlocks_mul])

theorem coe_signBlocksHom (u : USign (1 : PosIndex ε → ℤˣ)) (v : USign (1 : NegIndex ε → ℤˣ)) :
    (signBlocksHom ε (u, v) : Matrix n n ℂ) = signBlocks ε u v := by sorry

theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by sorry

theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom ε) := by sorry

theorem measurePreserving_signBlocksHom :
    MeasurePreserving (signBlocksHom ε) (volume.prod volume) (haarK ε) := by sorry

theorem integral_haarK_eq_integral_signBlocksHom {φ : maxCompactU ε → ℂ} (hφ : Continuous φ) :
    ∫ k : maxCompactU ε, φ k ∂haarK ε = ∫ u : USign (1 : PosIndex ε → ℤˣ),
      ∫ v : USign (1 : NegIndex ε → ℤˣ), φ (signBlocksHom ε (u, v)) := by sorry

omit [DecidableEq n] in

theorem twoRho_subtype (l : n → ℤ) {p : n → Prop} [DecidablePred p]
    (hp : ∀ i j : n, p i → (p j ↔ ε i = ε j)) :
    twoRho (fun i : {i : n // p i} ↦ (-l) i) ⊤ =
      fun i : {i : n // p i} ↦ (-twoRho l fun i j : n ↦ ε i = ε j) i := by sorry

theorem integral_haarK_mul_left_of_density {l : n → ℤ} (hl : l.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_cont : ContinuousOn F {y : Matrix n n ℂ | y ∈ blockDiagAlg ε ∧ y.det ≠ 0})
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    ∫ k : maxCompactU ε, F (x * k) ∂haarK ε = ∫ k : maxCompactU ε, F k ∂haarK ε := by sorry

end Densities

end New
