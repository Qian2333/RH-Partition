import New.Determinant.Exchange.LargeTriple

namespace New.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

lemma exists_isSchwartzVector_realSlice_eq (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    {v : fockSpace (realSigns E (homSigns s t'))} (hv : IsSchwartzVector v)
    (hsupp : HasCompactSupport τ) (hτ₀ : 0 ≤ τ) (y : InfinitePlace E × a × b → ℂ) (hy : τ y ≠ 0) :
    ∃ (κ : ℂ) (Λ : fockSpace (realSigns E (homSigns r t'))),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : InfinitePlace E × a × b → ℂ,
        (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • κ) • realWeil 1 v := by sorry

lemma exists_isSchwartzVector_realSlice_zero_eq (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ w : PairFock E r t', IsSchwartzVector w ∧ realSlice A V' 0 w = v := by sorry

theorem exists_contDiff_witt {J : Matrix m m ℂ} (hJ : Jᴴ = J) {x : Matrix m b ℂ}
    (hdet : (xᴴ * J * x).det ≠ 0) :
    ∃ k : Matrix m b ℂ → U J,
      ContDiff ℝ ∞ (fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)) ∧
      ∀ᶠ y : Matrix m b ℂ in nhds x, ∃ c : Matrix b b ℂ, (k y : Matrix m m ℂ) * x * c = y := by sorry

lemma isSchwartzVector_realBoxProd {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}
    {e : ι₁ ⊕ ι₂ ≃ ι}
    (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) {v : fockSpace ε₁} {w : fockSpace ε₂} (hv : IsSchwartzVector v)
    (hw : IsSchwartzVector w) : IsSchwartzVector (realBoxProd he v w) := by sorry

lemma exists_contDiff_eventuallyEq_inv {A₀ : Matrix b b ℂ} (hdet : A₀.det ≠ 0) :
    ∃ γ : Matrix b b ℂ → Matrix b b ℂ,
      ContDiff ℝ ∞ γ ∧ γ =ᶠ[nhds A₀] fun A : Matrix b b ℂ ↦ A⁻¹ := by sorry

lemma exists_mul_mul_eq_and_gram_eq {J : Matrix m m ℂ} (g : U J) {x₀ x : Matrix m b ℂ}
    {A c : Matrix b b ℂ}
    (hc : (g : Matrix m m ℂ) * x₀ * c = x * A) (hdet : ((x * A)ᴴ * J * (x * A)).det ≠ 0) :
    ∃ c' : Matrix b b ℂ,
      (g : Matrix m m ℂ) * x₀ * c' = x ∧ c'ᴴ * (x₀ᴴ * J * x₀) * c' = xᴴ * J * x := by sorry

structure IsWittBump {ι : Type*} [Fintype ι] (J : Matrix m m ℂ) (x₀ : Matrix m b ℂ)
    (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ) :
    Prop where

  contDiff_inv : ContDiff ℝ ∞ γ

  inv_gram_base : γ (x₀ᴴ * J * x₀) = (x₀ᴴ * J * x₀)⁻¹

  contDiff_unitary : ContDiff ℝ ∞ fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)

  contDiff_bump : ContDiff ℝ ∞ σ

  hasCompactSupport_bump : HasCompactSupport σ

  bump_nonneg : ∀ x : ι → Matrix m b ℂ, 0 ≤ σ x

  bump_base : σ (fun _ : ι ↦ x₀) = 1

  exists_mul_eq : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι,
    ∃ c : Matrix b b ℂ, (k (x i) : Matrix m m ℂ) * x₀ * c = x i

  inv_gram : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι,
    γ ((x i)ᴴ * J * x i) = ((x i)ᴴ * J * x i)⁻¹

  det_gram_ne_zero : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι, ((x i)ᴴ * J * x i).det ≠ 0

lemma exists_contDiff_witt_and_bump {ι : Type*} [Fintype ι] {J : Matrix m m ℂ} (hJ : Jᴴ = J)
    {x₀ : Matrix m b ℂ} (hdet : (x₀ᴴ * J * x₀).det ≠ 0) :
    ∃ (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ),
      IsWittBump J x₀ γ k σ := by sorry

omit [DecidableEq m] in

lemma mul_gram_inv_mul_of_isUnit_det (J : Matrix m m ℂ) (x x₀ : Matrix m b ℂ) {C : Matrix b b ℂ}
    (hC : IsUnit C.det) :
    x * C * (((x * C)ᴴ * J * (x * C))⁻¹ * ((x * C)ᴴ * J * x₀)) =
      x * ((xᴴ * J * x)⁻¹ * (xᴴ * J * x₀)) := by sorry

lemma exists_sum_one_eq_mul_mul_sum {t' : b → ℤˣ}
    {g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {u : U (signMatrix t' : Matrix b b ℂ)}
    (h_frame : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (u : Matrix b b ℂ) =
      (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    ∃ q : U (signMatrix s : Matrix n n ℂ),
      U.sum (signMatrix_sum t' s) (1, q) = g * k * U.sum (signMatrix_sum t' s) (u, 1) := by sorry

noncomputable def placeMatrices (E a b : Type) [Field E] [CMType E] [Fintype a] [Fintype b] :
    (InfinitePlace E × a × b → ℂ) ≃L[ℝ] InfinitePlace E → Matrix a b ℂ :=
  (LinearEquiv.curry ℝ ℂ (InfinitePlace E) (a × b) ≪≫ₗ LinearEquiv.piCongrRight
    fun _ : InfinitePlace E ↦ LinearEquiv.curry ℝ ℂ a b).toContinuousLinearEquiv

lemma realSlice_eq_slice_placeMatrices_symm (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    (V : Space E a t) (x : Matrix a b (𝔸 E)) :
    realSlice D V x =
      (isAdapted_homSource D V).mixedModel.slice ((placeMatrices E a b).symm (atRealPlace x)) := by sorry

def frameProjection {t' : b → ℤˣ} (γ : Matrix b b ℂ → Matrix b b ℂ) (x : Matrix (b ⊕ n) b ℂ) :
    Matrix (b ⊕ n) b ℂ :=
  x * (γ (xᴴ * signMatrix (t' ⊕ᵥ s) * x) * (xᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0))

def unitaryMovedFrame {t' : b → ℤˣ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : InfinitePlace E → Matrix (b ⊕ n) b ℂ :=
  fun v : InfinitePlace E ↦ (↑(k (y v))⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x v

noncomputable def exchangeSection {t' : b → ℤˣ}
    (σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : PairFock E s (t' ⊕ᵥ s) :=
  ((σ y * σ (unitaryMovedFrame k y x)) •
      ((∏ w : InfinitePlace E, (unitaryMovedFrame k y x w).toRows₁ᴴ.det ^ (M w * 2)) * κ)) •
    realPairWeil (fun w : InfinitePlace E ↦ (j : ℤ) - M w) 0 (1, k ∘ y)
      (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

lemma exists_isSchwartzVector_realSlice_bump (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (N : InfinitePlace E → ℕ)
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_cpt : HasCompactSupport σ) (hσ₀ : ∀ x : InfinitePlace E → Matrix (b ⊕ n) b ℂ, 0 ≤ σ x)
    (hσ₁ : σ (fun _ : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) = 1)
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ (κ : ℂ) (Λ : PairFock E r t'),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
        ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
          ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ N w‖ ^ 2) • κ) • v := by sorry

lemma exists_isSchwartzVector_exchangeSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ_cpt : HasCompactSupport σ)
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (hk : ContDiff ℝ ∞ fun y : Matrix (b ⊕ n) b ℂ ↦ (k y : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    {z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ} (hz : ContDiff ℝ ∞ z)
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) {v : PairFock E s t'} {v₁ : PairFock E s s}
    (hv : IsSchwartzVector v) (hv₁ : IsSchwartzVector v₁) :
    ∃ Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s))),
      IsSchwartzVector Φ ∧
      ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ =
        exchangeSection σ k j M κ v v₁ (z ∘ atRealPlace x) (atRealPlace x) := by sorry

omit [WeilData E] in

lemma exchangeSection_frameProjection_mul {t' : b → ℤˣ}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hγ_supp : ∀ y : InfinitePlace E → Matrix (b ⊕ n) b ℂ, σ y ≠ 0 → ∀ w : InfinitePlace E,
      γ ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w) = ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w)⁻¹)
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v₀ : PairFock E s t') (v₁ : PairFock E s s)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) (C : InfinitePlace E → GL b ℂ)
    (hγx : ∀ w : InfinitePlace E,
      γ ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) = ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w)⁻¹) :
    exchangeSection σ k j M κ v₀ v₁
        (frameProjection (t' := t') (s := s) γ ∘ fun w : InfinitePlace E ↦ x w * (C w).val)
        (fun w : InfinitePlace E ↦ x w * (C w).val) =
      exchangeSection σ k j M κ v₀ v₁ (frameProjection (t' := t') (s := s) γ ∘ x)
        (fun w : InfinitePlace E ↦ x w * (C w).val) := by sorry

omit [CMType E] [WeilData E] in

lemma exists_unitary_pair_of_frame {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    ∃ (u : InfinitePlace E → U (signMatrix t' : Matrix b b ℂ))
      (q : InfinitePlace E → U (signMatrix s : Matrix n n ℂ)),
      ∀ v : InfinitePlace E,
        (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
            (u v : Matrix b b ℂ) =
          (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
        U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1 := by sorry

omit [WeilData E] in

lemma prod_conj_pow_eq_norm_div {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) (j : ℕ) (ζ : (InfinitePlace E → ℂ)ˣ) :
    ∏ w : InfinitePlace E, star (ζ.val w) ^ (μ w * 2) =
      (‖∏ w : InfinitePlace E, ζ.val w ^ (j + μ w)‖ ^ 2 : ℝ) /
        ((𝔠.character.baseChange.val (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))) : ℂ) *
          √(ideleAbs (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))) ^ (2 * j)) := by sorry

omit [WeilData E] in

lemma realPairWeil_exchangeSection {t' : b → ℤˣ} {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    {y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ} {g : GInf E (t' ⊕ᵥ s)}
    {B : InfinitePlace E → Matrix b b ℂ} (hg : σ y ≠ 0 → g * (k ∘ y) = 1)
    (hx : σ y ≠ 0 → unitaryMovedFrame k y x = fun w : InfinitePlace E ↦ fromRows (B w) 0) :
    realPairWeil (fun w : InfinitePlace E ↦ (j : ℤ) - M w) 0 (1, g)
        (exchangeSection σ k j M κ v v₁ y x) =
      ((σ y * σ fun w : InfinitePlace E ↦ fromRows (B w) 0) •
          ((∏ w : InfinitePlace E, star (B w).det ^ (M w * 2)) * κ)) •
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁ := by sorry

omit [WeilData E] in

lemma atRealPlace_inv_sum_mul_fromRows {t' : b → ℤˣ} (u : GInf E t') (q : GInf E s)
    (h : GInf E (t' ⊕ᵥ s)) (B : Matrix b b (𝔸 E)) (w : InfinitePlace E) :
    atRealPlace (G.adeleMatrix ((G.sum ((u, 1), q, 1)).1 * h, 1)⁻¹ * fromRows (m₂ := n) B 0) w =
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        ((↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B w) := by sorry

lemma gram_signMatrix_fromRows_one_zero (t' : b → ℤˣ) (s : n → ℤˣ) :
    (fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ))ᴴ * signMatrix (t' ⊕ᵥ s) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) = signMatrix t' := by sorry

omit [WeilData E] in

lemma IsWittBump.exists_mul_fromRows_mul_eq_of_ne_zero
    {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ)
    {x : InfinitePlace E → Matrix (b ⊕ n) b ℂ}
    (hx : σ (frameProjection (t' := t') (s := s) γ ∘ x) ≠ 0) (w : InfinitePlace E) :
    ∃ c : Matrix b b ℂ,
      (k (frameProjection (t' := t') (s := s) γ (x w)) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c = x w ∧
      cᴴ * signMatrix t' * c = (x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w := by sorry

omit [WeilData E] in

lemma IsWittBump.eventually_bump_frameProjection_ne_zero
    {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ) :
    ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1,
      σ (frameProjection (t' := t') (s := s) γ ∘ fun w : InfinitePlace E ↦
        (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)) ≠ 0 := by sorry

lemma IsWittBump.isPeriodIdentity {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') {j : ℕ}
    (hj : Fintype.card n = 2 * j) {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) {κ : ℂ} {v : PairFock E s t'}
    {v₁ : PairFock E s s} (hv₁ : IsSchwartzVector v₁) {Φ : PairFock E r (t' ⊕ᵥ s)}
    {Λ : PairFock E r t'}
    (hΦ : ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ = exchangeSection σ k j μ κ v v₁
      (frameProjection (t' := t') (s := s) γ ∘ atRealPlace x) (atRealPlace x))
    (hΛ : ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
      ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
        ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ (j + μ w)‖ ^ 2) • κ) • v) :
    IsPeriodIdentity X D V' 𝔠 Φ Λ
      (fun h : GInf E (t' ⊕ᵥ s) ↦ σ (frameProjection (t' := t') (s := s) γ ∘
        fun w : InfinitePlace E ↦ (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)))
      (thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1) := by sorry

theorem exists_rowColExchangeIdentity_sum (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    {t' : b → ℤˣ} {W : Space E a t} (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁]
    (V' : Space E b t') (e : b ⊕ b ⊕ n ≃ m) (hn : 2 ∣ Fintype.card n) (μ : InfinitePlace E → ℤ)
    {v : PairFock E s t'} {v₁ : PairFock E s s} (hv : IsSchwartzVector v)
    (hv₁ : IsSchwartzVector v₁) :
    ∃ (Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s)))) (Λ : PairFock E r t'),
      realSlice D.symm V' 0 Λ = v ∧
      RowColExchangeIdentity X (V'.sum W₁) V' μ e Φ Λ fun 𝔠 : SplitTameChar E μ ↦
        equalRankThetaRatio W₁ 𝔠 v₁ := by sorry

end New.Exchange
