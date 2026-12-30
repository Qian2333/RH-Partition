import New.Determinant.Exchange.LargeTriple

namespace New.Exchange

section ChangeOfSpace

open Matrix MeasureTheory Space G

variable {E : Type} [Field E] [CMType E] {n a : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] {s : n → ℤˣ} {t : a → ℤˣ}

attribute [mk_iff] IsForm Space.IsAutomorphic

lemma neg_mem_neg_Gamma_iff [WeilData E]
    (W : Space E n s) (g : G E s) : G.neg g ∈ W.neg.Γ ↔ g ∈ W.Γ := by sorry

lemma isForm_neg_iff_and_integral_neg (W : Space E n s) (S : Space E n (-s))
    (hΓ : ∀ g : G E s, G.neg g ∈ S.Γ ↔ g ∈ W.Γ) :

    (∀ (l : NumberField.InfinitePlace E → n → ℤ) (F : G E (-s) → ℂ),
      W.IsForm (typeKernel l s) (fun g : G E s ↦ F (G.neg g)) ↔ S.IsForm (typeKernel l (-s)) F) ∧

    ∀ F : G E (-s) → ℂ,
      ∫ g : G E (-s), F g ∂S.quotMeasure = ∫ g : G E s, F (G.neg g) ∂W.quotMeasure := by sorry

lemma mem_ratVectors_hom_move {W W₁ : Space E n s} {V V₁ : Space E a t}
    {c : GL n E} {k : G E s} {c' : GL a E} {k' : G E t}
    (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary)
    (hk' : V.x = (c'.map toAdele)⁻¹ * V₁.x * k'.toUnitary)
    {y : a × n → 𝔸 E} (hy : y ∈ (W.hom V).ratVectors) :
    y ∈ ((W₁.move k).hom (V₁.move k')).ratVectors := by sorry

variable [WeilData E]

lemma exists_circle_thetaIntegral_localDatum_eq_mul (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary) (α β : AutChar E)
    {F : Type} [SemilocalField F] {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n F → ℂ) (g : G E s),
      thetaIntegral W V α β (localDatum W V v Φ hπ) g =
        u * thetaIntegral W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g) := by sorry

lemma exists_thetaLarge_eq_mul_thetaLarge (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary)
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (g : G E s),
      thetaLarge W V 𝔠 v Φ g = u * thetaLarge W₁ V₁ 𝔠 v Φ (k * g) := by sorry

theorem exists_thetaLarge_thetaSmall_eq_circle_mul (W W₁ : Space E n s) (V V₁ : Space E a t)
    {b : Type} [Fintype b] [DecidableEq b] {t' : b → ℤˣ} (V' V'₁ : Space E b t') :
    ∃ γ : G E s, ∀ {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ),
      (∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (g : G E s),
        thetaLarge W₁ V₁ 𝔠 v Φ g = u * thetaLarge W V 𝔠 v Φ (γ * g)) ∧
      ∃ u' : Circle, ∀ (v' : PairFock E s t') (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (g : G E s),
        thetaSmall W₁ V'₁ 𝔠 v' Ψ g = u' * thetaSmall W V' 𝔠 v' Ψ (γ * g) := by sorry

end ChangeOfSpace

section RemovingPlanes

open Matrix Fintype Space Splitting Fock MeasureTheory MixedModel

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' p b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {u : b → ℤˣ} {W : Space E n s} {W' : Space E n' s'}

variable (p W) in

lemma exists_isBaseAdapted (t : r → ℤˣ) (h_rank : card r = card n + 2 * card p)
    (h_neg : negCount t = card p + negCount s) :
    ∃ (W' : Space E r t) (A : W'.Splitting W p), IsBaseAdapted A := by sorry

lemma realSlice_zero_congr (U : Space E b u) (A : W'.Splitting W p) [IsBaseAdapted A]
    {B : W'.Splitting W r} {e : r → p} (hBA : B.k = A.k.submatrix id e ∧ B.i = A.i)
    [IsBaseAdapted B] :
    realSlice A U 0 = realSlice B U 0 := by sorry

lemma realSlice_zero_comp (U : Space E b u) (V' : Space E r' t') (A : W'.Splitting W p)
    (B : W.Splitting V' r) [IsBaseAdapted A] [IsBaseAdapted B] (y : PairFock E s' u) :
    realSlice (A.comp B) U 0 y = realSlice B U 0 (realSlice A U 0 y) := by sorry

section OnePlane

omit [WeilData E] in

lemma stdColDatum_mul_transpose_mem_schwartzBruhat (A : W'.Splitting W Unit) [IsBaseAdapted A]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)} (hz : IsIntMatrix SemilocalField.O z) :
    (fun w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) ↦
      stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) ∈
      schwartzBruhat {w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) | HasLeftInv wᵀ} := by sorry

open scoped Classical in

lemma homSlice_localDatum_stdColDatum (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (y : PairFock E s' u) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (x : Matrix b Unit (𝔸 E)) :
    A.homSlice U (WeilData.scaleIdele E • x)
        (localDatum W' U y (fun w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) ↦
          stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) 𝔠.readsAt.star) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource A U)).val else 0) •
        localDatum W U (realSlice A U x y)
          (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ stdColDatum 𝔠.semilocalChar z wᵀ)
            𝔠.readsAt.star := by sorry

lemma theta_zeroTerm_stdColDatum_eq_zero (U : Space E b u) {μ : NumberField.InfinitePlace E → ℤ}
    {m : Type} [Fintype m] [DecidableEq m] {u₀ : m → ℤˣ} {U₀ : Space E m u₀}
    (X : U.Splitting U₀ Unit) (𝔠 : SplitTameChar E μ) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (α β : AutChar E) (g : G E s) (h : G E u)
    (v : PairFock E s u) :
    θ (W.hom U₀) ((X.homTarget W).zeroTerm (pairWeil W U α β (g, h)
      (localDatum W U v (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦
        stdColDatum 𝔠.semilocalChar z wᵀ) 𝔠.readsAt.star))) = 0 := by sorry

lemma integral_thetaSmall_lineRadical_eq_mul_thetaSmall (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {y : PairFock E s' u}
    (hy : IsSchwartzVector y) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (g : G E s) :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      thetaSmall W' U 𝔠 y (stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI))
        (lineRadical A q * A.levi (1, g)) ∂radicalMeasure =
      (vacuumFactor (isAdapted_homSource A U)).val *
        thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar z) g := by sorry

lemma RowColExchangeIdentity.congr_second_space (U : Space E b u)
    {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (V₁ : Space E r t) {σ : b ⊕ r ≃ n}
    {x : PairFock E s t} {y : PairFock E s u} (h_rel : RowColExchangeIdentity W V U μ σ x y ℓ) :
    RowColExchangeIdentity W V₁ U μ σ x y ℓ := by sorry

lemma RowColExchangeIdentity.of_planeConstantTerm_eq (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t}
    (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} {β : Bool}
    {z : ℝ} (hz_pos : 0 < z) {C : ℝ} {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_term : ∀ 𝔠 : SplitTameChar E μ, ∃ γ ≠ (0 : ℂ),
      ‖γ‖ ^ 2 * lValueProdInt 𝔠 (card r - card n / 2) =
        C * lValueProdInt 𝔠 (card r - card n / 2 + 1) ∧
      ∀ w : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O w → ∀ g : G E s,
        planeConstantTerm 𝔠 V' A σ' x w 1 g =
          γ * thetaLarge W V 𝔠
            (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
              coneIntegrand A X μ β z x q ∂.prod .haar .haar)
            (stdRowDatum σ 𝔠.semilocalChar w) g)
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ
      (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z x q ∂.prod .haar .haar)
      (realSlice A U 0 y) ℓ := by sorry

theorem RowColExchangeIdentity.cone (U : Space E b u) {V' : Space E r' t'} (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} {ℓ : SplitTameChar E μ → ℝ}
    {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n)
    {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ} (h_rank : (card r - card n / 2 : ℤ) = z)
    {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (cone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by sorry

theorem RowColExchangeIdentity.dualCone (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ}
    (h_rank : (card r - card n / 2 : ℤ) = -(z + 1)) {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (dualCone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by sorry

lemma exists_rowColExchangeIdentity_removing_plane (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = 1 + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by sorry

end OnePlane

lemma exists_rowColExchangeIdentity_removing_planes (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W p) [IsBaseAdapted A] [Nonempty p] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = card p + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by sorry

end RemovingPlanes

end New.Exchange
