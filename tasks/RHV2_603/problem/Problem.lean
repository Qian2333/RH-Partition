import Lib.Weil.DualPair.HolomorphicData

open NumberField Matrix Real Finset UpperHalfPlane Function Prod ComplexConjugate New Space G
  Norms.L2Operator

lemma New.Rows.exists_int_separating {n : Type} [Fintype n] [Nonempty n] {s : n → ℤˣ} {u : n → ℤ}
    (hu : HasHolGap s u 1) :
    ∃ A : ℤ, (∀ k : n, s k = 1 → u k + 1 ≤ A) ∧ ∀ k : n, s k = -1 → A ≤ u k := by sorry

lemma New.Rows.sum_filter_lt_add_one {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}
    (o_inj : Injective o) (x : n → ℝ) (k : n) :
    ∑ l : n with o l < o k + 1, x l = (∑ l : n with o l < o k, x l) + x k := by sorry

lemma New.Rows.transvection_gram {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {v : n → ℂ}
    (t : ℂ) (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) :
    (1 - t • vecMulVec v (star v) * signMatrix s)ᴴ * signMatrix s *
        (1 - t • vecMulVec v (star v) * signMatrix s) =
      signMatrix s -
        ((2 * t.re : ℝ) : ℂ) • (signMatrix s * vecMulVec v (star v) * signMatrix s) := by sorry

lemma New.Rows.exists_unitary_mul_triangular_of_pos {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {o : n → ℤ} {v : n → ℂ} {t : ℂ} {x : n → ℝ} {p : ℤ → ℝ} (o_inj : Injective o)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0)
    (hx : ∀ k : n, (x k : ℂ) = conj (v k) * (s k * v k))
    (hp : ∀ a : ℤ, p a = 1 - 2 * t.re * ∑ l : n with o l < a, x l) (p_pos : ∀ a : ℤ, 0 < p a) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - t • vecMulVec v (star v) * signMatrix s = h * b ∧
      ∀ k : n, b k k = Real.exp (((p (o k + 1)).log - (p (o k)).log) / 2) := by sorry

lemma New.Rows.sum_mul_le_of_sign_mul_nonneg {n : Type} [Fintype n] [Nonempty n] {s : n → ℤˣ}
    {u : n → ℤ} {L : n → ℝ} (hu : HasHolGap s u 1) (sum_L : ∑ k : n, L k = 0)
    (h_sign : ∀ k : n, 0 ≤ (s k : ℝ) * L k) :
    ∑ k : n, L k * u k ≤ -∑ k : n with s k = 1, L k := by sorry

lemma New.Rows.sum_mul_le_of_sign_mul_nonpos {n : Type} [Fintype n] {s : n → ℤˣ} {u : n → ℤ}
    {L : n → ℝ} {B : ℝ} (hB : ∀ k : n, |(u k : ℝ)| ≤ B) (sum_L : ∑ k : n, L k = 0)
    (h_sign : ∀ k : n, (s k : ℝ) * L k ≤ 0) :
    ∑ k : n, L k * u k ≤ -(2 * B * ∑ k : n with s k = 1, L k) := by sorry

lemma New.Rows.one_sub_mul_sum_filter_pos {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {o : n → ℤ} {x : n → ℝ} {τ : ℝ} (ho : IsPosFirstOrder s o)
    (hx : ∀ k : n, 0 ≤ (s k : ℝ) * x k) (sum_x : ∑ k : n, x k = 0)
    (hτ : τ * ∑ k : n, |x k| < 1) (a : ℤ) : 0 < 1 - τ * ∑ l : n with o l < a, x l := by sorry

lemma New.Rows.sum_log_sub_log_eq {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}
    {x : n → ℝ} {τ : ℝ} {p : ℤ → ℝ} (o_inj : Injective o)
    (hp : ∀ a : ℤ, p a = 1 - τ * ∑ l : n with o l < a, x l) (T : Finset n)
    (hT : ∀ l ∉ T, ∀ k ∈ T, o k < o l) :
    ∑ k ∈ T, ((p (o k + 1)).log - (p (o k)).log) = Real.log (1 - τ * ∑ k ∈ T, x k) := by sorry

lemma New.Rows.mul_log_sub_log_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h_mul_sub : 0 ≤ c * (b - a)) : 0 ≤ c * (b.log - a.log) := by sorry

lemma New.Rows.exists_unitary_mul_triangular {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {o u : n → ℤ} {B η y : ℝ} {v : n → ℂ} {t : ℂ} (ho : IsPosFirstOrder s o)
    (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ht : y - η = 1 - t.re * ∑ i : n, ‖v i‖ ^ 2) (hy : 1 < y)
    (hη : 0 < η) (hη' : η ≤ 2⁻¹) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - t • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √y := by sorry

lemma New.Rows.transvection_mul {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {y : n → ℂ}
    (a c : ℂ) (iso : star y ⬝ᵥ signMatrix s *ᵥ y = 0) :
    (1 - a • vecMulVec y (star y) * signMatrix s) * (1 - c • vecMulVec y (star y) * signMatrix s) =
      1 - (a + c) • vecMulVec y (star y) * signMatrix s := by sorry

lemma New.Rows.exists_unitary_mul_triangular_upperHalfPlane {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} {o u : n → ℤ} {B η : ℝ} {v : n → ℂ} {a : ℂ}
    (ho : IsPosFirstOrder s o) (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ha : a.re = 0)
    (hη_eq : η = a.im * ∑ i : n, ‖v i‖ ^ 2) (hη : 0 < η) (hη' : η ≤ 2⁻¹) (z : ℍ) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - (a * (z - .I)) • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η) := by sorry

lemma New.Rows.norm_I_le_of_periodic {f : ℍ → ℂ} {M : ℝ} (f_per : Periodic (f ∘ ofComplex) 1)
    (f_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (f_zero : IsZeroAtImInfty f) (f_bdd : ∀ z : ℍ, ‖f z‖ ≤ M) :
    ‖f UpperHalfPlane.I‖ ≤ M * Real.exp (-(2 * π)) := by sorry

structure New.Rows.IsPeak {X : Type} (F : X → ℂ) (x : X) : Prop where

  bddAbove : BddAbove (Set.range fun y : X ↦ ‖F y‖)

  half_lt : (⨆ y : X, ‖F y‖) / 2 < ‖F x‖

namespace New.Rows.IsPeak

lemma norm_le {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) (y : X) : ‖F y‖ ≤ 2 * ‖F x‖ := by sorry

lemma ne_zero {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) : F x ≠ 0 := by sorry

lemma of_norm_le {X : Type} {F : X → ℂ} {x y : X} (hx : IsPeak F x) (hxy : ‖F x‖ ≤ ‖F y‖) :
    IsPeak F y := by sorry

end New.Rows.IsPeak

lemma New.Rows.exists_isPeak {X : Type} {F : X → ℂ} {C : ℝ} (hF : ∀ x : X, ‖F x‖ ≤ C)
    (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x := by sorry

lemma New.Rows.exists_isPeak_of_mem_rapidOfLevel {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {a : 𝓞 E} {F : G E s → ℂ}
    (hF : F ∈ rapidOfLevel V a) (hF₀ : F ≠ 0) : ∃ g : G E s, IsPeak F g := by sorry

lemma New.Rows.tendsto_prod_div_sqrt_atImInfty {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → ℝ}
    (c : ι → ℝ) (hη : ∀ i : ι, 0 < η i) :
    Filter.Tendsto (fun z : ℍ ↦ ∏ i : ι, c i / √(1 + z.im * η i)) atImInfty (nhds 0) := by sorry

lemma New.Rows.norm_le_of_transvection_invariant {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : GInf E s → ℂ} {A C : ℝ} {a : InfinitePlace E → ℂ} {y : InfinitePlace E → n → ℂ}
    {t : GInf E s} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (h_hol : IsHolOfWeight s o u F) (le_sup : ∀ h : GInf E s, ‖F h‖ ≤ C) (C_pos : 0 < C)
    (re_eq : ∀ w : InfinitePlace E, (a w).re = 0)
    (iso : ∀ w : InfinitePlace E, star (y w) ⬝ᵥ signMatrix s *ᵥ y w = 0)
    (η_pos : ∀ w : InfinitePlace E, 0 < (a w).im * ∑ i : n, ‖y w i‖ ^ 2)
    (η_sum : A * ∑ w : InfinitePlace E, (a w).im * ∑ i : n, ‖y w i‖ ^ 2 ≤ 1)
    (t_eq : ∀ w : InfinitePlace E,
      ((t w : USign s) : Matrix n n ℂ) =
        1 - a w • vecMulVec (y w) (star (y w)) * signMatrix s)
    (t_fix : ∀ h : GInf E s, F (t * h) = F h) :
    ‖F 1‖ ≤ C * exp (2 + -(2 * π)) := by sorry

lemma New.Rows.ofMatrix_transvection_mem_Gamma {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (y : n → E) (p : E)
    {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p • vecMulVec (V.vecAtPoint y) (star (V.vecAtPoint y)) * stdForm E s) :
    ofMatrix m hm ∈ V.Γ := by sorry

lemma New.Rows.ofMatrix_transvection_snd_mem_principalLevel {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {Y : n → 𝔸 E} {p : 𝓞 E} (hY : ∀ i : n, (Y i).2 ∈ Ô E)
    {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p.val • vecMulVec Y (star Y) * stdForm E s) :
    (ofMatrix m hm).2 ∈ principalLevel n p := by sorry

theorem New.Rows.IsPeak.le_firstMinimum {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ}
    {u : InfinitePlace E → n → ℤ} {F : G E s → ℂ} {g : G E s} (hg : IsPeak F g) (A A' : ℝ)
    {p : 𝓞 E} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A) (hA' : 1 ≤ A')
    (hp : star p = -p) (hp_im : ∀ w : InfinitePlace E, (Φ w p.val).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.Γ, ∀ x : G E s, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalLevel n p, ∀ x : G E s, F (x * (1, k)) = F x)
    (h_hol : IsAdelicHol o u F) : (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum := by sorry

