import Lib.DiscreteSeries.Holomorphic.ModelFunction
import Lib.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
import New.OneLift.ComparisonOperator.ExchangeData

section FockCoeffDecay

open MeasureTheory Real Fintype MvPolynomial Matrix.Norms.L2Operator New.Heisenberg IsVacuum Rep
  WithLp

lemma New.Fock.norm_sq_le_norm_sq_add_norm_mulVec_add_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ε : ι → ℤˣ} (σ : USign (n := ι) ε) (x y : ι → ℂ) :
    ‖toLp 2 y‖ ^ 2 ≤ 2 * ‖(σ : Matrix ι ι ℂ)‖ ^ 2 *
      (‖toLp 2 x‖ ^ 2 + ‖toLp 2 ((σ : Matrix ι ι ℂ).mulVec x) + toLp 2 y‖ ^ 2) := by sorry

theorem New.Fock.norm_fockInner_realHeisenbergOp_le {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    {ε : ι → ℤˣ} {P : MvPolynomial ι ℂ} {v : fockSpace ε} {y : ι → ℂ} (σ : USign (n := ι) ε)
    (hv : v = polyVector ε P) {d A n : ℕ}
    (hP : ∀ (c : ℝ) (x : ι → ℂ), eval (c • x) P = c ^ d * eval x P) (hA : d + card ι ≤ A)
    (hy : 0 < ‖toLp 2 y‖) :
    ‖fockInner v (realHeisenbergOp y (realWeil σ v))‖ ≤
      ‖(σ : Matrix ι ι ℂ)‖ ^ (card ι + 2 * n) * (fockInner v v).re * (4 * (A + n)) ^ n *
        ‖toLp 2 y‖⁻¹ ^ (2 * n) := by sorry

end FockCoeffDecay

namespace New.Rows

open NumberField Matrix ComplexConjugate Fock WeilData Norms.L2Operator Fintype Space G
  EuclideanSpace Complex BigOperators Modulus Finset Prod Set AddChar Circle

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
  {S : Space E n s} (T : Space E n' s')

theorem firstMinimum_mul_le_hom [Nonempty n] [Nonempty n']
    {S : Space E n s} (T : Space E n' s') {N : ℕ} [NeZero N]
    (hN_mem : ↑N ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum / (shortBasisConst E n N * Fintype.card n' * Fintype.card n) ≤
      (S.hom T).firstMinimum := by sorry

variable [WeilData E]

lemma dataInner_traceChar {𝔪 : Modulus E} (t : Matrix n n' 𝔪.ResidueRing)
    (v w : fockSpace (realSigns E (homSigns s s'))) (z : n' × n → 𝔸 E) :
    (S.hom T).dataInner (modDatum S T 𝔪 (traceChar t) v)
        ((S.hom T).ϱ z (modDatum S T 𝔪 (traceChar t) w)) =
      𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord z) *
        (fockInner v (realHeisenbergOp (realCoord z) w) * vacuumFn (finVec (finCoord z))) := by sorry

omit [WeilData E] in

lemma norm_pairHomInf_le_mul (u : GInf E s) (u' : GInf E s') :
    ‖(pairHomInf (u, u') :
        Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ≤
      maxOpNorm u * maxOpNorm u' := by sorry

lemma le_norm_realCoord {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖ := by sorry

lemma le_norm_realCoord_sub {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y z : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hz_mem : c • z ∈ V.baseLattice) (hyz : y ≠ z) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y)) -
      WithLp.toLp 2 (realCoord (V.vecAtPoint z))‖ := by sorry

lemma tsum_inv_norm_realCoord_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {q : ℕ} (hq : Fintype.card (InfinitePlace E × ι) < q) :
    (∀ y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖) ∧
    Summable (fun y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0} ↦
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q)) ∧
    ∑' y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) := by sorry

open scoped Classical in

lemma sum_dataInner_traceChar_div_card {𝔪 : Modulus E} (p : G E (homSigns s s'))
    (v w : fockSpace (realSigns E (homSigns s s'))) (y : n' × n → E) :
    let x : n' × n → 𝔸 E := ((S.hom T).move p).vecAtPoint y
    (∑ t : Matrix n n' 𝔪.ResidueRing,
        (S.hom T).dataInner ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v))
          ((S.hom T).ϱ ((S.hom T).vecAtPoint y)
            ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) w)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) =
      if ∃ hx : ∀ i : n' × n, finCoord x i ∈ Ô E,
          ∀ i : n' × n, 𝔪.reduction ⟨finCoord x i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord x) w) *
          ψf E ((traceOne * j / 2 : E) * ∑ i : n' × n, star (x i).2 * (x i).2)
      else 0 := by sorry

lemma modKernel_expect_traceChar {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') (g : G E s) (h : G E s')
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (u : GInf E s) (u' : GInf E s') :
    modKernel S T a b 𝔪 (𝔼 t : Matrix n n' 𝔪.ResidueRing,
        conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t) Q
        (g * (u, 1)) (h * (u', 1)) =
      (∑ t : Matrix n n' 𝔪.ResidueRing, (S.hom T).θ ((S.hom T).ω (G.onHom (g, h))
          (modDatum S T 𝔪 (traceChar t) (realPairWeil γ γ' (u, u') v))) *
        conj ((S.hom T).θ ((S.hom T).ω (G.onHom (g, h)) (modDatum S T 𝔪 (traceChar t) v)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) := by sorry

theorem exists_norm_modKernel_sub_fockInner_le [Nonempty n] [Nonempty n']
    {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E} {g : G E s}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') {c : E} (hc_ne : c ≠ 0)
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) (h : G E s') (m : ℝ)
    (q : ℕ) (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤
      √(2 * Real.pi * (Φ w j).im) * ((S.move g).hom (T.move h)).firstMinimum)
    (hq : Fintype.card (InfinitePlace E × n' × n) < q)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (d : ℕ)
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x) :
    ∃ Ψ : Matrix n' n 𝔪.ResidueRing → ℂ, ∀ (u : GInf E s) (u' : GInf E s'),
      ‖modKernel S T a b 𝔪 Ψ Q (g * (u, 1)) (h * (u', 1)) -
          fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
        maxOpNorm u' ^ (3 * q) * (100 * (d + 2 * q) / m ^ 2) ^ q * ‖fockInner v v‖ *
          maxOpNorm u ^ (3 * q) := by sorry

end New.Rows

section Isolation

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField

namespace New.Rows

@[bound] theorem one_le_maxOpNorm {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} (h : GInf E s) : 1 ≤ maxOpNorm h := by sorry

end New.Rows

namespace New.Data

open Rows DiscreteSeries

lemma eight_mul_pow_mul_two_pow_le {P : Parameters} (D : Data P) {n L : ℕ} (hn : n ≤ D.t)
    (hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t) :
    (8 * (2000 * (n + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) : ℝ) ≤
      2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by sorry

lemma two_pow_mul_pow_f_le_b_pow_nStar {P : Parameters} (D : Data P) :
    2 ^ (6 * nStar D) * (2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) ^ D.f ≤ D.b ^ nStar D := by sorry

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {o : n → ℤ} {u u' : D.Φ → n → ℤ}

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

omit [DecidableEq n] [Nonempty n] in

lemma two_mul_card_pow_three_le_nStar (h_rank : card n ≤ D.t) : 2 * card n ^ 3 ≤ nStar D := by sorry

omit [DecidableEq n] in

lemma eight_mul_card_sq_lt : 8 * card n ^ 2 < 10 * card n ^ 3 := by sorry

lemma hasLargeGap_and_dsCoeff_eq_holMinors (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    {v : n → ℤ} (hv_dom : IsKDominant s o v) (hv_gap : HasHolGap s v (300 * nStar D)) :
    let l : HCParam s := 2 * v + twoRho (-o) ⊤
    l.HasLargeGap (8 * nStar D) ∧ ∀ g : USign s, l.dsCoeff g = holMinors s v g := by sorry

lemma integrable_tail_and_integral_le (h_rank : card n ≤ D.t) {v : n → ℤ} {l : HCParam s}
    {gap : ℕ} (hl : l = 2 * v + twoRho (-o) ⊤) (hl_gap : l.HasLargeGap gap)
    (hv_le : ∀ i : n, |(v i : ℝ)| ≤ 5 * D.b) :
    let tail (g : USign s) : ℝ := l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
    Integrable tail ∧ ∫ g : USign s, tail g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by sorry

lemma norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D)) (h : GInf D.E s) :
    ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) := by sorry

lemma integrable_norm_holMinorsPi_mul_pow (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable fun h : GInf D.E s ↦ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) := by sorry

omit [Nonempty n] in

lemma integral_norm_holMinorsPi_sq_eq_inv_prod {l : D.Φ → HCParam s}
    (hl_coeff : ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g) :
    ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 = (∏ τ : D.Φ, (l τ).formalDegree)⁻¹ := by sorry

lemma integral_norm_holMinorsPi_sq_pos (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by sorry

theorem integral_norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 ∧
    Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
    ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by sorry

theorem integrable_mul_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {A : GInf D.E s → ℂ} {C : ℝ} (hA : Continuous A)
    (hA_le : ∀ h : GInf D.E s, ‖A h‖ ≤ C * maxOpNorm h ^ (6 * nStar D)) :
    Integrable (A * holMinorsPi s u') ∧
    ‖∫ h : GInf D.E s, A h * holMinorsPi s u' h‖ ≤
      C * D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by sorry

theorem integrable_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable (holMinorsPi s u) := by sorry

lemma norm_integral_mul_holMinorsPi_mul_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {W K K' K₀ : GInf D.E s → ℂ} {M δ : ℝ} (hW : Continuous W) (hK : Continuous K)
    (hK' : Continuous K') (hW_le : ∀ h : GInf D.E s, ‖W h‖ ≤ M)
    (hK_close : ∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (hK'_close : ∀ h : GInf D.E s, ‖K' h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (h_orth : ∫ h : GInf D.E s, W h * K' h * holMinorsPi s u' h = 0)
    (h_int : Integrable fun h : GInf D.E s ↦ (K * holMinorsPi s u') h * W h) :
    ‖∫ h : GInf D.E s, (K * holMinorsPi s u') h * W h‖ ≤
      2 * δ * M * D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by sorry

omit [Nonempty n] in

lemma integral_mul_norm_apply_one_mul_le (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) {f : GInf D.E s → ℂ} (hf : IsHolOfWeight s o u f)
    {W : UnitAddCircle → GInf D.E s → ℂ} {c : ℂ} {B : ℝ} (hc : c ≠ 0)
    (hW_mean : ∀ h : GInf D.E s,
      ∫ θ : UnitAddCircle, W θ h = starRingEnd ℂ (holMinorsPi s u h * c))
    (h_int : Integrable (Function.uncurry fun (θ : UnitAddCircle) (h : GInf D.E s) ↦ f h * W θ h)
      (volume.prod volume))
    (h_le : ∀ θ : UnitAddCircle, Integrable (fun h : GInf D.E s ↦ f h * W θ h) →
      ‖∫ h : GInf D.E s, f h * W θ h‖ ≤ B) :
    (∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2) * ‖f 1‖ * ‖c‖ ≤ B := by sorry

theorem norm_apply_one_le_of_forall_isPeak (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {F : New.G D.E s → ℂ} {z : New.G D.E s} {K₀ : GInf D.E s → ℂ} {C δ : ℝ}
    (hF : Continuous F) (hF_hol : IsAdelicHol o u F) (hz : IsPeak F z)
    (hK₀_le : ∀ h : GInf D.E s, ‖K₀ h‖ ≤ C)
    (h_orth : ∀ x : New.G D.E s, IsPeak F x → ∃ K : GInf D.E s → ℂ,
      IsHolOfWeight s o (u - u') K ∧
      (∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h : GInf D.E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) :
    ‖K₀ 1‖ ≤ (4 * D.b ^ nStar D + 1) * δ := by sorry

end New.Data

end Isolation
