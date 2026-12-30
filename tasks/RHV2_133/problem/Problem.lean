import Lib.General.LinearAlgebra.MatrixPolynomials

section TameDescent

open Matrix Finset Filter Subgroup Nat Function Ideal Quotient MulEquiv Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

lemma IsTameAtLevel.apply_eq_self (h_tame : IsTameAtLevel σ p m) : σ m = m := by sorry

lemma IsTameAtLevel.exists_dvd_sum_sub_one (h_tame : IsTameAtLevel σ p m) :
    ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 := by sorry

lemma IsTameAtLevel.pow_eq_one (h_tame : IsTameAtLevel σ p m) : σ ^ p = 1 := by sorry

lemma IsTameAtLevel.pos (h_tame : IsTameAtLevel σ p m) : 0 < p := by sorry

lemma IsTameAtLevel.mem_of_forall_sub_mem (h_tame : IsTameAtLevel σ p m) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 p) (P : Ideal R) [P.IsPrime] (h_triv : ∀ y : R, (σ ^ i) y - y ∈ P) :
    m ∈ P := by sorry

@[to_additive fixed_sum
]
lemma map_prod_range_eq_self_of_periodic {M : Type*} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
    (h_period : a p = a 0) (h_succ : ∀ i : ℕ, a (i + 1) = τ (a i)) :
    τ (∏ i ∈ range p, a i) = ∏ i ∈ range p, a i := by sorry

lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by sorry

lemma isTameAtLevel_gal {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K))
    [Finite Gal(L/K)] :
    IsTameAtLevel (R := L) σ (orderOf σ) 1 := by sorry

lemma isTameAtLevel_one : IsTameAtLevel 1 1 m := by sorry

lemma IsTameAtLevel.of_sq_eq_one_of_isUnit_sub (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) :
    IsTameAtLevel σ 2 m := by sorry

lemma isFixedPt_prod_range_pow_apply (hσ : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) := by sorry

lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := by sorry

lemma IsProfiniteRing.of_retract (hR : IsProfiniteRing R) (i : B →+ R) (r : R →+ B)
    (hri : ∀ x : B, r (i x) = x) : IsProfiniteRing B := by sorry

omit [DecidableEq n] in

lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by sorry

lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by sorry

lemma IsTameAtLevel.of_semiconj (h_tame : IsTameAtLevel σ p m) (f : R →+* B) (hf : Semiconj f σ θ)
    (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) := by sorry

lemma span_natCast_le_comap (σ : R →+* R) (N : ℕ) : span {(N : R)} ≤ (span {(N : R)}).comap σ := by sorry

def quotientNatMap (σ : R →+* R) (N : ℕ) : R ⧸ span {(N : R)} →+* R ⧸ span {(N : R)} :=
  quotientMap (span {(N : R)}) σ (span_natCast_le_comap σ N)

private lemma quotientNatMap_mk (σ : R →+* R) (N : ℕ) (x : R) :
    quotientNatMap σ N (mk (span {(N : R)}) x) = mk (span {(N : R)}) (σ x) := by sorry

lemma IsProfiniteRing.exists_algHom_semiconj (hR : IsProfiniteRing R) (σ : R →+* R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ := by sorry

lemma IsProfiniteRing.finite_quotient_natCast (hR : IsProfiniteRing R) {N : ℕ} (hN : N ≠ 0) :
    Finite (R ⧸ span {(N : R)}) := by sorry

lemma isTameAtLevel_quotientNatMap (h_tame : IsTameAtLevel σ p m) (N : ℕ) :
    IsTameAtLevel (quotientNatMap σ N) p (mk (span {(N : R)}) m) := by sorry

lemma IsTameAtLevel.exists_algHom_semiconj_quotientNatMap (h_tame : IsTameAtLevel σ p m)
    (hR : IsProfiniteRing R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ ∧
      ∀ N : ℕ, Finite (R ⧸ span {((N ! : ℕ) : R)}) ∧
        IsTameAtLevel (quotientNatMap σ N !) p (mk (span {((N ! : ℕ) : R)}) m) := by sorry

lemma IsTameAtLevel.exists_smul_mem_span_fixedPoints (h_tame : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) := by sorry

lemma IsTameAtLevel.exists_fixed_separating (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) {d : R} (hd : m ∣ 1 - d) {M : Ideal R}
    (hM : ∀ i : ℕ, (σ ^ i) d ∈ M) :
    ∃ N : R,
      σ N = N ∧
      m ∣ N ∧
      Ideal.Quotient.mk M N = 1 ∧
      ∀ P : Ideal R, P.IsPrime → d ∉ P → N ∈ P := by sorry

lemma IsTameAtLevel.exists_fixed_det_notMem (h_tame : IsTameAtLevel σ p m) {c : Matrix n n R}
    {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v)
    (P : Ideal R) [P.IsPrime] (hm : m ∉ P) : ∃ v : Matrix n n R, τ v = v ∧ v.det ∉ P := by sorry

lemma IsTameAtLevel.exists_fixed_eq_one_add_smul (h_tame : IsTameAtLevel σ p m)
    {c Y : Matrix n n R} (hY : c = 1 + m • Y) {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v) :
    ∃ g : Matrix n n R, τ g = g ∧ ∃ W : Matrix n n R, g = 1 + m • W := by sorry

lemma IsTameAtLevel.hilbert90_gl_of_isArtinianRing (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) (c : GL n R) {Y : Matrix n n R} (hY : c.val = 1 + m • Y)
    (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by sorry

lemma IsTameAtLevel.hilbert90_gl (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by sorry

lemma IsTameAtLevel.hilbert90_unit (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x) (hx_one : m ∣ x - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by sorry

lemma IsTameAtLevel.exists_norm_of_finite (h_tame : IsTameAtLevel σ p m) [Finite R] (hx : IsUnit x)
    (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by sorry

lemma IsTameAtLevel.exists_prod_range_pow_apply_eq (h_tame : IsTameAtLevel σ p m)
    (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x) (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by sorry

end New

end TameDescent
