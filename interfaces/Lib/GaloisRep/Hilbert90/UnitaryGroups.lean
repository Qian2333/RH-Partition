import Lib.GaloisRep.Hilbert90.TameActions

section UnitaryHilbert90

open Matrix Polynomial AdjoinRoot Finset Ideal New.U RingHom

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n] [StarRing O] {τ : O →+* O} {p : ℕ}

omit [StarRing O] in

lemma exists_adjoinRoot_map_comp {Q : O[X]} (g : O →+* O) (s : O[X]) (hs : Q ∣ (Q.map g).comp s) :
    ∃ θ : AdjoinRoot Q →+* AdjoinRoot Q, ∀ q : O[X],
      θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q ((q.map g).comp s) := by sorry

omit [StarRing O] in

private lemma aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq {A : Type*} [Ring A] [Algebra O A]
    {m : O} {Q a w : O[X]} (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1) {B C : A}
    (hB : Q.aeval B = 0) (hC : C * (1 + m • B) ^ k = (-1) ^ k * B) :
    (X * (-w) ^ k).aeval B = C := by sorry

omit [StarRing O] in

private lemma iterate_mk_eq_mk_map_pow {Q : O[X]} {θ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ)) (i : ℕ) (q : O[X]) :
    θ^[i] (mk Q q) = mk Q (q.map (τ ^ i)) := by sorry

omit [StarRing O] in

private lemma isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map {Q : O[X]}
    {θ : AdjoinRoot Q →+* AdjoinRoot Q} (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ)) {x : O}
    (h_tame : IsTameAtLevel τ p x) : IsTameAtLevel θ p (AdjoinRoot.of Q x) := by sorry

private lemma dvd_map_comp_X_mul_neg_pow_of_charpoly_eq {Y : Matrix n n O} {m : O} {Q a w : O[X]}
    (hQ : Y.charpoly = Q) (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) :
    Q ∣ (Q.map (starRingEnd O)).comp (X * (-w) ^ k) := by sorry

private lemma commute_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hm : τ m = m)
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) : Commute θ ρ := by sorry

private lemma sq_eq_one_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hk : k ≤ 1)
    (hm_star : star m = m) {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) : ρ ^ 2 = 1 := by sorry

private lemma exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm : τ m = m) {Q w : O[X]} (h_prof : IsProfiniteRing (AdjoinRoot Q))
    {k : ℕ} (hk : k ≤ 1) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) (h_comm : Commute θ ρ) (hρ_sq : ρ ^ 2 = 1) :
    ∃ (y : O[X]) (g : AdjoinRoot Q), mk Q (y.map τ) = mk Q y ∧
      g = mk Q (1 + m • (X ^ (1 - k) * y)) ∧ θ g = g ∧ IsUnit g ∧
      g ^ (1 - k) * (1 + mk Q (C m) * mk Q X) * ρ g = g ^ k := by sorry

universe w in

structure IsTwistedRoot (τ : O →+* O) (p : ℕ) (m : O) (k : ℕ) {A : Type w} [Ring A] [StarRing A]
    [Algebra O A] (B : A) (y z z' : O[X]) : Prop where

  aeval_map_eq : (y.map τ).aeval B = y.aeval B

  aeval_mul_eq_one : IsTameAtLevel τ p m → aeval B ((1 + m • z') * (1 + m • z)) = 1

  aeval_twistedNorm_eq : IsTameAtLevel τ p m →
    aeval B (twistedNorm (Polynomial.map τ) p (1 + m • z)) = aeval B (1 + m • (X ^ (1 - k) * y))

  pow_mul_star_eq_pow : star B * (1 + m • B) ^ k = (-1) ^ k * B →
    aeval B (1 + m • (X ^ (1 - k) * y)) ^ (1 - k) * (1 + m • B) *
      star (aeval B (1 + m • (X ^ (1 - k) * y))) = aeval B (1 + m • (X ^ (1 - k) * y)) ^ k

universe w in

lemma exists_isTwistedRoot_of_charpoly_eq (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {Y : Matrix n n O} (hm_star : star m = m)
    (hm : τ m = m) {Q : O[X]} (hQ : Y.charpoly = Q) (hQτ : Q.map τ = Q) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) (hY_unit : IsUnit (1 + m • Y)) :
    ∃ y z z' : O[X], ∀ ⦃A : Type w⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      Q.aeval B = 0 → IsTwistedRoot τ p m k B y z z' := by sorry

lemma exists_fixed_orthonormal_frame (hO : IsProfiniteRing O) {c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    {h : Matrix n n O} (hh_unit : IsUnit h) (h_herm : hᴴ = h) (h_fixed : h.map τ = h) :
    ∃ g W : Matrix n n O, g = 1 + W * (h - 1) ∧ g.map τ = g ∧ gᴴ * h * g = 1 := by sorry

lemma unitary_hilbert90_at_level (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) (s : U (1 : Matrix n n O)) {Y : Matrix n n O}
    (hm_star : star m = m) (h_tame : IsTameAtLevel τ p m) (hs : (s : Matrix n n O) = 1 + m • Y)
    (hs_norm : ((twistedNorm (mapEnd hτ) p s : U (1 : Matrix n n O)) : Matrix n n O) = 1) :
    ∃ (g : U (1 : Matrix n n O)) (W : Matrix n n O),
      s * mapEnd hτ g = g ∧ (g : Matrix n n O) = 1 + m • W := by sorry

end New

end UnitaryHilbert90

section IdeleHilbert90

open AlgEquiv Valued

namespace New

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

lemma adeleMap_gal_pow (i : ℕ) :
    adeleMap (σ : L →+* L) ^ i = adeleMap (↑(σ ^ i) : L →+* L) := by sorry

lemma exists_dvd_dvd_mul_adeleMap_eq {a b : 𝔸f L} (ha : u * adeleMap (σ : L →+* L) a = a)
    (hb : u * adeleMap (σ : L →+* L) b = b) :
    ∃ c : 𝔸f L, c ∣ a ∧ c ∣ b ∧ u * adeleMap (σ : L →+* L) c = c := by sorry

lemma hilbert90_finite_idele [NumberField K]
    (hu : ∏ i ∈ Finset.range (orderOf σ), adeleMap (↑(σ ^ i) : L →+* L) u = 1) :
    ∃ c : 𝔸f L, IsUnit c ∧ u * adeleMap (σ : L →+* L) c = c := by sorry

end New

end IdeleHilbert90
