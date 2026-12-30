import Lib.Adelic.Unitary.Defs

namespace New

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

@[local simp]
def twistedNorm (τ : M → M) (p : ℕ) (δ : M) : M := ((List.range p).map fun i ↦ τ^[i] δ).prod

lemma twistedNorm_succ (τ : M → M) (p : ℕ) (δ : M) :
    twistedNorm τ (p + 1) δ = twistedNorm τ p δ * τ^[p] δ := by sorry

def IsTameAtLevel (m : R) : Prop :=
  σ m = m ∧
  (∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1) ∧
  σ ^ p = 1 ∧ 0 < p ∧
  ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal R) [Ideal.IsPrime P], (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

def IsProfiniteRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

noncomputable abbrev U.mapEnd {σ : R →+* R} (hσ : ∀ x : R, σ (star x) = star (σ x)) :
    U (1 : Matrix n n R) →* U (1 : Matrix n n R) :=
  map σ hσ (one_map_ringHom σ)

lemma twistedNorm_conj (τ : G →* G) (p : ℕ) {y : G} (hy : τ^[p] y = y) (δ : G) :
    twistedNorm τ p (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ p δ * y := by sorry

lemma twistedNorm_mem {K : Subgroup G} (τ : G → G) (p : ℕ) (hK : ∀ k ∈ K, τ k ∈ K) {δ : G}
    (hδ : δ ∈ K) : twistedNorm τ p δ ∈ K := by sorry

lemma map_twistedNorm {σ : M → M} {τ : Γ → Γ} (e : Γ →* M)
    (h_comm : ∀ δ : Γ, e (τ δ) = σ (e δ)) (p : ℕ) :
    ∀ δ : Γ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by sorry

lemma twistedNorm_succ' (δ : M) : twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) := by sorry

end TwistedNorm

section MatchingPairDefs

open Matrix U Function

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] {σ : R →+* R} [StarRing R]
  (h : ∀ (x : R), σ (star x) = star (σ x)) (q : ℕ) (u : R) (D : Subgroup Rˣ)
  (γ : U (1 : Matrix n n R)) (P z : Polynomial R) (j : A → U (1 : Matrix n n R))
  (K : Subgroup (U (1 : Matrix n n R)))

abbrev IsRootQuotient (a : Matrix n n R) : Prop := a * (z.aeval γ.val.val)ᴴ = z.aeval ↑γ

variable (n σ) in

def IsNormRoot : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : U (1 : Matrix n n R), γ.val.val.charpoly = P →
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) R), P.aeval A = 0 →
      (z.aeval A).det ∈ D.toSubmonoid.map (Units.coeHom R)) ∧
    IsRootQuotient γ (twistedNorm (Polynomial.map σ) q z) (1 + u • (γ - 1))

def IsMatchingPair (f : A → ℂ) (φ : U (1 : Matrix n n R) → ℂ) : Prop :=
  (∀ k ∈ K, ∀ δ : U 1, φ (k⁻¹ * δ * mapEnd h k) = φ δ) ∧
  ∀ P ∈ (·.val.val.charpoly) '' (j '' support f ∪ twistedNorm (mapEnd h) q '' support φ),
    P.map σ = P → ∃ z : Polynomial R,
    IsNormRoot n σ q u D P z ∧
    ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = P →
      IsRootQuotient γ (u • z) a.val →
      (∀ g : A, j g = γ → twistedNorm (mapEnd h) q a = γ → f g = φ a) ∧
      ∀ δ : U (1 : Matrix n n R), twistedNorm (mapEnd h) q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

def CocyclesSplit (τ : U (1 : Matrix n n R) → U (1 : Matrix n n R)) : Prop :=
  ∀ s ∈ K, twistedNorm τ q s = 1 → ∃ t ∈ K,
    (1 - u) • t.val.val = (1 - u) • 1 ∧ u • (t⁻¹ * s * τ t).val.val = u • 1

end MatchingPairDefs

section BaseChangePoints

open Nat Function NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : Type*} [Fintype n] [DecidableEq n] (σ : Gal(E'/E))

omit [NumberField E] [NumberField E'] [IsCMField E'] in

@[simp]
lemma below_comap (u : FinPlace E') : (u.comap σ : FinPlace E').below E = u.below E := by sorry

omit [IsCMField E'] in

lemma bijective_pow_of_ne_one_of_prime_finrank [IsGalois E E']
    [h : Fact (Module.finrank E E').Prime] {σ : Gal(E'/E)} (hσ : σ ≠ 1) :
    Bijective fun i : Fin (Module.finrank E E') ↦ σ ^ (i : ℕ) := by sorry

noncomputable def baseChangeGf [IsCMField E] : Gf E n →* Gf E' n :=
  U.map (adeleMap (algebraMap E E')) (adeleMap_star (algebraMap E E'))
    (one_map_ringHom (adeleMap (algebraMap E E')))

noncomputable abbrev galoisGf : Gf E' n →* Gf E' n := U.mapEnd (adeleMap_star σ)

end BaseChangePoints

end New
