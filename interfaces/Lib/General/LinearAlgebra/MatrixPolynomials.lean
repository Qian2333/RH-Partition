import Lib.GaloisRep.BaseChange.Defs

section LetterMinor

open Matrix MvPolynomial

variable {Φ : Type*} {l : Type*} {n n' : Type*} [Fintype l] [DecidableEq l]

noncomputable def New.Rows.variableMinor (τ : Φ) (i : l → n') (j : l → n) :
    MvPolynomial (Φ × n' × n) ℂ :=
  (of fun a b : l ↦ (X (τ, i a, j b) : MvPolynomial (Φ × n' × n) ℂ)).det

@[simp↓]
lemma New.Rows.variableMinor_ne_zero (τ : Φ) (i : l → n') (j : l → n) (hi : i.Injective)
    (hj : j.Injective) : variableMinor τ i j ≠ 0 := by sorry

end LetterMinor

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Group G] [Fintype n] [DecidableEq n]

def New.IsTraceNondeg (r : G →* GL n k) : Prop :=
  ∀ x ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix n n k)),
    (∀ g : G, (x * r g).trace = 0) → x = 0

def New.HasNoSmallRelations {n : ℕ} (e : Fin n → ℤ) : Prop :=
  ∀ d : ℕ, d ≤ (n + 1) ^ 2 → {α : Fin n →₀ ℕ | Finsupp.degree α = d}.InjOn (Finsupp.weight e)

lemma New.det_eval_eq_zero_iff_not_linearIndependent {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by sorry

end TraceFormDefs

namespace New

open Matrix Polynomial GeneralLinearGroup Finset Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

lemma star_aeval {A : Type*} [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
    (x : A) (q : R[X]) : star (aeval x q) = aeval (star x) (q.map (starRingEnd R)) := by sorry

lemma map_aeval_matrix (ψ : R →+* S) (Y : Matrix n n R) (z : R[X]) :
    (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ) := by sorry

lemma twistedNorm_map_eq_prod {σ : R →+* R} (p : ℕ) (z : R[X]) :
    twistedNorm (Polynomial.map σ) p z = ∏ i ∈ range p, z.map (σ ^ i) := by sorry

lemma aeval_semiconj [DecidableEq m] {y : Matrix m m R} (h_semiconj : c * x = y * c) (q : R[X]) :
    c * aeval x q = aeval y q * c := by sorry

lemma commute_conjTranspose_aeval [StarRing R] (x : Matrix n n R) [IsStarNormal x] {w z : R[X]} :
    Commute (aeval x w)ᴴ (aeval x z) := by sorry

lemma charpoly_dvd_charpoly_aeval_comp (q : R[X]) : Y.charpoly ∣ (aeval Y q).charpoly.comp q := by sorry

lemma isUnit_aeval_iff_isCoprime {z : R[X]} : IsUnit (aeval Y z) ↔ IsCoprime Y.charpoly z := by sorry

lemma exists_gl_map_eq_of_fixed (hψ_inj : Function.Injective ψ)
    (h_fixed : ∀ x : S, σ x = x → x ∈ ψ.range) {g : GL n S} (hg : g.map σ = g) :
    ∃ k : GL n R, GeneralLinearGroup.map ψ k = g := by sorry

@[simp]
lemma twistedNorm_diagGL {σ : R →+* R} (d : n → Rˣ) (p : ℕ) :
    ((twistedNorm (GeneralLinearGroup.map σ) p (diagGL d) : GL n R) : Matrix n n R) =
      diagonal fun i : n ↦ ∏ l ∈ range p, (σ ^ l) (d i : R) := by sorry

end New
