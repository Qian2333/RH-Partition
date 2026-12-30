import Lib.General.Groups.CongruenceSubgroups

section PowerSums

open Matrix Polynomial IsAlgClosed

namespace New

variable {k n : Type*} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] (A : Matrix n n k)

lemma det_aeval_neg_eq_prod_roots (q : k[X]) :
    (aeval (-A) q).det = (A.charpoly.roots.map fun a : k ↦ q.eval (-a)).prod := by sorry

lemma trace_pow_eq_sum_roots (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map fun a : k ↦ a ^ m).sum := by sorry

lemma charpoly_eq_mul_of_trace_pow_add [CharZero k] {r ι : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r k} (S : Finset ι) (α : ι → k)
    (h_trace : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace + ∑ e ∈ S, α e ^ m) :
    A.charpoly = B.charpoly * ∏ e ∈ S, (X - C (α e)) := by sorry

end New

end PowerSums

lemma New.det_one_sub_smul_eq_prod_roots_of_isAlgClosed {k ι : Type*} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] (N : Matrix ι ι k) (c : k) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : k ↦ 1 - c * x).prod := by sorry

lemma New.det_one_sub_smul_eq_prod_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ)
    (c : ℂ) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : ℂ ↦ 1 - c * x).prod := by sorry

lemma New.trace_eq_rank_of_isIdempotentElem {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    {p : Matrix n n k} (hp : IsIdempotentElem p) : p.trace = p.rank := by sorry

section CommonEigenvectors

lemma New.exists_antitone_of_swap {α : Type*} {N : ℕ} [LinearOrder α] (f : Fin N → α)
    (P : Equiv.Perm (Fin N) → Prop) (h_exists : ∃ σ : Equiv.Perm (Fin N), P σ)
    (h_swap : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N), i ⋖ j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm (Fin N), P σ ∧ Antitone (f ∘ σ) := by sorry

open Finsupp LieModule LieSubalgebra Module Submodule LinearMap

variable {k W : Type*} {ι : Sort*} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W]
  (φ : ι → End k W) {S : Submodule k W} [Module.Finite k S]

lemma New.exists_eigenvector_of_commute (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U : Submodule k S} (hU_ne : U ≠ ⊤) :
    ∃ χ : ι → k,

      ¬(⨅ m : ι, End.maxGenEigenspace (restrict (φ m) (hS m)) (χ m) ≤ U) ∧

      ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = χ m • x := by sorry

lemma New.exists_eigenvector_of_functional (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {η : ι → k} (l : W →ₗ[k] k)
    (hl_ne : ¬S ≤ l.ker) (hl : ∀ (m : ι) (x : W), l (φ m x) = η m * l x) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = η m • x := by sorry

lemma New.Variety.exists_words_comb_eq_zero [Module.Finite k W] {α : Type*}
    (Φ : List α → End k W) (mul_word : ∀ (s : α) (L : List α), Φ [s] * Φ L = Φ (L ++ [s]))
    (h_comm : ∀ s t : α, Commute (Φ [s]) (Φ [t])) {η : α → k}
    (no_eigen : ∀ x : W, (∀ s : α, Φ [s] x = η s • x) → x = 0) :
    ∃ f : List α →₀ k,
      f.sum (fun (L : List α) (a : k) ↦ a * (L.map η).prod) = 1 ∧
      f.sum (fun (L : List α) (a : k) ↦ a • Φ L) = 0 := by sorry

lemma New.exists_eigencharacter_of_ne_bot {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : S ≠ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x := by sorry

lemma New.exists_eigencharacter {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : ¬S ≤ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x := by sorry

end CommonEigenvectors

section EigensystemTransfer
open Module End LinearMap Submodule

namespace New

variable {V V' I I' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

lemma trace_restrict_ne_zero {p : Submodule ℂ V} [FiniteDimensional ℂ p] {b : End ℂ V} {c : ℂ}
    (hc : c ≠ 0) (hp_ne : p ≠ ⊥) (hp_le : p ≤ maxGenEigenspace b c)
    (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace ℂ p (restrict b h_stable) ≠ 0 := by sorry

lemma eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace {f : End ℂ V} {μ ν : ℂ} (hne : μ ≠ ν)
    {N : ℕ} {v : V} (hμ : ((f - μ • 1) ^ N) v = 0) (hν : v ∈ maxGenEigenspace f ν) : v = 0 := by sorry

lemma trace_mul_mul_eq_of_mul_eq_mul {f g s u : End ℂ V} (hs : s * f = g * s) (hu : Commute u g) :
    trace ℂ V (f * (u * s)) = trace ℂ V (g * (u * s)) := by sorry

lemma exists_pow_sub_smul_mul_eq_zero_of_commute {R : Type*} {κ : Sort*} [Ring R] [Algebra ℂ R]
    {S : Submodule ℂ R} [FiniteDimensional ℂ S] {G : κ → R}
    (hG_comm : ∀ a a' : κ, Commute (G a) (G a')) (hG_maps : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S)
    {τ : S →ₗ[ℂ] ℂ} (hτ : τ.ker ≠ ⊤) :
    ∃ (χ : κ → ℂ) (z : S), τ z ≠ 0 ∧ ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : R) = 0 := by sorry

lemma exists_eigenvector_mem_range_of_commute [FiniteDimensional ℂ V'] {A' : I' → End ℂ V'}
    (hA' : ∀ a b : I', Commute (A' a) (A' b)) {f : End ℂ V'} (hf : ∀ a : I', Commute f (A' a))
    (hf_ne : f ≠ 0) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ ∀ a : I', A' a (f v) = Θ a • f v := by sorry

lemma apply_mem_iInf_maxGenEigenspace_of_commute {f : I → End ℂ V} {g : End ℂ V}
    (hg : ∀ a : I, Commute g (f a)) (θ : I → ℂ) (v : V)
    (hv : v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by sorry

lemma apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict {p : Submodule ℂ V}
    {f : I → End ℂ V} {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p)
    (hg_maps : ∀ v ∈ p, g v ∈ p)
    (h_comm : ∀ a : I, Commute (g.restrict hg_maps) ((f a).restrict (hf_maps a))) (θ : I → ℂ)
    (v : V) (hv : v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by sorry

lemma trace_restrict_iInf_maxGenEigenspace_ne_zero {p : Submodule ℂ V} {f : I → End ℂ V}
    {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p) (hg_maps : ∀ v ∈ p, g v ∈ p) (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a),
      g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) (g.restrict h_stable) ≠ 0)
    (h_stable_restrict : ∀ v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a),
      g.restrict hg_maps v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)) :
    trace ℂ ↥(⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a))
      ((g.restrict hg_maps).restrict h_stable_restrict) ≠ 0 := by sorry

def traceIdentityMultipliers {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (A : J → End ℂ W) (A' : J' → End ℂ W') (s : End ℂ W') (c : ℂ)
    (Q : Set (End ℂ W × End ℂ W')) : Submodule ℂ (End ℂ W × End ℂ W') where
  carrier := {z : End ℂ W × End ℂ W' |
    (∀ a : J, Commute z.1 (A a)) ∧ (∀ a : J', Commute z.2 (A' a)) ∧
    ∀ t ∈ Q, (∀ a : J', Commute t.2 (A' a)) →
      trace ℂ W' (z.2 * t.2 * s) = c * trace ℂ W (z.1 * t.1)}
  zero_mem' := by simp
  add_mem' := fun ⟨hx, hy, htr⟩ ⟨hx', hy', htr'⟩ ↦
    ⟨fun a ↦ (hx a).add_left (hx' a), fun a ↦ (hy a).add_left (hy' a), fun t ht ht_comm ↦ by
      simp [add_mul, mul_add, htr t ht ht_comm, htr' t ht ht_comm]⟩
  smul_mem' := fun r _ ⟨hx, hy, htr⟩ ↦
    ⟨fun a ↦ (hx a).smul_left r, fun a ↦ (hy a).smul_left r, fun t ht ht_comm ↦ by
      simp [htr t ht ht_comm, mul_left_comm]⟩

section Multipliers

variable {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {A : J → End ℂ W} {A' : J' → End ℂ W'} {s : End ℂ W'} {c : ℂ} {Q : Set (End ℂ W × End ℂ W')}

lemma mk_mul_mem_traceIdentityMultipliers (hA : ∀ a b : J, Commute (A a) (A b))
    (hA' : ∀ a b : J', Commute (A' a) (A' b)) {a : J} {a' : J'}
    (hQ : ∀ t ∈ Q, (A a, A' a') * t ∈ Q) {z : End ℂ W × End ℂ W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    (A a, A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by sorry

lemma zero_sub_mul_mem_traceIdentityMultipliers (hA' : ∀ a b : J', Commute (A' a) (A' b))
    {a a' : J'} (h_twist : s * A' a = A' a' * s) {z : End ℂ W × End ℂ W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    ((0 : End ℂ W), A' a - A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by sorry

end Multipliers

lemma exists_eigenvector_and_forall_eigenvalue_eq [FiniteDimensional ℂ V'] {κ : Sort*}
    {A' : I' → End ℂ V'} (hA' : ∀ a a' : I', Commute (A' a) (A' a')) {f : End ℂ V'}
    (hf : ∀ a : I', Commute f (A' a)) (hf_ne : f ≠ 0) {G : κ → End ℂ V'} {χ : κ → ℂ}
    (h_range : ∀ (a : κ) (v : V'), f v ∈ maxGenEigenspace (G a) (χ a)) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ (∀ a : I', A' a (f v) = Θ a • f v) ∧
      ∀ (a : κ) (z : ℂ), G a (f v) = z • f v → χ a = z := by sorry

lemma exists_eigenvector_of_trace_mul_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {J : Sort*} {A : J → End ℂ V} {A' : I' → End ℂ V'} (hA : ∀ a a' : J, Commute (A a) (A a'))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a),
      A b v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(⨅ a : I, maxGenEigenspace (A (k a)) (θ a)) ((A b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ V × End ℂ V')} (hQ_mem : (A b, A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ V t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, (A (k a), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by sorry

lemma exists_eigenvector_of_trace_identity {p : Submodule ℂ V} [FiniteDimensional ℂ p]
    [FiniteDimensional ℂ V'] {J : Sort*} {B : J → End ℂ V} {A' : I' → End ℂ V'}
    (hB_maps : ∀ a : J, ∀ v ∈ p, B a v ∈ p)
    (hB_comm : ∀ a a' : J, Commute ((B a).restrict (hB_maps a)) ((B a').restrict (hB_maps a')))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a),
      B b v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a)) ((B b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ p × End ℂ V')}
    (hQ_mem : ((B b).restrict (hB_maps b), A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ p t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, ((B (k a)).restrict (hB_maps (k a)), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by sorry

end New

end EigensystemTransfer

namespace New

variable {B A n Λ : Type*} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A]
  [Ring Λ] [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A)

open Polynomial Submodule AdjoinRoot Matrix Finset Fintype Algebra Function

lemma exists_adjugate_of_charpoly_mem
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) (w : Λ) :
    ∃ (v : Λ) (F : B), (ρ w).det = algebraMap B A F ∧ ρ v * ρ w = F • 1 ∧ ρ w * ρ v = F • 1 := by sorry

lemma amitsur_charpoly_mem_of_span
    (hρ : span B {s : Λ | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range} = ⊤) (w : Λ)
    (k : ℕ) : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by sorry

lemma charpoly_smul_coeff (a : A) (M : Matrix n n A) (k : ℕ) :
    (a • M).charpoly.coeff k = a ^ (Fintype.card n - k) * M.charpoly.coeff k := by sorry

end New

section SylvesterInertia

open Matrix Equiv Int Finset ComplexOrder Module.End

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n] {g h : Matrix n n ℂ}

lemma isConj_diagonal_of_isRoot_charpoly {x : n ↪ ℂ} (hg : ∀ i : n, g.charpoly.IsRoot (x i)) :
    IsConj (diagonal x) g := by sorry

lemma sylvester_law_of_inertia {s t : n → ℤˣ} (h_form : hᴴ * signMatrix s * h = signMatrix t) :
    ∃ τ : Perm n, ∀ j : n, s (τ j) = t j := by sorry

end New

end SylvesterInertia
