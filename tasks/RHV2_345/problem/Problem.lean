import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Lib.General.NumberTheory.PadicLimitsValuation

noncomputable section

section ResidualIrreducibility

open Matrix IsLocalRing Fintype Module Submodule Set End

private lemma Matrix.stdBasis_repr_apply {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (i j : m) : (stdBasis R m m).repr M (i, j) = M i j := by sorry

private lemma mul_pow_eq_pow_mul_pow_pow_of_pow_eq_inv_mul_mul {M : Type*} [Group M] {x y : M}
    {q : ℕ} (h : x ^ q = y⁻¹ * x * y) (k : ℕ) : x * y ^ k = y ^ k * x ^ q ^ k := by sorry

private lemma commute_map_pow_mul_pow_map_inv_pow {G M : Type*} [Group G] [Group M] (R : G →* M)
    {γ φ : G} {d : ℕ} (h_comm : R (γ * φ ^ d) = R (φ ^ d * γ)) (a b : ℕ) :
    Commute (R (φ ^ a * γ ^ b)) (R (φ⁻¹ ^ d)) := by sorry

private lemma New.injective_residue_pow_pow_of_norm_sub_eq_one {ℓ : ℕ} [ThePrime ℓ]
    {O : CoeffRing ℓ} {ζ : ↑O} {q d : ℕ}
    (h_dist : ∀ i < d, ∀ j < d, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1) :
    Function.Injective fun j : Fin d ↦ residue O ζ ^ q ^ (j : ℕ) := by sorry

private lemma Matrix.exists_eq_smul_one_of_commute_of_span_eq_top {R n ι : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {v : ι → Matrix n n R} (h_span : Submodule.span R (range v) = ⊤)
    {M : Matrix n n R} (h_comm : ∀ i : ι, Commute (v i) M) : ∃ α : R, M = α • 1 := by sorry

lemma New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj {G n : Type} [Group G]
    [Fintype n] [DecidableEq n] {γ φ : G} {q ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
    {R : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} {ζ : ↑O} (h_lattice : IsLatticeIn R u)
    (h_tame : R γ ^ q = R (φ⁻¹ * γ * φ))
    (h_dist : ∀ i < card n, ∀ j < card n, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1)
    (h_root : (R γ).val.charpoly.IsRoot ζ) (h_fix : R (γ ^ q ^ card n) = R γ) :

    span O (range u) = ⊤ ∧

    ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1 := by sorry

theorem New.Selmer.eq_bot_or_eq_top_of_span_eq_top {X n O k : Type} [Fintype n] [DecidableEq n]
    [CommRing O] [Field k] (f : O →+* k) {T : X → Matrix n n O}
    (h_span : span O (range T) = ⊤) (U : Submodule k (n → k))
    (h_stable : ∀ g : X, ∀ v ∈ U, (T g).map f *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by sorry

theorem New.Selmer.exists_eq_smul_of_conj_eq {X n : Type} [Fintype n] [DecidableEq n] {ℓ : ℕ}
    [ThePrime ℓ] {O : CoeffRing ℓ} {T T' : X → Matrix n n O} (h_span : span O (range T) = ⊤)
    (a : GL n (PadicAlgCl ℓ))
    (h_conj : ∀ g : X, a⁻¹.val * (T g).map O.val.val * a.val = (T' g).map O.val.val) :
    ∃ (α : (PadicAlgCl ℓ)ˣ) (k : GL n O), a.val = α.val • k.val.map O.val.val := by sorry

end ResidualIrreducibility

section Pseudorepresentation

open Filter MvPolynomial Finset Submodule Metric Matrix MonoidAlgebra Ideal.Quotient LinearMap
  Module IsAlgClosed IsUniformAddGroup

namespace New

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] [DecidableEq n]

def uniformClosure (S : Set (ι → K)) : Submodule K (ι → K) :=
  (topologicalClosure (M := UniformFun ι K) (span K S) :)

variable {S : Set (ι → K)} {f : ι → K}

lemma mem_uniformClosure :
    f ∈ uniformClosure S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ span K S, ∀ x : ι, ‖f x - g x‖ ≤ ε := by sorry

def IsApproximatingMonoid (s : Set.Ioi (0 : ℝ) → ℕ) (c : ∀ η : Set.Ioi (0 : ℝ), Fin (s η) → K)
    (N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K))) :
    Prop :=
  IsClosed N.carrier ∧
  TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
    (fun p : N ↦ p.val.fst) atBot

lemma IsApproximatingMonoid.isClosed_carrier {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) : IsClosed N.carrier := by sorry

lemma IsApproximatingMonoid.tendstoUniformly {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) :
    TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
      (fun p : N ↦ p.val.fst) atBot := by sorry

lemma exists_isApproximatingMonoid_of_mem_uniformClosure (hf : f ≠ 0)
    (hf_mem : f ∈ uniformClosure S) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K)
        (N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))),
      IsApproximatingMonoid s c N ∧
      ∃ y : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → S,
        ∀ p : K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K),
        (∃ T : End K (ι → K),

          (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧

          T f = p.fst • f ∧
          ∀ i : (η : Set.Ioi (0 : ℝ)) × Fin (s η), T (y i) = p.snd i • y i) →
        p ∈ N := by sorry

lemma IsApproximatingMonoid.tendstoUniformly_eval {P : Type*} {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (B : MvPolynomial ι K) (f : P → ι → N) :
    TendstoUniformly
      (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
        ∑ i : Fin (s η), c η i * B.eval fun x : ι ↦ (f p x).val.snd ⟨η, i⟩)
      (fun p : P ↦ B.eval fun x : ι ↦ (f p x).val.fst) atBot := by sorry

noncomputable def newtonPoly : ℕ → ℕ → MvPolynomial ℕ k :=
  Nat.rec 1 fun j b m ↦ X m * b 1 - j • b (m + 1)

private lemma newtonPoly_zero (m : ℕ) : newtonPoly 0 m = (1 : MvPolynomial ℕ k) := by sorry

private lemma newtonPoly_succ (j m : ℕ) :
    newtonPoly (j + 1) m = (X m * newtonPoly j 1 - j • newtonPoly j (m + 1) : MvPolynomial ℕ k) := by sorry

lemma eval_newtonPoly (s : Multiset k) :
    ∀ j : ℕ, eval (fun m : ℕ ↦ (s.map fun a : k ↦ a ^ m).sum) (newtonPoly j 1) =
      j.factorial * s.esymm j := by sorry

private lemma eval_newtonPoly_eq_pow_mul_prod_of_pow_succ_eq_smul {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) (j : ℕ) :
    ∀ m : ℕ, eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (j + 1) (m + 1)) =
      l ^ m * ∏ i ∈ range (j + 1), (τ y - i * l) := by sorry

private lemma exists_eq_nat_mul_of_eval_newtonPoly_eq_zero {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) {d : ℕ}
    (h_zero : eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (d + 1) 1) = 0) :
    ∃ j : ℕ, τ y = j * l := by sorry

private lemma _root_.Matrix.not_linearIndependent_trace_mul_of_card_lt {k n N : Type*} [Field k]
    [Fintype n] [DecidableEq n] [Fintype N] (M : N → Matrix n n k)
    (h_card : Fintype.card n * Fintype.card n < Fintype.card N) :
    ¬LinearIndependent k fun (i : N) (A : Matrix n n k) ↦ (M i * A).trace := by sorry

private noncomputable def linearExtension (T : G → k) : k[G] →ₗ[k] k :=
  (aeval T).toLinearMap ∘ₗ Finsupp.lift _ k G X ∘ₗ (coeffLinearEquiv k).toLinearMap

private lemma eval_linearExtension_eq_zero {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0)
    (B : MvPolynomial k[G] k)
    (hB : ∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) :
    eval (linearExtension T) B = 0 := by sorry

private def pairingKernel (t : k[G] →ₗ[k] k) (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) :
    Ideal k[G] :=
  { toAddSubmonoid := ((mul k k[G]).compr₂ t).ker.toAddSubmonoid
    smul_mem' := fun a x hx ↦ by simp_all [t_comm a, DFunLike.ext_iff, mul_assoc] }

private lemma finite_quotient_pairingKernel (t : k[G] →ₗ[k] k)
    (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) [hI : (pairingKernel t t_comm).IsTwoSided]
    (h_alg : ∀ B : MvPolynomial k[G] k,
      (∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    Module.Finite k (k[G] ⧸ pairingKernel t t_comm) := by sorry

lemma exists_rep_of_trace_identities [IsAlgClosed k] [CharZero k] {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k, IsTraceNondeg (n := n) r ∧ ∀ g : G, (r g).val.trace = T g := by sorry

lemma GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace [TopologicalSpace G]
    [IsTopologicalGroup G] [IsAlgClosed K]
    [CharZero K] {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (F : G → Filter N) [∀ g : G, (F g).NeBot] {L : Set K}
    (hL : IsComplete L) (h_mem : ∀ g : G, ∀ᶠ p : N in F g, p.val.fst ∈ L)
    {r : (η : Set.Ioi (0 : ℝ)) × Fin (s η) → G →* GL n K}
    (hr_cont : ∀ x : (η : Set.Ioi (0 : ℝ)) × Fin (s η), Continuous (r x))
    (h_tendsto : ∀ (g : G) (x : (η : Set.Ioi (0 : ℝ)) × Fin (s η)),
      (F g).Tendsto (fun p : N ↦ p.val.snd x) (nhds (r x g).val.trace)) :
    ∃ R : G →* GL n K,
      Continuous R ∧ IsTraceNondeg R ∧
      ∀ g : G,
        ((R g).val.trace, fun x : (η : Set.Ioi (0 : ℝ)) × Fin (s η) ↦ (r x g).val.trace) ∈ N := by sorry

end New

end Pseudorepresentation

end
