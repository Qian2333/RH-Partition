import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Limit.TraceLimit
import Lib.Shimura.HeckeTower.HeckeData

namespace New.Variety

open Matrix IsLocalRing Valued Gf FiniteField IsDedekindDomain.HeightOneSpectrum QuotientAddGroup QZ
  Polynomial Ideal Fintype IsPrime NumberField

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E)

lemma exists_irreducible_charpoly_residue (N : ℕ) [NeZero N] :
    ∃ b : Matrix (Fin N) (Fin N) (LocInt w), Irreducible (b.map (residue (LocInt w))).charpoly := by sorry

lemma exists_ne_zero_of_irreducible_charpoly {F : Type*} [Field F] {A : Matrix n n F}
    (hA : Irreducible A.charpoly) {p : n → Prop} (h₁ : ∃ j : n, p j) (h₂ : ∃ i : n, ¬p i) :
    ∃ j i : n, p j ∧ ¬p i ∧ A j i ≠ 0 := by sorry

lemma exists_eq_one_add_mul_mul_and_map_trace_ne_zero (N : ℕ) {a : LocField w}
    (ha : v a = .exp (-1)) {b : Matrix (Fin N) (Fin N) (LocInt w)}
    (hb : Irreducible (b.map (residue (LocInt w))).charpoly)
    {u : LocField w ⧸ v.leAddSubgroup (.exp (-2)) →+ QZ} (hu : u a ≠ 0)
    {ε : Matrix (Fin N) (Fin N) (LocField w)} (h_idem : IsIdempotentElem ε) (hε₀ : ε ≠ 0)
    (hε₁ : ε ≠ 1) :
    ∃ (k : localCongruence (Fin N) w 0) (Y : Matrix (Fin N) (Fin N) (LocField w)),
      1 + ε * Y * (1 - ε) = (k : GL (Fin N) (LocField w)).val ∧
      u (b.map Subtype.val * ((k : GL (Fin N) (LocField w)).val - 1)).trace ≠ 0 := by sorry

lemma exists_isCuspidalType (N : ℕ) [NeZero N] :
    ∃ θ : localCongruence (Fin N) w 0 →* ℂ,
      IsCuspidalType (localCongruence (Fin N) w 0) θ ∧
      ∀ k : localCongruence (Fin N) w 0, k.val ∈ localCongruence (Fin N) w 1 → θ k = 1 := by sorry

lemma exists_levelGU_invTransposeGL_le [IsCMField E] {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S B : Finset (FinPlace E)} (hS : stdLevel E n ⊓ trivialOn n S ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ star w ∈ B) (N : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E,
      N ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ N ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ H := by sorry

end New.Variety

section MultiplicityFreeSum

open Matrix New Period Metric Filter Submodule Polynomial

lemma New.exists_retract_of_trace_map_piMatrixUnit_eq_one {k N n : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] (f : PiMatrix k d →ₐ[k] Matrix N N k)
    (f' : PiMatrix k d →ₐ[k] Matrix n n k) (f_ne : ∀ i : Fin b, f (piMatrixUnit i) ≠ 0)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) :
    ∃ (B : Matrix N n k) (C : Matrix n N k), C * B = 1 ∧ ∀ z : PiMatrix k d,
      f z * B = B * f' z := by sorry

lemma New.diagonal_mem_span_range_blockDiagonal {k G : Type} [Field k] [Monoid G] {b : ℕ}
    {d : Fin b → ℕ} (s : G →* PiMatrix k d) (s_span : span k (Set.range s) = ⊤)
    (v : Fin (∑ i, d i) → k) :
    diagonal v ∈ span k (Set.range fun g : G ↦
      (reindexAlgEquiv k k (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
        (s g)) := by sorry

lemma New.GaloisRep.exists_continuous_isTraceNondeg_trace_eq_sum {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {E ι : Type} [Field E] [EmbeddedNumberField E] [Fintype ι] [DecidableEq ι]
    (ρ : ι → PadicRep Gal(Ω/E) ℓ) (ρ_cont : ∀ τ : ι, Continuous (ρ τ).rep) :
    ∃ σ : GalRep ℓ E (Σ τ : ι, (ρ τ).Index),
      Continuous σ ∧
      IsTraceNondeg σ ∧
      ∀ g : Gal(Ω/E), (σ g).val.trace = ∑ τ : ι, ((ρ τ).rep g).val.trace := by sorry

lemma New.GaloisRep.jump_eq_zero_of_jump_eq_zero_of_trace_eq_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E m : Type} [Field E] [EmbeddedNumberField E] [Fintype m] [DecidableEq m] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] {σ : GalRep ℓ E m}
    {s : Gal(Ω/E) →* PiMatrix (PadicAlgCl ℓ) d}
    (f : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ] Matrix m m (PadicAlgCl ℓ))
    (f' : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ))
    (hf : ∀ g : Gal(Ω/E), f (s g) = (σ g).val)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) {A : ClosurePlace}
    [PadicPlaceEmbedding E A ℓ] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    (h_jump : jump (decompRep (.toHomUnits (.comp f' s) : GalRep ℓ E (Fin (∑ i, d i))) A) γ u = 0) :
    jump (decompRep σ A) γ u = 0 := by sorry

lemma New.GaloisRep.exists_rep_span_diagonal {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] (F : Filter (FinPlace E)) (J : (E →+* ℂ) → Multiset ℤ)
    (P : FinPlace E → (PadicAlgCl ℓ)[X])
    (h_each : ∀ τ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w in F, IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ} J) w (P w)) :
    ∃ (b : ℕ) (r : GalRep ℓ E (Fin b)),
      Continuous r ∧

      (∀ v : Fin b → PadicAlgCl ℓ,
        diagonal v ∈ span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val)) ∧

      ∀ᶠ w in F, IsSphericalAbove r OccursIn J w (P w) := by sorry

end MultiplicityFreeSum

section HodgeTateCocharacter

open Finset Matrix LaurentPolynomial

lemma New.Period.aeval_cocharacter_eq_zero {p : ℕ} [ThePrime p] {n : Type _} [Fintype n] (κ : n → ℤ)
    (x : n → ℂ_[p]) (F : MvPolynomial n ℂ_[p])
    (h : ∀ᶠ g : Gp p in nhds 1, F.aeval (fun i : n ↦ (cyclotomicGp g ^ (-κ i)).val • g • x i) = 0) :
    F.aeval (fun i : n ↦ T (κ i) * C (x i)) = 0 := by sorry

end HodgeTateCocharacter
