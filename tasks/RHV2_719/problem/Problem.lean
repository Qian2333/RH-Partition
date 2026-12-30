import New.UpperBound.Objects.RowChain

namespace New

open Matrix Fintype

variable {N T : Type}

lemma blockTriangular_fromBlocks_blockNumber_succ_iff {R : Type*} [Zero R] {j : ℕ}
    {A : Matrix (BlockIndex N T j) (BlockIndex N T j) R} {B : Matrix (BlockIndex N T j) T R}
    {C : Matrix T (BlockIndex N T j) R} {D : Matrix T T R} :
    (fromBlocks A B C D).BlockTriangular (blockNumber (R := N) (T := T) (j + 1)) ↔
      A.BlockTriangular (blockNumber (R := N) (T := T) j) ∧ C = 0 := by sorry

variable (N T) [Fintype N] [Fintype T] [DecidableEq T] [DecidableEq N]

lemma card_parabolic_blockNumber_succ (R : Type*) [CommRing R] (j : ℕ) :
    Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) (j + 1))) =
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) *
        (Nat.card (Matrix (BlockIndex N T j) T R) * Nat.card (GL T R)) := by sorry

lemma exists_card_parabolic_blockNumber_eq.{u} (j : ℕ) :
    ∃ k : ℕ, ∀ (R : Type u) [CommRing R],
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) =
        Nat.card (GL N R) * Nat.card (GL T R) ^ j * Nat.card R ^ k := by sorry

end New

section TriangleNorms

open ComplexInnerProductSpace Finset Module ComplexConjugate

namespace New.Exchange

variable {I V : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (m : ℕ) (w : I → ℕ → ℕ) (M : (I → ℂ) → (I → ℝ) → Prop) (L : ℕ → ℕ → I → ℝ)
  (a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0)

def SquareCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i (n + 1)),
    (w t n : ℂ) • a t (i + 1) n (d t i n y) =
      (w t (n + 2) / conj (β t) : ℂ) • d t i (n + 1) (a t i (n + 1) y)

def SquareAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (z : F i (n + 1 + 1)), ∃ x : F i (n + 1),
    (∀ y : F i (n + 1), ⟪a t i (n + 1) y, z⟫ = ⟪y, x⟫) ∧
    ∀ y : F (i + 1) n, ⟪d t i n x, y⟫ = κ t * ⟪d t i (n + 1) z, a t (i + 1) n y⟫

structure IsTriangle : Prop where

  square_commutes (i n : ℕ) (h : i + (n + 1) < m) : ∃ β : I → ℂ, SquareCommutes w a d i n β

  first_adjoint (i : ℕ) (hi : i < m) (t : I) (y : V) (z : F i (0 + 1)) :
    ⟪z, a t i 0 (j i y)⟫ = ⟪d t i 0 z, j (i + 1) y⟫

  comp_mem_range (i : ℕ) (hi : i < m) (t : I) (y : V) :
    d t i 0 (a t i 0 (j i y)) ∈ Set.range (j (i + 1))

  eq_zero_of_first (i : ℕ) (hi : i < m) (t : I) (y : V) (hy : d t i 0 (a t i 0 (j i y)) = 0) : y = 0

structure HasSquareModuli : Prop where

  modulus_one : M 1 1

  modulus_mul {c c' : I → ℂ} {f f' : I → ℝ} (hc : M c f) (hc' : M c' f') : M (c * c') (f * f')

  exists_modulus_commutes (i n : ℕ) (h : i + (n + 1) < m) :
    ∃ β : I → ℂ, M β (L (i + 1) (i + 1 + n + 1)) ∧ SquareCommutes w a d i n β

  square_adjoint (i n : ℕ) (h : i + (n + 1) < m) : ∃ κ : I → ℂ, M κ 1 ∧ SquareAdjoint a d i n κ

noncomputable abbrev weightedChain (t : I) (i : ℕ) : ∀ n : ℕ, F i 0 →ₗ[ℂ] F i n :=
  compUpTo fun k : ℕ ↦ (w t k : ℂ) • a t i k

lemma weightedChain_zero_apply (t : I) (i : ℕ) (y : F i 0) : weightedChain w a t i 0 y = y := by sorry

lemma weightedChain_succ_apply (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i (n + 1) y = (w t n : ℂ) • a t i n (weightedChain w a t i n y) := by sorry

def ChainCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i 0),
    weightedChain w a t (i + 1) n (d t i 0 (a t i 0 y)) =
      (w t (n + 1) / (w t 1 * w t 0 * conj (β t)) : ℂ) • d t i n (weightedChain w a t i (n + 1) y)

def ChainAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (y : V) (z : F i (n + 1)),
    ⟪z, a t i n (weightedChain w a t i n (j i y))⟫ =
      κ t * ⟪d t i n z, weightedChain w a t (i + 1) n (j (i + 1) y)⟫

variable {m w M L a d j}

lemma ChainCommutes.succ {i n : ℕ} {β β' : I → ℂ} (h_chain : ChainCommutes w a d i n β)
    (h_square : SquareCommutes w a d i n β') :
    ChainCommutes w a d i (n + 1) (β * β') := by sorry

lemma ChainAdjoint.succ {i n : ℕ} {κ κ' : I → ℂ} (h_chain : ChainAdjoint w a d j i n κ)
    (h_square : SquareAdjoint a d i n κ') :
    ChainAdjoint w a d j i (n + 1) (κ * κ') := by sorry

lemma IsTriangle.exists_chainAdjoint (h_tri : IsTriangle m w a d j)
    (h_moduli : HasSquareModuli m w M L a d) (i n : ℕ) (hi : i + n < m) :
    ∃ κ : I → ℂ, M κ 1 ∧ ChainAdjoint w a d j i n κ := by sorry

lemma chainCommutes_zero [∀ (t : I) (n : ℕ), NeZero (w t n)] (i : ℕ) :
    ChainCommutes w a d i 0 1 := by sorry

lemma IsTriangle.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, ChainCommutes w a d i n β := by sorry

lemma HasSquareModuli.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_moduli : HasSquareModuli m w M L a d) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, M β (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧ ChainCommutes w a d i n β := by sorry

lemma IsTriangle.exists_chainCommutes_and_chainAdjoint [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (i n : ℕ) (hi : i + n < m) :
    ∃ β κ : I → ℂ,
      ChainCommutes w a d i n β ∧
      (HasSquareModuli m w M L a d →
        M (κ * β) (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧ ChainAdjoint w a d j i n κ) := by sorry

lemma IsTriangle.eq_zero_of_weightedChain_eq_zero [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {t : I} (n i : ℕ) (hi : i + n ≤ m) (y : V)
    (hy : weightedChain w a t i n (j i y) = 0) :
    y = 0 := by sorry

lemma IsTriangle.ne_zero_of_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)] [Nontrivial V]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (t : I) :
    β t ≠ 0 := by sorry

lemma IsTriangle.ne_zero_of_squareCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)] [Nontrivial V]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + (n + 1) < m) {β' : I → ℂ}
    (h_square : SquareCommutes w a d i n β') (t : I) :
    β' t ≠ 0 := by sorry

lemma IsTriangle.inner_weightedChain_succ [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β κ : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (h_adjoint : ChainAdjoint w a d j i n κ) {t : I}
    {x x' : V} (hx' : j (i + 1) x' = d t i 0 (a t i 0 (j i x))) (z : V) :
    ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i z)⟫ =
      κ t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) *
        ⟪weightedChain w a t (i + 1) n (j (i + 1) x'),
          weightedChain w a t (i + 1) n (j (i + 1) z)⟫ := by sorry

lemma IsTriangle.exists_inner_weightedChain_eq [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (h_moduli : HasSquareModuli m w M L a d)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : I → ℕ → End ℂ U) {C : ℕ → I → ℂ} (hC : ∀ i : ℕ, M (C i) 1)
    (hS : ∀ i < m, ∀ (t : I) (x : V) (y : U),
      w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫ = C i t * ⟪x, s (S t i y)⟫)
    (n i : ℕ) (hi : i + n = m) :
    ∃ κ : I → ℂ,
      M κ (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, L r k) ∧
      ∀ (t : I) (x : V) (y : U),
        ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫ =
          κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x, s (((List.range' i n).map (S t)).prod y)⟫ := by sorry

end New.Exchange

end TriangleNorms
