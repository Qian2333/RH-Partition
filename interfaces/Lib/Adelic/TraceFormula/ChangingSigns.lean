import Lib.ClassField.Global.CMSplittingCharacters
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.General.NumberTheory.CMFields
import Lib.Shimura.HeckeTower.HeckeData

open Equiv NumberField Matrix Polynomial ComplexOrder Algebra InfinitePlace MulAction AdjoinRoot
  Finset RingHom Lagrange IsAlgClosed Function

namespace New.Variety

variable {E n Z : Type} [Field E] [Fintype n] [DecidableEq n] {y : GL n E}

lemma roots_eq_map_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) :
    (y.val.charpoly.map t).roots = (univ : Finset n).val.map (numberedRoots t y.val.charpoly) := by sorry

lemma isRoot_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) (i : n) :
    (y.map t).val.charpoly.IsRoot (numberedRoots t y.val.charpoly i) := by sorry

variable [CMType E]

lemma eval_interpolate_univ_node (r : n ↪ ℂ) (f : n → ℂ) (i : n) :
    (interpolate univ r f).eval (r i) = f i := by sorry

structure IsEllipticSimilitude (ν : ℚ) (y : GL n E) (β : Matrix n n E) : Prop where

  irreducible_charpoly : Irreducible y.val.charpoly

  ne_zero : ν ≠ 0

  conjTranspose_mul_mul : y.valᴴ * β * y.val = (ν : E) • β

  root_mul_star_Φ (w : InfinitePlace E) (r : ℂ) (hr : r ∈ (y.val.charpoly.map (Φ w)).roots) :
    r * star r = ν

def HasSignType (ε : InfinitePlace E → n → ℤˣ) (ν : ℚ) (y : GL n E) (F : Set (Matrix n n (𝔸f E)))
    (x : GL n (𝔸f E)) : Prop :=
  ∃ β : Matrix n n E,
    IsEllipticSimilitude ν y β ∧
    x.valᴴ * β.map (↑) * x.val ∈ F ∧
    ∀ w : InfinitePlace E,
      (β.map (Φ w) * (interpolate univ (numberedRoots (Φ w) y.val.charpoly)
        fun i : n ↦ (ε w i : ℂ)).aeval (y.val.map (Φ w))).PosDef

lemma exists_eigenbasis_diag_form {ν : ℚ} {β : Matrix n n E} (h : IsEllipticSimilitude ν y β)
    (w : InfinitePlace E) (σ : Perm n) :
    let x (i : n) := numberedRoots (Φ w) y.val.charpoly (σ i)
    let g := y.val.map (Φ w)
    let B := β.map (Φ w)
    ∃ (k : GL n ℂ) (d : n → ℂ),
      k.valᴴ * B * k = diagonal d ∧
      (∀ q : ℂ[X], (B * aeval g q).PosDef ↔ ∀ i : n, 0 < d i * q.eval (x i)) ∧
      ∀ t : n → ℤˣ, (∀ i : n, 0 < d i * t i) → ∃ k : GL n ℂ,
        k.valᴴ * B * k = signMatrix t ∧ k⁻¹.val * g * k = diagonal x := by sorry

lemma mul_aeval_eq_conjTranspose_mul {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) {c : E[X]}
    (h_mul : y.val * aeval y.val c = (ν : E) • (1 : Matrix n n E)) :
    β * aeval y.val c = y.valᴴ * β := by sorry

lemma posDef_mul_interpolate_iff {ν : ℚ} {β : Matrix n n E} (h : IsEllipticSimilitude ν y β)
    (w : InfinitePlace E) {δ : E[X]} {η : n → ℤˣ}
    (h_sign : ∀ i : n,
      0 < (η i : ℂ) * (δ.map (Φ w)).eval (numberedRoots (Φ w) y.val.charpoly i))
    (ε : n → ℤˣ) :
    let r : n ↪ ℂ := numberedRoots (Φ w) y.val.charpoly
    let g : Matrix n n ℂ := y.val.map (Φ w)
    (β.map (Φ w) * (interpolate univ r fun i : n ↦ (ε i : ℂ)).aeval g).PosDef ↔
      ((β * aeval y.val δ).map (Φ w) *
        (interpolate univ r fun i : n ↦ ((ε * η) i : ℂ)).aeval g).PosDef := by sorry

lemma IsEllipticSimilitude.root_mul_star {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) (σ : E →+* ℂ) (r : ℂ)
    (hr : r ∈ (y.val.charpoly.map σ).roots) : r * star r = ν := by sorry

lemma isEllipticSimilitude_mul_aeval_iff {ν : ℚ} {β : Matrix n n E} {δ : E[X]}
    (h_unit : IsUnit (aeval y.val δ)) :
    IsEllipticSimilitude ν y (β * aeval y.val δ) ↔ IsEllipticSimilitude ν y β := by sorry

lemma eq_of_mk_lift_numberedRoots_eq [Fact (Irreducible y.val.charpoly)]
    (h_root : ∀ (w : InfinitePlace E) (i : n),
      y.val.charpoly.eval₂ (Φ w) (numberedRoots (Φ w) y.val.charpoly i) = 0)
    (w w' : InfinitePlace E) (i i' : n) (h_eq :
      InfinitePlace.mk (lift (Φ w') (numberedRoots (Φ w') y.val.charpoly i') (h_root w' i')) =
        InfinitePlace.mk (lift (Φ w) (numberedRoots (Φ w) y.val.charpoly i) (h_root w i))) :
    (w', i') = (w, i) := by sorry

lemma aeval_conj_comp_mul_aeval_eq {c δ : E[X]} {g : (𝔸f E)[X]}
    (hg : y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
      (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
        δ.map (algebraMap E (𝔸f E))) :
    aeval (y.val.map (algebraMap E (𝔸f E)))
        ((g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E)))) *
        aeval (y.val.map (algebraMap E (𝔸f E))) g =
      (aeval y.val δ).map (algebraMap E (𝔸f E)) := by sorry

lemma exists_coprime_sign_dvd_norm_sub {ν₀ : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν₀ y β) {η : InfinitePlace E → n → ℤˣ}
    (hη : ∏ w : InfinitePlace E, ∏ i : n, η w i = 1) :
    ∃ (δ c : E[X]) (g : (𝔸f E)[X]),
      IsCoprime y.val.charpoly δ ∧
      (∀ (w : InfinitePlace E) (i : n),
        0 < (η w i : ℂ) * (δ.map (Φ w)).eval (numberedRoots (Φ w) y.val.charpoly i)) ∧
      (∀ ν : ℚ, (∀ σ : E →+* ℂ, ∀ r ∈ (y.val.charpoly.map σ).roots, r * star r = ν) →
        y.val.charpoly ∣ X * c - C (ν : E)) ∧
      y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
        (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
          δ.map (algebraMap E (𝔸f E)) := by sorry

lemma gram_aeval_eq_map_mul_aeval {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) {c δ : E[X]} {g : (𝔸f E)[X]}
    (hc : y.val.charpoly ∣ X * c - C (ν : E))
    (hg : y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
      (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
        δ.map (algebraMap E (𝔸f E))) :
    (aeval (y.val.map (algebraMap E (𝔸f E))) g)ᴴ * β.map (algebraMap E (𝔸f E)) *
        aeval (y.val.map (algebraMap E (𝔸f E))) g =
      (β * aeval y.val δ).map (algebraMap E (𝔸f E)) := by sorry

lemma exists_aeval_hasSignType_mul_iff (P : E[X]) {η : InfinitePlace E → n → ℤˣ}
    (hη : ∏ w : InfinitePlace E, ∏ i : n, η w i = 1) :
    ∃ υ : (𝔸f E)[X], ∀ y : GL n E, y.val.charpoly = P → ∃ U : GL n (𝔸f E),
      U.val = aeval (y.val.map (↑)) υ ∧
      ∀ (ν : ℚ) (ε : InfinitePlace E → n → ℤˣ) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (ε * η) ν y F x ↔ HasSignType ε ν y F (U * x) := by sorry

lemma exists_hasSignType_mul_iff (η : Z → InfinitePlace E → n → ℤˣ)
    (hη : ∀ μ : Z, ∏ w : InfinitePlace E, ∏ i : n, η μ w i = 1) (K : Subgroup (GL n (𝔸f E))) :
    ∃ e : Perm (orbitRel.Quotient (GL n E) (MarkedTriple K Z)), ∀ (y : GL n E) (μ : Z),
      ∃ U : GL n (𝔸f E),
      (∀ (ν : ℚ) (ε : InfinitePlace E → n → ℤˣ) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (ε * η μ) ν y F x ↔ HasSignType ε ν y F (U * x)) ∧
      (∀ z : GL n E, Commute y z → Commute (toFinGL z) U) ∧
      ∀ q : GL n (𝔸f E) ⧸ K, e ⟦(q, y, μ)⟧ = ⟦(U • q, y, μ)⟧ := by sorry

end New.Variety
