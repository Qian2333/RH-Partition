import Lib.LocalGL.Green.CuspidalFunctions

noncomputable section

namespace New

section LabelDefs

open Polynomial UniqueFactorizationMonoid Hall Real Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

def monicsOfDegree : Finset k[X] :=
  @Set.toFinset k[X] {c : k[X] | c.Monic ∧ c.natDegree = r}
    (Fintype.ofEquiv (Fin r → k) ((monicEquivDegreeLT r).trans (degreeLTEquiv k r).toEquiv).symm)

def faithfulChar : MulChar (AlgebraicClosure k) ℂ :=
  Classical.epsilon fun T : MulChar (AlgebraicClosure k) ℂ ↦ Injective T

class IsFaithfulMulChar (K : Type*) [Field K] (T : outParam (MulChar K ℂ)) :
    Prop extends IsAlgClosed K where

  injective : Injective T

variable {k}

def thetaExponent (x : K) : ℕ :=
  Classical.epsilon fun j : ℕ ↦ T x = Complex.exp (2 * π * Complex.I / (Q - 1 : ℕ)) ^ j

theorem apply_eq_exp_pow_thetaExponent {Q : ℕ} {x : K} (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) :
    T x = Complex.exp (2 * π * Complex.I / (Q - 1 : ℕ)) ^ thetaExponent T Q x := by sorry

def thetaChar (x : K) : MulChar K ℂ := T ^ thetaExponent T Q x

variable (K) in

def chosenRoot : K := Classical.epsilon fun x : K ↦ P.aeval x = 0

omit [Finite k] in
theorem aeval_chosenRoot {P : k[X]} {x : K} (hx : P.aeval x = 0) :
    P.aeval (chosenRoot K P) = 0 := by sorry

omit [Finite k] in
theorem chosenRoot_X_sub_C (a : k) : chosenRoot K (X - C a) = algebraMap k K a := by sorry

def greenTau : Hall k :=
  (-1 : ℂ) ^ P.natDegree •
    (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))).rankPart
      P.natDegree

open scoped Classical in

def labelChar : k[X] →* Hall k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

def IsLabel : Prop := c.Monic ∧ Squarefree c ∧ c.natDegree = r ∧ c.coeff 0 ≠ 0

def detChar : Hall k := fun c : SimClass k ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

open scoped Classical in

def hyperplaneSum (l : n → k) : MonoidAlgebra ℂ (GL n k) :=
  groupAlgElem fun h : GL n k ↦
    if ∃ u : n → k, h.val = 1 + Matrix.vecMulVec u l then χ⁻¹ h.val.det else 0

variable (n)

open scoped Classical in

def labelIdem : MonoidAlgebra ℂ (GL n k) :=
  let Ξ := (labelChar (faithfulChar k) c).evalGL (n := n)
  if IsLabel (Fintype.card n) c then
    groupAlgElem fun g ↦ Ξ 1 / Nat.card (GL n k) * starRingEnd ℂ (Ξ g)
  else
    0

end

end LabelDefs

section ThetaCharacters

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  {Q Q' m : ℕ} {x y z : K}

open Complex MulChar Finite Nat Units

lemma exists_thetaChar_eq_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) :
    ∃ e : ℕ, thetaChar T Q x = T ^ e ∧ T x = exp (2 * Real.pi * I / (Q - 1 : ℕ)) ^ e := by sorry

lemma thetaChar_apply_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = (Q - 1) * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    thetaChar T Q x (z ^ m) = (T ^ a) x := by sorry

lemma thetaChar_mul (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) (hy : y ^ (Q - 1) = 1)
    (hz : z ^ (Q - 1) = 1) :
    thetaChar T Q (x * y) z = thetaChar T Q x z * thetaChar T Q y z := by sorry

lemma thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) {r a : ℕ} (hQ' : 2 ≤ Q')
    (hr : Q' = Q ^ r) (hxy : x ^ a = y) (hz : z ^ (Q' - 1) = 1) :
    thetaChar T Q' y z = thetaChar T Q x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by sorry

variable [IsFaithfulMulChar K T]

lemma eq_one_of_thetaChar_algebraMap_eq_one {a : kˣ}
    (h_theta_one :
      ∀ y : kˣ, thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) = 1) :
    a = 1 := by sorry

noncomputable def charName : MulChar k ℂ ≃* kˣ :=

  let R : kˣ →* MulChar k ℂ :=
    MonoidHom.mk'
      (fun a ↦ ⟨(thetaChar T (Nat.card k) (algebraMap k K a)).toMonoidHom.comp (algebraMap k K),
        by simp⟩)
      (fun a b ↦ MulChar.ext fun y ↦ by

        show thetaChar T (Nat.card k) (algebraMap k K ↑(a * b)) (algebraMap k K y) =
          thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) *
            thetaChar T (Nat.card k) (algebraMap k K b) (algebraMap k K y)
        simp [thetaChar_mul T one_lt_card, algebraMap_pow_card_pred_eq_one])
  MulEquiv.symm
    (MulEquiv.ofBijective R (by

      have h_inj : Function.Injective R :=
        (injective_iff_map_eq_one R).mpr fun a ha ↦
          eq_one_of_thetaChar_algebraMap_eq_one T fun y ↦

            (DFunLike.congr_fun ha (y : k)).trans (MulChar.one_apply_coe y)
      exact h_inj.bijective_of_nat_card_le (card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ).le))

private lemma charName_symm_apply (a : kˣ) (y : k) :
    (charName T).symm a y = thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) := by sorry

lemma thetaChar_charName (χ : MulChar k ℂ) (y : k) :
    thetaChar T (Nat.card k) (algebraMap k K (charName T χ)) (algebraMap k K y) = χ y := by sorry

variable {T}

lemma charName_pow_eq_one {χ : MulChar k ℂ} {M : ℕ} (hχ : χ ^ M = 1) :
    (charName T χ).val ^ M = (1 : k) := by sorry

end ThetaCharacters

section GreenTau

open Polynomial Hall IsAlgClosed FiniteField LinearMap Finset minpoly Multiset Module
  UniqueFactorizationMonoid ComplexConjugate AdjoinRoot

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

@[simp]
lemma labelChar_eq_greenTau (T : MulChar K ℂ) (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by sorry

lemma isCuspidal_greenTau : (greenTau T P).IsCuspidal := by sorry

lemma greenTau_eq_zero_of_dim_ne (c : SimClass k) (hc : c.dim ≠ P.natDegree) :
    greenTau T P c = 0 := by sorry

lemma aroots_map_frobenius_pow [IsAlgClosed K] {L : Type*} [Field L] [Algebra L K] {i : ℕ}
    (σ : L →+* L) (hσ : ∀ y : L, σ y = y ^ Nat.card k ^ i) (P : L[X]) :
    (P.map σ).aroots K = (P.aroots K).map fun z : K ↦ z ^ Nat.card k ^ i := by sorry

lemma root_pow_card_pow_pred_eq_one (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) :
    x ^ (Nat.card k ^ P.natDegree - 1) = 1 ∧ 2 ≤ Nat.card k ^ P.natDegree := by sorry

lemma rankPart_greenCuspidal_pow (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) {a : ℕ} [NeZero a] :
    let d := P.natDegree
    (greenCuspidal k (thetaChar T (Nat.card k ^ d) (x ^ a))).rankPart d =
      (greenCuspidal k fun z : K ↦ thetaChar T (Nat.card k ^ d) x (z ^ a)).rankPart d := by sorry

variable [IsFaithfulMulChar K T]

lemma greenTau_eq (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) {x : K} (hx : P.aeval x = 0) :
    greenTau T P = (-1 : ℂ) ^ P.natDegree •
      (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) x)).rankPart P.natDegree := by sorry

open scoped Classical in

private lemma finMean_conj_mul_eq_ite {L : Type*} [Field L] [Finite L] (χ ξ : MulChar L ℂ) :
    finMean (fun z : Lˣ ↦ conj (χ z) * ξ z) = if χ = ξ then 1 else 0 := by sorry

private lemma aroots_charpoly_mulLeft {L : Type*} [Field L] [Finite L] [Algebra k L]
    [FiniteDimensional k L] (φ : L →ₐ[k] K) (u : L) :
    (mulLeft k u).charpoly.aroots K =
      Multiset.map (fun i : ℕ ↦ φ u ^ Nat.card k ^ i) (Multiset.range (finrank k L)) := by sorry

open scoped Classical in

private lemma count_aroots_eq_ite {S : k[X]} (hP : Irreducible P) (hm : P.Monic) {x : K}
    (hx : P.aeval x = 0) (hS : Irreducible S) (hSm : S.Monic) :
    (count x (S.aroots K) : ℂ) = if P = S then 1 else 0 := by sorry

open scoped Classical in

lemma rankInner_greenTau (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) (hm : P.Monic) :

    (∀ S : k[X], Irreducible S → S.Monic → S.coeff 0 ≠ 0 →
      rankInner P.natDegree (greenTau T P) (greenTau T S) = if P = S then 1 else 0) ∧

    (P.eval 1 ≠ 0 → skew P.natDegree (greenTau T P) constOne = 0) := by sorry

end GreenTau

section LabelDegree

open Module Matrix Finset Complex Hall Fintype ComplexOrder LinearMap GeneralLinearGroup

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

omit [Finite k] in

@[elab_as_elim]
lemma IsLabel.induction_irreducible_mul [IsAlgClosed K] {p : ℕ → Polynomial k → Prop}
    (hc : IsLabel r c) (h_one : p 0 1)
    (h_step : ∀ (P : Polynomial k) (r : ℕ) (c : Polynomial k) (ξ : K), P.Monic → Irreducible P →
      P.coeff 0 ≠ 0 → P.aeval ξ = 0 → p r c →
      p (P.natDegree + r) (P * c)) :
    p r c := by sorry

lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K)) := by sorry

lemma _root_.sub_mul_pow_mul_prod_le_mul_prod {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i ≤
      q * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by sorry

variable (k) in

private def powerBasisOne : PowerBasis k k := ⟨1, 1, .singleton (Fin 1) k, by simp⟩

variable (k) in
open Classical in

private def identityIndicator : Hall k := fun c : SimClass k ↦ if ∀ x, c.out.2 x = x then 1 else 0

private lemma mulMoebius_greenCuspidal_one_mul (d : ℕ) [NeZero d] (η : K → ℂ) :
    (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin d → k))) * (Nat.card k ^ d - 1) =
      η 1 * Nat.card (End k (Fin d → k))ˣ := by sorry

omit [IsFaithfulMulChar K T] in

private lemma rankInner_greenTau_mul_mulMoebius (P : Polynomial k) (hP : Irreducible P) (m : ℕ)
    (F : Hall k) :
    rankInner (P.natDegree + m) (greenTau T P * F) (identityIndicator k).mulMoebius *
        (Nat.card k ^ P.natDegree - 1 : ℕ) =
      (-1) ^ P.natDegree * rankInner m F (identityIndicator k).mulMoebius := by sorry

private lemma exists_le_rankInner_labelChar_mul_eq (hc : IsLabel r c) :
    ∃ B ≤ Nat.card k ^ r,
      rankInner r (labelChar T c) (identityIndicator k).mulMoebius * B = (-1) ^ r := by sorry

lemma labelChar_degree_bounds [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by sorry

end LabelDegree

end New

end
