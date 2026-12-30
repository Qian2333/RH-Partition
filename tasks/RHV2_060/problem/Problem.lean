import Lib.GLn.SchurModule.Basic
import Lib.General.Groups.BesselGroups

noncomputable section

namespace New

open Fintype Finset MvPolynomial Matrix IsLocalRing Ideal

abbrev Exponents (N k n : ℕ) : Type := ZMod N → Monomials (Fin k) n

def twoBlock (k r : ℕ) (b : Fin k) : ℕ := if (b : ℕ) < r then 0 else 1

def defectThreshold (k c : ℕ) : ℕ := 3 * k * c

lemma three_mul_le_defectThreshold {k : ℕ} (hk : 0 < k) (c : ℕ) : 3 * c ≤ defectThreshold k c := by sorry

structure FrobeniusCycle (N : ℕ) (W R : Type) [CommRing W] [IsLocalRing W] [CommRing R] where

  p : ℕ

  frobExp : ℕ

  embedding : ZMod N → W →+* R

  isEven : ZMod N → Bool

  sqrtPrime : R

  prime : p.Prime

  five_le_P : 5 ≤ p ^ frobExp

  sqrtPrime_sq : sqrtPrime ^ 2 = p

  frobenius_congr (s : ZMod N) (x : W) : (p : R) ∣ embedding (s + 1) x - embedding s x ^ p ^ frobExp

  isEven_succ (s : ZMod N) : isEven (s + 1) = !isEven s

  card_residueField : Nat.card (IsLocalRing.ResidueField W) = (p ^ frobExp) ^ N

namespace FrobeniusCycle

variable {k N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R') [NeZero N] (T : FrobeniusCycle N W R) (n r : ℕ) (i : ZMod N) (a a' : Fin k)
  (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × ZMod N)

abbrev P : ℕ := T.p ^ T.frobExp

abbrev q : ℕ := T.P ^ N

def map : FrobeniusCycle N W R' :=
  { T with
    embedding := φ.comp ∘ T.embedding
    sqrtPrime := φ T.sqrtPrime
    sqrtPrime_sq := by simp [← map_pow, sqrtPrime_sq]
    frobenius_congr s x := by simpa using map_dvd φ (T.frobenius_congr s x) }

@[simps -isSimp]
def letterMatrix : GL (Fin k) W →* Matrix (Fin k) (Fin k) R where
  toFun g := (if T.isEven s then ↑g else g⁻¹.1ᵀ).map (T.embedding s)
  map_one' := by simp
  map_mul' g h := by cases T.isEven s <;> simp [Matrix.map_mul]

def polyAction :
    GL (Fin k) W →* MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) R where
  toFun g := linSubst (blockDiagonal fun s : ZMod N ↦ T.letterMatrix s g)
  map_one' := by simp [← Pi.one_def, AlgHom.ext_iff]
  map_mul' := by simp [AlgHom.ext_iff, linSubst_mul]

@[simps -isSimp]
def letterRep : GL (Fin k) W →* Matrix (Exponents N k n) (Exponents N k n) R :=
  ({ toFun g := kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)
     map_one' := by simp
     map_mul' := by simp [kroneckerPi_mul] } : GL (Fin k) W →* _)

def deepIndicator : ℕ := if T.isEven x.2 ↔ r ≤ (x.1 : ℕ) then 1 else 0

def depth (k n r : ℕ) (β : Exponents N k n) : ℕ := (exponentOf β).weight (T.deepIndicator r)

@[simps]
def rootVar : Fin k × ZMod N := (if T.isEven s then a' else a, s)

def defectWeight : ℝ :=
  ((if x = T.rootVar a a' x.2 then (T.P : ℝ) ^ (1 + (x.2 - 1 - i).val) else 0) -
    if x = T.rootVar a' a x.2 then (T.P : ℝ) ^ (x.2 - i).val else 0) / (T.q - 1)

def translatesIn (τ : Fin k → ℕ) (I : Ideal R) (B : Set (Exponents N k n)) :
    Submodule R (Exponents N k n → R) :=
  { carrier := {F : Exponents N k n → R | ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ F) β ∈ I}
    add_mem' hF hG g hg β hβ := by simpa [mulVec_add] using add_mem (hF g hg β hβ) (hG g hg β hβ)
    zero_mem' := by simp
    smul_mem' c F hF g hg β hβ := by
      simpa [mulVec_smul] using I.mul_mem_left c (hF g hg β hβ) }

abbrev defectConditions (I : Ideal R) (h : ℝ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n (twoBlock k a') I
    {β : Exponents N k n | ∃ i : ZMod N, h < (exponentOf β).weight (T.defectWeight i a a')}

abbrev deepForms (k n r d : ℕ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n 0 ⊥ {β : Exponents N k n | T.depth k n r β < d}

omit [NeZero N] in
lemma one_lt_P : (1 : ℝ) < T.P := by sorry

lemma one_lt_q : (1 : ℝ) < T.q := by sorry

omit [NeZero N] in

lemma frobenius_pow_congr (x : W) : (T.p : R) ∣ T.embedding (s + n) x - T.embedding s x ^ T.P ^
  n := by sorry

variable {n r i a a' g x}

omit [NeZero N] in
lemma sqrtPrime_ne_zero [CharZero R] : T.sqrtPrime ≠ 0 := by sorry

omit [NeZero N] in
lemma finite_residueField (T : FrobeniusCycle N W R) : Finite (IsLocalRing.ResidueField W) := by sorry

lemma p_dvd_embedding_of_mem_maximalIdeal {y : W} (hy_mem : y ∈ maximalIdeal W) :
    (T.p : R) ∣ T.embedding s y := by sorry

lemma p_dvd_letterMatrix_of_mem_parahoric_of_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = true) {i j : Fin k} (hij : τ i < τ j) :
    (T.p : R) ∣ T.letterMatrix s g i j := by sorry

lemma p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = false) {i j : Fin k} (hji : τ j < τ i) :
    (T.p : R) ∣ T.letterMatrix s g i j := by sorry

lemma p_dvd_letterMatrix_of_mem_parahoric {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (i j : Fin k) (h_even : T.isEven s = true → τ i < τ j)
    (h_odd : T.isEven s = false → τ j < τ i) : (T.p : R) ∣ T.letterMatrix s g i j := by sorry

lemma polyAction_X (T : FrobeniusCycle N W R) {g : GL (Fin k) W} {x : Fin k × ZMod N} :
    T.polyAction g (X x) = ∑ b : Fin k, C (T.letterMatrix x.2 g b x.1) * X (b, x.2) := by sorry

lemma diagonal_pow_depth (T : FrobeniusCycle N W R) {n r : ℕ} (t : R) :
    diagonal (fun β : Exponents N k n ↦ t ^ T.depth k n r β) =
      kroneckerPi fun s : ZMod N ↦
        symPowMatrix n (diagonal fun b : Fin k ↦ t ^ T.deepIndicator r (b, s)) := by sorry

lemma polyAction_polyOfCoeffs (T : FrobeniusCycle N W R) {n : ℕ} {g : GL (Fin k) W}
    (F : Exponents N k n → R) :
    T.polyAction g (polyOfCoeffs F) = polyOfCoeffs (T.letterRep n g *ᵥ F) := by sorry

seal Finset.sum in

lemma letterRep_map : (T.map φ).letterRep n g = (T.letterRep n g).map φ := by sorry

@[simp]
lemma one_add_val_sub_one_sub : 1 + (s - 1 - i).val = if s = i then N else (s - i).val := by sorry

lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤ T.q := by sorry

lemma five_le_q : (5 : ℝ) ≤ T.q := by sorry

lemma defectWeight_sub_mem_Icc (T : FrobeniusCycle N W R) {i : ZMod N} {a a' : Fin k} (s : ZMod N)
    (ha : a ≠ a') :
    T.defectWeight i a a' (T.rootVar a a' s) - T.defectWeight i a a' (T.rootVar a' a s) ∈
      Set.Icc 0 (3 / 2) := by sorry

lemma sum_P_pow_le (T : FrobeniusCycle N W R) (i : ZMod N) :
    ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) ≤ 2 * (T.q - 1) := by sorry

lemma abs_weight_defectWeight_le (T : FrobeniusCycle N W R) {i : ZMod N} {a a' : Fin k}
    {α : Fin k × ZMod N →₀ ℕ} {d : ℝ} (hα : ∀ s : ZMod N, ∑ b : Fin k, (α (b, s) : ℝ) ≤ d) :
    |α.weight (T.defectWeight i a a')| ≤ 2 * d := by sorry

end FrobeniusCycle

end New

end
