import Lib.Cohomology.Etale.Basic
import Lib.General.Algebra.SeriesCongruences

section NullFrames

open Finset Matrix

lemma New.exists_det_dvd_and_dvd_mulVec {p : ℕ} [Fact p.Prime] {m : ℕ} (a : Fin m → valRingCp p)
    (α : valRingCp p) :
    ∃ u : Matrix (Fin m) (Fin m) (valRingCp p), u.det ∣ α ∧ ∀ k : Fin m, α ∣ (u *ᵥ a) k := by sorry

lemma New.exists_det_dvd_prod_and_dvd_mulVec {p : ℕ} [Fact p.Prime] {ι : Type*} {m : ℕ}
    (t : Finset ι) (A : ι → Fin m → valRingCp p) (α : ι → valRingCp p) :
    ∃ g : Matrix (Fin m) (Fin m) (valRingCp p),
      g.det ∣ ∏ i ∈ t, α i ∧ ∀ i ∈ t, ∀ k : Fin m, α i ∣ (g *ᵥ A i) k := by sorry

lemma New.dvd_sum_pow_mul_of_root_dvd {p : ℕ} [Fact p.Prime] {O n : Type*} [CommRing O] [Fintype n]
    {π : O} (hπ : π ∣ (p : O)) {e : ℕ} {root : O → O} (h_root : ∀ x : O, root x ^ p ^ e = x)
    {β y' : n → O} (h_dvd : root π ∣ ∑ a : n, root (y' a) * β a) :
    π ∣ ∑ a : n, β a ^ p ^ e * y' a := by sorry

lemma New.dotProduct_sum_mul {O n : Type*} [CommRing O] [Fintype n] {h : ℕ} (u : Fin h → O)
    (x : n → O) (y : n → ℕ → O) :
    (u ⬝ᵥ fun k : Fin h ↦ ∑ a : n, x a * y a k) =
      ∑ a : n, x a * (u ⬝ᵥ fun k : Fin h ↦ y a k) := by sorry

noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

structure New.CongruenceChoice where

  sourceEntries : ℕ → Bool

  sourcePairing : ℕ → Bool

  partnerEntries : ℕ → Bool

  partnerPairing : ℕ → Bool

inductive New.PairingSide

  | source

  | partner
  deriving DecidableEq

namespace New.PairingSide

instance : Fintype PairingSide where
  elems := {source, partner}
  complete side := by cases side <;> simp

def place {Φ : Type*} (side : PairingSide) (σ σ' : Φ) : Φ :=
  match side with
  | source => σ
  | partner => σ'

def rootExponent (side : PairingSide) (e : ℕ) : ℕ :=
  match side with
  | source => e
  | partner => 0

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : PairingSide → M) :
    ∑ side : PairingSide, f side = f source + f partner := by sorry

end New.PairingSide

namespace New.CongruenceChoice

def sourceCount (c : CongruenceChoice) (h : ℕ) : ℕ :=
  (if c.sourcePairing h then 1 else 0) + h * if c.sourceEntries h then 1 else 0

def partnerCount (c : CongruenceChoice) (h : ℕ) : ℕ :=
  (if c.partnerPairing h then 1 else 0) + h * if c.partnerEntries h then 1 else 0

noncomputable def cost (c : CongruenceChoice) (p e N : ℕ) (κ κ' : ℕ → ℕ) : ℝ :=
  ∑ h ∈ range N, (c.sourceCount h * κ h / p ^ e + c.partnerCount h * κ' h : ℝ)

def Covers (c : CongruenceChoice) (h h' : ℕ) : Prop :=
  c.partnerPairing h' ∧ h = 1 ∨ c.partnerEntries h' ∨
    c.sourcePairing h ∧ h' = 1 ∨ c.sourceEntries h

def imposes (c : CongruenceChoice) (h : ℕ) : PairingSide → Option (Fin h) → Bool
  | .source, none => c.sourcePairing h
  | .source, some _ => c.sourceEntries h
  | .partner, none => c.partnerPairing h
  | .partner, some _ => c.partnerEntries h

lemma sum_imposes_source (c : CongruenceChoice) (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .source form then 1 else 0) = c.sourceCount h := by sorry

lemma sum_imposes_partner (c : CongruenceChoice) (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .partner form then 1 else 0) = c.partnerCount h := by sorry

end New.CongruenceChoice

lemma New.exists_congruenceChoice_cost_eq_and_covers {Φ : Type*} [DecidableEq Φ] (p : ℕ)
    (κ : Φ → ℕ → ℕ) (N : ℕ) (marked : Finset Φ) (σ σ' : Φ) (e : ℕ) :
    ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ σ') = deductionTerm p κ N marked σ σ' e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ σ' h h' → c.Covers h h' := by sorry

def New.congruenceModulus {O Φ : Type*} [One O] [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ)
    (root : ℕ → O) (c : ℕ → Φ → CongruenceChoice) (τ : Φ) (h : ℕ) :
    S × Φ × PairingSide × Option (Fin h) → O :=
  fun (e, σ, side, form) ↦
    if side.place σ (pr e σ) = τ ∧ (c e σ).imposes h side form then root (side.rootExponent e)
    else 1

lemma New.norm_rpow_sum_cost_eq_prod_congruenceModulus {p : ℕ} [Fact p.Prime] {Φ : Type*}
    [Fintype Φ]
    [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ) (κ : Φ → ℕ → ℕ) {π : valRingCp p}
    {root : ℕ → valRingCp p} (h_root : ∀ e : ℕ, root e ^ p ^ e = π)
    (c : ℕ → Φ → CongruenceChoice) :
    ‖π‖ ^ ∑ e ∈ S, ∑ σ : Φ, (c e σ).cost p e N (κ σ) (κ (pr e σ)) =
      ∏ τ : Φ, ∏ h : Fin N,
        ‖∏ i : S × Φ × PairingSide × Option (Fin h), congruenceModulus pr S root c τ h i‖ ^
          κ τ h := by sorry

def New.newDirection {Φ n R : Type} [CommRing R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by sorry

end NullFrames
