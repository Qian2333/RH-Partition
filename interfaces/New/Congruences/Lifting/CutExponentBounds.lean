import New.Congruences.Lifting.LongGap
import New.Congruences.Lifting.SafeMoves

namespace New.Lift.KummerChart

section SparseThickLetters

open Period Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

structure Letter.IsNearestCut (i : k.Letter) (cut : k.Letter → Prop) (l : ℕ) : Prop where

  pos : 0 < l

  cut_stepBack : cut (i.stepBack l)

  not_cut : ∀ a ∈ Set.Ioo 0 l, ¬cut (i.stepBack a)

def Letter.HasSignBefore (i : k.Letter) (ε : k.Letter → ℤˣ) (β : k.Letter → ℕ) (η V l : ℕ)
    (ρ : ℤˣ) : Prop :=
  ∀ a < l, ε (i.stepBack a) = ρ ∨ β (i.stepBack a) + V ≤ η

structure Letter.IsLongGap (i : k.Letter) (ε : k.Letter → ℤˣ) (s β : k.Letter → ℕ)
    (η V J s₀ ω l t : ℕ) : Prop where

  isUnramified : k.IsUnramified

  five_le : 5 ≤ p

  shift_eq_zero : s (i.stepBack l) = 0

  pivot_add : t + (J + 1) = l

  lt_far_pivot : s₀ + ω * ∑ a ∈ range (J + 1), p ^ a < β (i.stepBack t)

  sign_ne_or_far_le : ∀ a < l, a ≠ t → ε (i.stepBack a) ≠ ε (i.stepBack t) ∨ β (i.stepBack a) + V ≤
    η

  low_le : η ≤ ω

  far_le : ∀ a < l, t < a → β (i.stepBack a) + V ≤ ω

def Letter.HasThinSuccessors (i : k.Letter) (T : k.Letter → Prop) (J : ℕ) : Prop :=
  ∀ t ≥ 1, t ≤ J → ¬T ((k.letterFrob ^ t) i)

lemma Letter.hasThinSuccessors_stepBack_add {T : k.Letter → Prop} {J : ℕ}
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (i : k.Letter) (r : ℕ) (h_after : ¬(i.stepBack r).HasThinSuccessors T J)
    (h_thick : T (i.stepBack r)) :
    (i.stepBack (r + (J + 1))).HasThinSuccessors T J := by sorry

inductive Letter.IsKillingCut (i : k.Letter) (s β : k.Letter → ℕ) (W J G s₀ κ : ℕ) : Prop

  | of_thin (shift_eq_zero : s i = 0)
      (next_le : ∀ t ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G)

  | of_isUnramified (shift_lt : s i < β i) (isUnramified : k.IsUnramified) (five_le : 5 ≤ p)
      (le_add_shift : s₀ ≤ κ + s i)

structure CutSizes (k : KummerChart Γ) (s β : k.Letter → ℕ) (W X δ κ b n J s₀ G : ℕ) : Prop where

  le_cost : n + p.log (2 * b) + (J + 1 + k.differentBound) * W + k.differentBound * G ≤ X

  cost_lt : 12 * ((J + 1) * X + δ) < κ

  ramification_mul_le : k.e * (2 * b) ≤ p ^ (J + 1) * δ

  ramification_le : 8 * k.e ≤ p ^ (J + 1)

  far_le : ∀ i : k.Letter, β i + s i + W ≤ 2 * b

  thin_le : G ≤ (p - 1) * n

  far_le_of_five_le : 5 ≤ p → ∀ i : k.Letter, β i + W ≤ (p - 3) * s₀

lemma Letter.IsKillingCut.shift_eq_zero_or_lt {i : k.Letter} {s β : k.Letter → ℕ} {W J G s₀ κ : ℕ}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : s i = 0 ∨ s i < β i ∧ k.differentBound = 0 := by sorry

def cutOrders (s η l : ℕ) : ℕ → ℤ → ℤ :=
  JumpLattice.improvedOrders (raisedOrdersAtZero (-s)) (PairingSide.standardDepth s η (l + 1))

def longGapDepth (l t r a : ℕ) (u : ℤ) : ℤ :=
  if a = t then r else if a < l then 1 else -u

noncomputable def Letter.windowSteps (i : k.Letter) (σ : k.Letter → ℤˣ) (s β : k.Letter → ℕ)
    (W J : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (range (2 * J + 2)).sigma fun a ↦ twoWindows ((if a = 0 then s i else 0) + W)
    ((if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a))

lemma CutSizes.sum_cost_windowSteps_le {σ : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {W X δ κ b n J s₀ G : ℕ} (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (hW : 4 ≤ W)
    {i : k.Letter} (h_shift : s i + W ≤ p * n) (h_zero : s i = 0 ∨ k.differentBound = 0) :
    κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, k.cost q.1 q.2 ≤ 25 * κ := by sorry

lemma _root_.New.Lift.FitsWindows.le_add {η b V W : ℕ} {ρ : ℤˣ} {U : Finset ℤ}
    (hU : FitsWindows η ρ b V U) (hW : V + η ≤ W) {u : ℤ} (hu : u ∈ U) : u ≤ b + W := by sorry

namespace PairingSide

variable {O : k.Coeffs} {S S' : PairingSide O}

lemma killsCokernel_zero_of_next_le {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_next : ∀ t ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) : S.KillsCokernel i κ 0 := by sorry

lemma killsCokernel_of_isKillingCut {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : S.KillsCokernel i κ (s i) := by sorry

lemma pointsOver_nonempty_of_sum_cost_le {c : S.paramLattice} {i : k.Letter} {e e' : ℕ}
    {o₁ o₀ o o' : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e o₁ o₀)
    (steps : Finset (Σ _ : ℕ, ℤ)) (h_cost : e + ∑ q ∈ steps, k.cost q.1 q.2 ≤ e')
    (h_steps : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ m : ℤ, o₀ a u ≤ m → m < o a u →
      ⟨a, m⟩ ∈ steps)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a),
      o' a u ≤ JumpLattice.improvedOrders o₁ o a u) :
    (S.pointsOver c i e' o' o).Nonempty := by sorry

lemma pointsOver_cutOrders_nonempty {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G : ℕ}
    {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    (h_cut : i.IsKillingCut s β W J G s₀ κ) {l : ℕ} (hl : l ≤ 2 * J + 1) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (cutOrders (s i) η l)
      (standardDepth (s i) η (l + 1))).Nonempty := by sorry

lemma mem_pointsOver_plainDepth_of_cutOrders {s β : k.Letter → ℕ} {η V W κ J s₀ G e : ℕ}
    {σ : ℤˣ} {i : k.Letter} {l : ℕ} {c : S.paramLattice} {x : S.extensionLattice.Ambient}
    (hU : FitsWindows η σ (β i) V (S.jumpSet i)) (h_cut : i.IsKillingCut s β W J G s₀ κ)
    (hx : x ∈ S.pointsOver c i e (cutOrders (s i) η l) (standardDepth (s i) η (l + 1))) :
    x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth (s i) η l η) := by sorry

lemma pointsOver_longGapDepth_nonempty {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (h_up : ∀ a : ℕ, a < l → a ≠ t → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b))).Nonempty := by sorry

lemma ruleBound_le_inf_add_longGapDepth {η l l₀ t r s a : ℕ} {u : ℤ} (ht : t < l) (hr : 0 < r)
    (h_down : a < l → a ≠ t → u ≤ η) (h_pivot : a = t → u < η + r) (v : ℤ) :
    ruleBound l 0 a (u + v) ≤
      (cutOrders s η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
        longGapDepth l t r a v := by sorry

lemma exists_mem_pointsOver_ruleBound_le_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {R R' : PairingSide O} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hR : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (R.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (hR' : ∀ i : k.Letter, FitsWindows η (-σ i) (β i) V (R'.jumpSet i))
    (h_sign : ∀ a < l, a ≠ t →
      σ (i.stepBack a) ≠ σ (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η) (c : R.paramLattice) :
    ∃ q ∈ R.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b)),
      ∀ a : ℕ, ∀ u ∈ R'.jumpSet (i.stepBack a), ∀ v : ℤ, ruleBound l 0 a (u + v) ≤
        (cutOrders (s i) η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
          longGapDepth l t (2 * b) a v := by sorry

lemma SidePairing.exists_stop_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_kill : h.tateDualSide.KillsCokernel (i.stepBack l) κ 0)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) {c : S.paramLattice} {c' : S'.paramLattice}
    {d d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i (25 * κ) (cutOrders (s i) η l) d)
    (hx' : x' ∈ S'.pointsOver c' i (25 * κ) (cutOrders (s i) η l) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀) :
    (∃ q ∈ S.stopPoints c i (25 * κ) η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i (25 * κ) η l,
        h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by sorry

lemma SidePairing.exists_stop_of_hasSignBefore {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ}
    {η V κ e : ℕ} (h : S.SidePairing S')
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i)) {i : k.Letter} {l s : ℕ}
    {ρ : ℤˣ} (hl : 0 < l) (h_kill : h.tateDualSide.KillsCokernel i κ s)
    (h_plain : i.HasSignBefore ε β η V l ρ) {c : S.paramLattice} {c' : S'.paramLattice}
    {d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx' : x' ∈ S'.pointsOver c' i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀) :
    (∃ q ∈ S.stopPoints c i e η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i e η l, h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by sorry

lemma SidePairing.jumps_le_of_fitsWindows {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ} {η V W : ℕ}
    (h : S.SidePairing S') (hW : V + 4 * η ≤ W)
    {i : k.Letter} (h_left : FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (h_right : FitsWindows η (ε i) (β i) V (S'.jumpSet i)) :
    (∀ w ∈ h.tateDualSide.jumpSet i, w ≤ β i + W) ∧
      (∀ u ∈ S.jumpSet i, u ≤ β i + W) ∧ ∀ u' ∈ S'.jumpSet i, u' ≤ β i + W := by sorry

lemma SidePairing.isScaledCupCoboundary_of_cut_windows {cut : k.Letter → Prop} {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G ω e : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (h_shift : ∀ i : k.Letter, s i + W ≤ p * n)
    (h_killing : ∀ i : k.Letter, cut i → i.IsKillingCut s β W J G s₀ κ)
    (h_cut_before : ∀ i : k.Letter, ∃ l ∈ Set.Ioc 0 (2 * J + 1), cut (i.stepBack l))
    (h_gap : ∀ (i : k.Letter) (l : ℕ), i.IsNearestCut cut l → ∃ t : ℕ,
      i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨ i.IsLongGap ε s β η V J s₀ ω l t)
    (he : 51 * κ ≤ e) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary e c c' := by sorry

lemma _root_.New.Lift.KummerChart.cutSizes_zero_shift {β : k.Letter → ℕ} {W X δ b J : ℕ}
    (hβ_le : ∀ i : k.Letter, β i ≤ max b W)
    (h_ram : 8 * k.e ≤ p ^ (J + 1)) (h_depth : k.e * (2 * (b + W)) ≤ p ^ (J + 1) * δ)
    (hX : 4 * (J + 1 + k.differentBound) * W + p.log (2 * (b + W)) ≤ X) :
    k.CutSizes (fun _ : k.Letter ↦ 0) β W X δ (12 * ((J + 1) * X + δ) + 1) (b + W) (2 * W) J
      ((b + 2 * W) / (p - 3) + 1) (2 * W) := by sorry

lemma _root_.New.Lift.KummerChart.IsUnramified.eight_mul_e_le_sq (hk : k.IsUnramified)
    (hp : 3 ≤ p) : 8 * k.e ≤ p ^ 2 := by sorry

lemma _root_.New.Lift.KummerChart.Letter.hasSignBefore_or_isLongGap {T : k.Letter → Prop}
    {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ} {η V b J G : ℕ} {i : k.Letter} {l : ℕ} (hη : 1 ≤ η)
    (hβ_thick : ∀ i : k.Letter, T i → β i = b) (hβ_thin : ∀ i : k.Letter, ¬T i → β i = G)
    (hG : G + V ≤ η)
    (h_unramified_or_constSign :
      k.IsUnramified ∧ 7 ≤ p ∧ 10 * p ^ J * η ≤ b ∨ ∀ i i' : k.Letter, ε i = ε i')
    (h_thick_positions : ∀ r : ℕ, r < l → T (i.stepBack r) → r = 0 ∨ r + (J + 1) = l) :
    ∃ t : ℕ, i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨
      i.IsLongGap ε (fun _ : k.Letter ↦ 0) β η V J ((b + 10 * η) / (p - 3) + 1) η l t := by sorry

lemma _root_.New.Lift.KummerChart.Letter.exists_hasThinSuccessors_stepBack {T : k.Letter → Prop}
    {J : ℕ} (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i)) (i : k.Letter) :
    ∃ l ∈ Set.Ioc 0 (2 * J + 1), (i.stepBack l).HasThinSuccessors T J := by sorry

lemma _root_.New.Lift.KummerChart.Letter.IsNearestCut.eq_zero_or_add_eq_of_hasThinSuccessors
    {T : k.Letter → Prop} {J l r : ℕ} {i : k.Letter}
    (h_nearest : i.IsNearestCut (fun i' : k.Letter ↦ i'.HasThinSuccessors T J) l)
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (hr : r < l) (h_thick : T (i.stepBack r)) : r = 0 ∨ r + (J + 1) = l := by sorry

lemma SidePairing.isScaledCupCoboundary_sparse_thick {T : k.Letter → Prop} [DecidablePred T]
    {ε : k.Letter → ℤˣ} {η V X δ b J G : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (if T i then b else G) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (if T i then b else G) V (S'.jumpSet i))
    (hG : G + V ≤ η) (hJ : 1 ≤ J) (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (h_unramified_or_constSign : k.IsUnramified ∧ 7 ≤ p ∧ 10 * p ^ J * η ≤ b ∨
      (∀ i i' : k.Letter, ε i = ε i') ∧ 8 * k.e ≤ p ^ (J + 1))
    (h_depth : k.e * (2 * (b + 5 * η)) ≤ p ^ (J + 1) * δ)
    (hX : 20 * (J + 1 + k.differentBound) * η + p.log (2 * (b + 5 * η)) ≤ X)
    (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary (10 ^ 3 * (δ + (J + 1) * X)) c c' := by sorry

lemma _root_.New.Lift.KummerChart.cutSizes_of_isUnramified {s β : k.Letter → ℕ} {W b G K : ℕ}
    (hk : k.IsUnramified) (hp : 7 ≤ p)
    (hβ_le : ∀ i : k.Letter, β i ≤ b) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hbK : b < K * p ^ 2) (hGK : 2 * G < K * p) (hWK : W ≤ K) :
    k.CutSizes s β W (3 * K + p.log (2 * (b + W))) (4 * K)
      (12 * (2 * (3 * K + p.log (2 * (b + W))) + 4 * K) + 1) (b + W) K 1 (b / p + 12 * K)
      (G + W) := by sorry

lemma _root_.New.Lift.KummerChart.Letter.isLongGap_two_zero {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W b G K : ℕ} (hk : k.IsUnramified) (hp : 7 ≤ p)
    {i : k.Letter} (hβ_pivot : β i = b) (hβ_prev : β (i.stepBack 1) = G)
    (h_shift : s (i.stepBack 2) = 0) (h_sign : ε (i.stepBack 1) ≠ ε (i.stepBack 0))
    (hG_le : G + 7 * K ≤ b / p) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) 2 0 := by sorry

lemma _root_.New.Lift.KummerChart.Letter.letterFrob_stepBack_succ (i : k.Letter) (a : ℕ) :
    k.letterFrob (i.stepBack (a + 1)) = i.stepBack a := by sorry

lemma _root_.New.Lift.KummerChart.Letter.cut_stepBack_one_or_two {cut T : k.Letter → Prop}
    (h_cut_thick : ∀ i : k.Letter, T i → cut i)
    (h_cut_thin : ∀ i : k.Letter, ¬T (k.letterFrob i) → cut i) (i : k.Letter) :
    cut (i.stepBack 1) ∨ cut (i.stepBack 2) := by sorry

lemma _root_.New.Lift.KummerChart.Letter.IsNearestCut.hasSignBefore_or_isLongGap_of_two_sizes
    {T : k.Letter → Prop} {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ} {η V W b G K : ℕ}
    {i : k.Letter} {l : ℕ} (h_nearest : i.IsNearestCut (fun i' : k.Letter ↦ s i' < β i') l)
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hβ_thick : ∀ i : k.Letter, T i → β i = b)
    (hβ_thin : ∀ i : k.Letter, ¬T i → β i = G) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hs_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i = 0)
    (h_cut_thick : ∀ i : k.Letter, T i → s i < β i)
    (h_cut_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i < β i)
    (hG_pos : 0 < G) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.HasSignBefore ε β η V l (ε (i.stepBack 0)) ∨
      i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) l 0 := by sorry

lemma SidePairing.isScaledCupCoboundary_any_pattern {T : k.Letter → Prop} [DecidablePred T]
    {ε : k.Letter → ℤˣ} {η V W b G K : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (if T i then b else G) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (if T i then b else G) V (S'.jumpSet i))
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hG_pos : 0 < G) (hGb : G ≤ b) (hbK : b < K * p ^ 2)
    (hGK : 2 * G < K * p) (hWK : W ≤ K) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary (10 ^ 4 * (K + p.log (2 * (b + W)))) c c' := by sorry

end PairingSide

end SparseThickLetters

end New.Lift.KummerChart
