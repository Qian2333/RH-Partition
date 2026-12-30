import New.Congruences.Lifting.SafeMoves

namespace New.Lift.KummerChart.PairingSide

open Finset JumpLattice Period Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
variable {k : KummerChart Γ} {O : Coeffs} {S S' : PairingSide O}

lemma sum_cost_le_of_noMultipleNear {n : ℕ} {b : ℤ} (hb_gap : NoMultipleNear p n b) :
    ∑ y ∈ twoWindows n b ∪ twoWindows n (-b), k.cost 0 y ≤ (8 * n + 4) * k.differentBound := by sorry

lemma mem_twoWindows_union_iff {n : ℕ} {b y : ℤ} :
    y ∈ twoWindows n b ∪ twoWindows n (-b) ↔
      -n ≤ y ∧ y ≤ n ∨ b - n ≤ y ∧ y ≤ b + n ∨ -b - n ≤ y ∧ y ≤ -b + n := by sorry

lemma pointsOver_nonempty_of_steps_level_zero {κ stepCost : ℕ} {i : k.Letter} {c : S.paramLattice}
    {lo o o' : ℕ → ℤ → ℤ} {steps : Finset ℤ} (h_point : (S.pointsOver c i κ lo o).Nonempty)
    (h_steps : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), ∀ y : ℤ, o l u ≤ y → y < o' l u →
      l = 0 ∧ y ∈ steps)
    (h_cost : ∑ y ∈ steps, k.cost 0 y ≤ stepCost) :
    (S.pointsOver c i (κ + stepCost) (improvedOrders lo o') o').Nonempty := by sorry

lemma pointsOver_nonempty_of_noMultipleNear {κ : ℕ} {i : k.Letter} {c : S.paramLattice}
    {lo o : ℕ → ℤ → ℤ}
    {n : ℕ} {b : ℤ} (h_point : (S.pointsOver c i κ lo o).Nonempty) (hb_gap : NoMultipleNear p n b)
    (o' : ℕ → ℤ → ℤ)
    (h_steps : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), ∀ y : ℤ, o l u ≤ y → y < o' l u →
      l = 0 ∧ y ∈ twoWindows n b ∪ twoWindows n (-b)) :
    Set.Nonempty
      (S.pointsOver c i (κ + (8 * n + 4) * k.differentBound) (improvedOrders lo o') o') := by sorry

lemma pointsOver_nonempty_of_gap {a κ η stepCost : ℕ} {i : k.Letter}
    (h_kill : S.KillsCokernel i κ a)
    (h_gap : ∀ u ∈ S.jumpSet i, u ∉ Ico (-a : ℤ) 0) {steps : Finset ℤ}
    (h_steps : ∀ u ∈ S.jumpSet i, Ico (-u - a) (a + η - u) ⊆ steps)
    (h_cost : ∑ y ∈ steps, k.cost 0 y ≤ stepCost) (c : S.paramLattice.Carrier) :
    (S.pointsOver c i (κ + stepCost) (raisedOrdersAtZero 0) (plainDepth a η 1 0)).Nonempty := by sorry

lemma SidePairing.isScaledCupCoboundary_of_gap (P : S.SidePairing S') {a κ η H W : ℕ}
    {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ} {stepCost : ℕ}
    (h_kill_tateDual : ∀ i : k.Letter, P.tateDualSide.KillsCokernel i κ a)
    (h_kill : ∀ i : k.Letter, S.KillsCokernel i κ a)
    (h_kill' : ∀ i : k.Letter, S'.KillsCokernel i κ a)
    (h_window : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (S.jumpSet i))
    (h_window' : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S'.jumpSet i))
    (h_gap : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ∉ Ico (-a : ℤ) 0)
    (h_gap' : ∀ i : k.Letter, ∀ u ∈ S'.jumpSet i, u ∉ Ico (-a : ℤ) 0) (steps : k.Letter → Finset ℤ)
    (h_steps : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, Ico (-u - a) (a + η - u) ⊆ steps i)
    (h_steps' : ∀ i : k.Letter, ∀ u ∈ S'.jumpSet i, Ico (-u - a) (a + η - u) ⊆ steps i)
    (h_cost : ∀ i : k.Letter, ∑ y ∈ steps i, k.cost 0 y ≤ stepCost) (hH : 3 * κ + 2 * stepCost ≤ H)
    (c : S.paramLattice.Carrier) (c' : S'.paramLattice.Carrier) :
      P.IsScaledCupCoboundary H c c' := by sorry

lemma pointsOver_nonempty_of_near_steps {κ : ℕ} {i : k.Letter} {c : S.paramLattice.Carrier}
    {lo lo' o o' : ℕ → ℤ → ℤ} {n : ℕ} {β : ℤ} (hk : k.IsUnramified)
    (hβ_gap : NoMultipleNear p n β) (h_point : (S.pointsOver c i κ lo o).Nonempty)
    (h_steps : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), ∀ y : ℤ, o l u ≤ y → y < o' l u →
      l = 0 ∧ y ∈ twoWindows n β ∪ twoWindows n (-β))
    (h_exponent : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), lo' l u ≤ improvedOrders lo o' l u) :
    (S.pointsOver c i κ lo' o').Nonempty := by sorry

lemma pointsOver_nonempty_of_fitsWindows {a κ η W t n β : ℕ} {σ : ℤˣ} {i : k.Letter}
    (hk : k.IsUnramified) (h_kill : S.KillsCokernel i κ a) (hβ_gap : NoMultipleNear p n β)
    (h_window : FitsWindows η σ β W (S.jumpSet i)) (hat : a ≤ t) (hn : a + t + η + W ≤ n)
    (c : S.paramLattice.Carrier) : (S.pointsOver c i κ (raisedOrdersAtZero (-t))
      (plainDepth a t 1 0)).Nonempty := by sorry

lemma pointsOver_nonempty_of_jumps_nonpos {a η t n : ℕ} {β : ℤ} (hk : k.IsUnramified)
    (hβ_gap : NoMultipleNear p n β) (hn : a + t + η ≤ n)
    (h_nonpos : ∀ j : k.Letter, S.jumpSet j ⊆ Finset.Icc (-η : ℤ) 0) (c : S.paramLattice.Carrier)
      (i : k.Letter) :
    (S.pointsOver c i 0 (raisedOrdersAtZero 0) (plainDepth a t 1 0)).Nonempty := by sorry

lemma pointsOver_stopOrders_nonempty {a η : ℕ} {i : k.Letter} {c' : S'.paramLattice.Carrier}
  {t n : ℕ}
    {β : ℤ} {x₀' : S'.extensionLattice.Ambient} (hk : k.IsUnramified)
      (hβ_gap : NoMultipleNear p n β)
    (hn : a + t + η ≤ n) (hηt : η ≤ t) (h_nonpos : ∀ j : k.Letter,
      S'.jumpSet j ⊆ Finset.Icc (-η : ℤ) 0)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack 1) 0 (raisedOrdersAtZero 0) (plainDepth a t 1 0)) :
    (S'.pointsOver c' i 0 (stopOrders t 1) (plainDepth a t 1 t)).Nonempty := by sorry

lemma SidePairing.isScaledCupCoboundary_of_jumps_nonpos (P : S.SidePairing S') {a κ η H W : ℕ}
    {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hk : k.IsUnramified)
    (h_kill_tateDual : ∀ i : k.Letter, P.tateDualSide.KillsCokernel i κ a)
    (h_kill : ∀ i : k.Letter, S.KillsCokernel i κ a)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (S.jumpSet i))
    (h_nonpos : ∀ i : k.Letter, S'.jumpSet i ⊆ Finset.Icc (-η : ℤ) 0) (hH : 2 * κ ≤ H)
    (c : S.paramLattice.Carrier) (c' : S'.paramLattice.Carrier) :
      P.IsScaledCupCoboundary H c c' := by sorry

lemma SidePairing.isScaledCupCoboundary_of_killsCokernel (P : S.SidePairing S') {a κ η H W : ℕ}
    {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (h_kill_tateDual : ∀ i : k.Letter, P.tateDualSide.KillsCokernel i κ a)
    (h_kill : ∀ i : k.Letter, S.KillsCokernel i κ a)
    (h_kill' : ∀ i : k.Letter, S'.KillsCokernel i κ a)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (S.jumpSet i))
    (h_window' : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S'.jumpSet i))
    (h_gap_or_nonpos :

      (∀ (i : k.Letter) (u : ℤ), u ∈ S.jumpSet i ∨ u ∈ S'.jumpSet i → u ∉ Ico (-a : ℤ) 0) ∨

      k.IsUnramified ∧ ∀ i : k.Letter, S'.jumpSet i ⊆ Finset.Icc (-η : ℤ) 0)
    (hH : 3 * (κ + (8 * (6 * (a + η + W)) + 4) * k.differentBound) ≤ H)
    (c : S.paramLattice.Carrier) (c' : S'.paramLattice.Carrier) :
      P.IsScaledCupCoboundary H c c' := by sorry

end New.Lift.KummerChart.PairingSide
