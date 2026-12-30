import New.Congruences.Lifting.DeepPoints

section FewLowJumps

namespace New.Lift.KummerChart.PairingSide

open Submodule Finset JumpLattice Period Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

section DeepConstants

variable {k : KummerChart Γ} {O : k.Coeffs}

noncomputable def deepConstants (S : PairingSide O) (i : Letter) (t : ℤ) (c : ℕ → ℤ → ℤ) :
    Submodule ℤ_[p] (Ambient (k := k) (O := O) (L := S.trivialLattice)) :=
  (locKisinPart (S.extensionLattice.withOrders i (raisedOrdersAtZero t)) ⊓ S.deepElements i c).map
    S.localizedProjTrivial

def negativeWindowDepth (a η W b : ℕ) (l : ℕ) (u : ℤ) : ℤ :=
  if l = 0 then b + W + a + η
  else if l = 1 then W + 1 - u + (if |u| ≤ η then 2 * a else 0)
  else -u

def fewLowJumpsDepth (a η W b : ℕ) (ε : ℤˣ) : ℕ → ℤ → ℤ :=
  if ε = 1 then raisedOrdersAtZero (2 * a + η) else negativeWindowDepth a η W b

variable {S : k.PairingSide O} {i : k.Letter} {c : ℕ → ℤ → ℤ}

lemma mem_locKisinPart_kerWithOrders_iff {x : S.extensionLattice.kisinLoc} :
    x ∈ locKisinPart (S.kerWithOrders i c) ↔
      (x : S.extensionLattice.Ambient) ∈ S.extensionLattice.withOrders i c ∧ S.projTrivial.wittMap x
        = 0 := by sorry

lemma mem_deepElements_iff_mem_range_and_invariantsMod {x : S.extensionLattice.kisinLoc} :
    x ∈ S.deepElements i c ↔
      S.localizedProjTrivial x ∈ (S.constantAt i).range ∧
      (x : S.extensionLattice.Ambient) ∈ invariantsMod (S.extensionLattice.withOrders i c) := by sorry

lemma natCast_dvd_frobE_zero_pow_sub_frobE (hk : k.IsUnramified) (a : ℕ) :
    (p : k.S) ∣ k.frobE 0 ^ p ^ a - k.frobE a := by sorry

lemma exists_isOperatorOfCost_zero_mem_deepElements (hk : k.IsUnramified) {N : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + N), ¬(p : ℤ) ∣ n) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc, S.IsOperatorOfCost 0 A ∧
      ∀ w ∈ S.deepElements i (raiseOrdersAt c 0),
        A w ∈ S.deepElements i fun (l : ℕ) (v : ℤ) ↦ c l v + if 0 = l then N else 0 := by sorry

lemma exists_sub_mem_deepElements_of_smul_sub_mem (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    {x w : S.extensionLattice.kisinLoc}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hx : x ∈ S.deepElements i c) (hw : w ∈ locKisinPart (S.kerWithOrders i (raiseOrdersAt c 0)))
    (h_deep : (p : ℤ_[p]) • x - w ∈ S.deepElements i (raiseOrder c a u)) :
    ∃ m ∈ locKisinPart (S.kerWithOrders i c),
      x - m ∈ S.deepElements i (raiseOrder c a u) := by sorry

lemma exists_isOperatorOfCost_mem_deepElements_raiseOrder (a : ℕ) (u : ℤ) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (k.cost a (c a u)) A ∧
      ∀ x ∈ S.deepElements i c, A x ∈ S.deepElements i (raiseOrder c a u) := by sorry

lemma exists_sum_smul_sub_mem_deepElements (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v)
    (x : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1) → S.extensionLattice.kisinLoc)
    (hx : ∀ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1), x j ∈ S.deepElements i c)
    (h_split : ∀ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1),
      ∃ x' ∈ S.deepElements i (raiseOrder c a u),
        ∃ m ∈ locKisinPart (S.kerWithOrders i c), x' + m = (p : ℤ_[p]) • x j) :
    ∃ β : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1) → ℤ_[p],
      (∃ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1), β j = 1) ∧
      ∃ m ∈ locKisinPart (S.kerWithOrders i c),
        ∑ j, β j • x j - m ∈ S.deepElements i (raiseOrder c a u) := by sorry

lemma relLength_deepConstants_raiseOrder_le (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hc_ge : ∀ l : ℕ, ∀ v ∈ S.jumpSet (i.stepBack l), -v ≤ c l v)
    (h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 (raiseOrder c a u)) ≤
      (k.cost a (c a u) * (k.f * S.jumpMultiplicity (i.stepBack a) u) : ℕ) := by sorry

lemma sigma_Ico_raiseOrder (U : Finset ℤ) (a : ℕ) (u : ℤ) (d : ℤ → ℤ) :
    (U.sigma fun v : ℤ ↦ Ico (raiseOrder c a u a v) (d v)) =
      (U.sigma fun v : ℤ ↦ Ico (c a v) (d v)).erase ⟨u, c a u⟩ := by sorry

lemma relLength_deepConstants_le_sum_cost (hk : k.IsUnramified) {a : ℕ} {c' : ℕ → ℤ → ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a))) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (∑ s ∈ (S.jumpSet (i.stepBack a)).sigma fun u : ℤ ↦ Ico (c a u) (c' a u),
        k.cost a s.snd * (k.f * S.jumpMultiplicity (i.stepBack a) s.fst) : ℕ) := by sorry

lemma relLength_deepConstants_le (c' : ℕ → ℤ → ℤ) (hk : k.IsUnramified) {η : ℕ} {n r : Letter → ℕ}
    (hn : ∀ j : Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (a costAll costLow : ℕ) (h_free : ∀ v : ℤ, ∀ y ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ y)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a)))
    (h_cost : ∀ u ∈ S.jumpSet (i.stepBack a),
      ∑ y ∈ Ico (c a u) (c' a u), k.cost a y ≤
        costAll + if u ∈ Icc (-η : ℤ) η then costLow else 0) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (costAll * r (i.stepBack a) + costLow * n (i.stepBack a) : ℕ) := by sorry

end DeepConstants

lemma pointsOver_raisedOrdersAtZero_nonempty {k : KummerChart Γ} {O : k.Coeffs}
    (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ} {b : Letter → ℕ}
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    {X : PairingSide O} (x : X.paramLattice) (i : Letter) (κ s : ℕ) (t : ℤ)
    (h_top : ∀ j : Letter, ∀ u ∈ X.jumpSet j, u ≤ ((p - 3) * (κ + s) : ℕ))
    (h_near : ∀ u ∈ X.jumpSet i, ∀ y : ℤ, -s - u ≤ y → y < t - u →
      y ∈ twoWindows (6 * (a + η + W)) (b i) ∪ twoWindows (6 * (a + η + W)) (-b i)) :
    (X.pointsOver x i κ (improvedOrders (raisedOrdersAtZero (-s)) (raisedOrdersAtZero t))
      (raisedOrdersAtZero t)).Nonempty := by sorry

lemma pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b : Letter → ℕ} {ε : Letter → ℤˣ}
    (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
    (d : S.paramLattice) :
    (S.pointsOver d i s (improvedOrders (raisedOrdersAtZero (-(a - s : ℕ)))
      (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η))).Nonempty := by sorry

lemma pow_smul_constantAt_mem_deepConstants {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : k.Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (_hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
    (d : S.paramLattice) {t : ℤ}
    (ht : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), raisedOrdersAtZero t l u ≤
      improvedOrders (raisedOrdersAtZero (-(a - s : ℕ))) (raisedOrdersAtZero (2 * a + η)) l u) :
    p ^ s • S.constantAt i d ∈ S.deepConstants i t (raisedOrdersAtZero (2 * a + η)) := by sorry

lemma relLength_deepConstants_add_one_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) {a : ℕ} {s t : ℤ} (ht_neg : t < 0)
    (hts : t < s)
    (h_kill : ∀ d : S.paramLattice, p ^ a • S.constantAt i d ∈ S.deepConstants i (t + 1)
      (raisedOrdersAtZero s)) :
    relLength (S.deepConstants i t (raisedOrdersAtZero s))
      (S.deepConstants i (t + 1) (raisedOrdersAtZero s)) ≤
      (a * (k.f * S.jumpMultiplicity i t) : ℕ) := by sorry

lemma relLength_constantAt_range_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n : Letter → ℕ} {ε : Letter → ℤˣ} (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j) (i : Letter) :
    relLength (S.constantAt i).range (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η))) ≤
      (a * n i : ℕ) := by sorry

lemma sum_cost_zero_eq_padicValNat_factorial {k : KummerChart Γ} (hk : k.IsUnramified) (N : ℕ) :
    ∑ m ∈ Ico (0 : ℤ) (N + 1), k.cost 0 m = padicValNat p N.factorial := by sorry

lemma sum_cost_zero_le {k : KummerChart Γ} (hk : k.IsUnramified) {N m : ℕ} (hN : N ≤ (p - 1) * m) :
    ∑ y ∈ Ico (0 : ℤ) (N + 1), k.cost 0 y ≤ m := by sorry

lemma sum_cost_zero_Ico_multiple_le {k : KummerChart Γ} (hk : k.IsUnramified) (hp : 5 ≤ p)
    {a η W β : ℕ} {u t : ℤ}
    (h_top : β + W + η ≤ (p - 3) * a) (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ))
    (hu : (-η ≤ u ∧ u ≤ η) ∨ (β ≤ -u ∧ -u ≤ β + W)) (ht_dvd : (p : ℤ) ∣ t)
    (_ht_ge : β + W + a + η ≤ t) (ht_lt : t < β + W + a + η + p) :
    ∑ y ∈ Ico (2 * a + η - u) t, k.cost 0 y ≤ if u ∈ Icc (-η : ℤ) η then a + 1 else 0 := by sorry

lemma sum_cost_one_Ico_negativeWindowDepth_le {k : KummerChart Γ} (hk : k.IsUnramified)
    {a η W β : ℕ} (β' : ℕ) {σ : ℤˣ} {U : Finset ℤ} {u : ℤ} (h_far : 6 * (a + η + W) < β)
    (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ)) (h_window : FitsWindows η σ β W U)
    (hu : u ∈ U) :
    ∑ y ∈ Ico (-u) (negativeWindowDepth a η W β' 1 u), k.cost 1 y ≤
      3 * (W + 1) + if u ∈ Icc (-η : ℤ) η then 6 * a else 0 := by sorry

lemma relLength_deepConstants_negativeWindowDepth_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (i : k.Letter) (hε : ε i = -1) :
    relLength (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η)))
        (S.deepConstants i 0 (negativeWindowDepth a η W (b i))) ≤
      ↑((a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by sorry

lemma relLength_constantAt_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j) (i : k.Letter) :
    relLength (S.constantAt i).range (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))) ≤
      ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by sorry

lemma tateDualSide_jump_near {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O} {i : Letter}
    {η W : ℕ} {T : PairingSide O} (P : SidePairing T S) {σ : ℤˣ} {β : ℕ}
    (hT_window : FitsWindows η (-σ) β W (T.jumpSet i))
    (hS_window : FitsWindows η σ β W (S.jumpSet i)) {u : ℤ}
    (hu : u ∈ P.tateDualSide.jumpSet i) :
    (-(2 * η + W + 1) ≤ u ∧ u ≤ 2 * η + W) ∨
      (β ≤ u + η + 1 ∧ u + 1 ≤ β + W + η) ∨
      (β ≤ -u + η ∧ -u ≤ β + W + η + 1) := by sorry

lemma tateDualSide_jump_le {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O} {a η W : ℕ}
    {b : Letter → ℕ} {ε : Letter → ℤˣ}
    (hb_le : ∀ i : Letter, b i + W + η ≤ (p - 3) * a) (hb_gt : ∀ i : Letter, 6 * (a + η + W) < b i)
    (hS_window : ∀ i : Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    {T : PairingSide O} (P : SidePairing T S)
    (hT_window : ∀ j : Letter, FitsWindows η (-ε j) (b j) W (T.jumpSet j)) (j : Letter) (u : ℤ)
    (hu : u ∈ P.tateDualSide.jumpSet j) : u ≤ ((p - 3) * a : ℕ) := by sorry

lemma improvedOrders_add_negativeWindowDepth_one_pos {a η W : ℕ} {σ : ℤˣ} {β β' : ℕ}
    {U V : Finset ℤ}
    {u v : ℤ} (h_far : 6 * (a + η + W) < β) (hU_window : FitsWindows η (-σ) β W U) (hu : u ∈ U)
    (hV_window : FitsWindows η σ β W V) (hv : v ∈ V) :
    0 < improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero a) 0 (-u - v - 1) +
      min (-u) (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)) 0 u) +
      negativeWindowDepth a η W β' 1 v := by sorry

lemma isSafeMoveFst_of_negativeWindowDepth {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O}
    (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ} {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (hS_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hη : 1 ≤ η) {T : k.PairingSide O} (P : T.SidePairing S)
    (hT_window : ∀ j : k.Letter, FitsWindows η (-ε j) (b j) W (T.jumpSet j)) {c : T.paramLattice}
    {d : S.paramLattice} {i : k.Letter} {o' : ℕ → ℤ → ℤ} {x₀ x : T.extensionLattice.Ambient}
    {x' : S.extensionLattice.Ambient}
    (hx : x ∈ T.pointsOver c i 0
      (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η)))
    (hx₀ : x₀ ∈ T.pointsOver c (i.stepBack 1) 0
      (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η)))
    (hx' : x' ∈ S.pointsOver d i 0 o' (negativeWindowDepth a η W (b i))) :
    P.IsSafeMoveFst 0 (FrobGroup.φ ^ 1 • x₀ - x) x' := by sorry

lemma relLength_iInf_comap_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    (hn : ∀ i : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i u ≤ n i)
    (hr : ∀ i : k.Letter, ∑ u ∈ S.jumpSet i, k.f * S.jumpMultiplicity i u ≤ r i) :
    relLength (⊤ : Submodule ℤ_[p] S.paramLattice)
        (⨅ i : k.Letter, (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap
          (S.constantAt i)) ≤
      (11 * ∑ i : k.Letter, (n i * (a + 1) + r i * (W + 1)) : ℕ) := by sorry

lemma exists_relLength_le_and_isScaledCupCoboundary {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (hb_le : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    (hn_low : ∀ i : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i u ≤ n i)
    (hr_all : ∀ i : k.Letter, ∑ u ∈ S.jumpSet i, k.f * S.jumpMultiplicity i u ≤ r i) (hη : 1 ≤ η) :
    ∃ V : Submodule ℤ_[p] S.paramLattice,
      relLength (⊤ : Submodule ℤ_[p] S.paramLattice) V ≤
        (11 * ∑ i : k.Letter, (n i * (a + 1) + r i * (W + 1)) : ℕ) ∧
      ∀ (T : k.PairingSide O) (P : T.SidePairing S) (c : T.paramLattice),
        (∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (T.jumpSet i)) →
        ∀ d ∈ V, P.IsScaledCupCoboundary 0 c d := by sorry

end New.Lift.KummerChart.PairingSide

end FewLowJumps
