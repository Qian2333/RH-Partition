import New.Congruences.Lifting.SidePoints

noncomputable section

namespace New.Lift.KummerChart

open Period Submodule FrobGroup Module Finset JumpLattice Pairing Equiv Fintype LinearMap Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

lemma wittPairing_constantAt_and_extensionForm (i : k.Letter) :
    letI B := JumpLattice.wittPairing (C := S.kerLattice) (.lsmul O S.Carrier)
    (∀ w : S.Ambient, B (P.tateDualSide.constantAt i 1) w = S.letterProj i w) ∧
    ∀ (n : P.tateDualSide.extensionLattice.Ambient) (w : S.Ambient) (y : S'.Ambient),
      DiagTensor.map (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp)
          (JumpLattice.wittPairing (C := tateLattice O) P.extensionForm n
            (JumpLattice.wittPairing (C := S.tensorLattice S')
              (TensorProduct.mk O S.Carrier S'.Carrier) w y)) =
        P.wittPairing (B (P.tateDualSide.projTrivial.wittMap n) w) y := by sorry

lemma antitone_shiftedOrders (h_anti : ∀ a : ℕ, Antitone (o a)) (l : ℕ) (n : ℤ) (a : ℕ) :
    Antitone (shiftedOrders l n o a) := by sorry

lemma z_mem_wittOfMaxIdeal : k.z.1 ∈ wittOfMaxIdeal := by sorry

lemma z_smul_map_mem_smallPart {ξ : (tateLattice O).Ambient}
    (hξ : ξ ∈ (tateLattice O).ainfLattice) :
    k.z.1 • DiagTensor.map (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp) ξ ∈ smallPart
      P.exponent := by sorry

lemma SidePairing.isSafe_of_orders {l κ : ℕ} {wOrders yOrders νOrders νDepth : ℕ → ℤ → ℤ}
    {w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}
    {ν : P.tateDualSide.extensionLattice.Ambient}
    (hν : ν ∈ P.tateDualSide.pointsOver 1 (i.stepBack l) κ νOrders νDepth)
    (h_anti : ∀ a : ℕ, Antitone (νOrders a))
    (hw : w ∈ S.kerWithOrders i wOrders) (hy : y ∈ S'.kerWithOrders i yOrders)
    (h_pos : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      0 < shiftedOrders l 0 νOrders a (-u - u' - 1) + wOrders a u + yOrders a u') :
    P.IsSafe κ (k.zTauUnit • w) y ∧ P.IsSafe κ w (k.zTauUnit • y) := by sorry

lemma SidePairing.isSafeMoveFst_of_orders {c' : S'.paramLattice} {l κ e' : ℕ}
    {wOrders yDepth yOrders νOrders νDepth : ℕ → ℤ → ℤ}
    {w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}
    {ν : P.tateDualSide.extensionLattice.Ambient}
    (hν : ν ∈ P.tateDualSide.pointsOver 1 (i.stepBack l) κ νOrders νDepth)
    (h_anti : ∀ a : ℕ, Antitone (νOrders a))
    (hw : w ∈ S.kerWithOrders i wOrders) (hy : y ∈ S'.pointsOver c' i e' yOrders yDepth)
    (h_pos : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      0 < shiftedOrders l 0 νOrders a (-u - u' - 1) + wOrders a u + yDepth a u') :
    P.IsSafeMoveFst κ w y := by sorry

lemma SidePairing.isSafeMoveSnd_of_orders {l κ e : ℕ}
    {xDepth yOrders xOrders νOrders νDepth : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}
    {ν : P.tateDualSide.extensionLattice.Ambient}
    (hν : ν ∈ P.tateDualSide.pointsOver 1 (i.stepBack l) κ νOrders νDepth)
    (h_anti : ∀ a : ℕ, Antitone (νOrders a))
    (hx : x ∈ S.pointsOver c i e xOrders xDepth) (hy : y ∈ S'.kerWithOrders i yOrders)
    (h_pos : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      0 < shiftedOrders l 0 νOrders a (-u - u' - 1) + xDepth a u + yOrders a u') :
    P.IsSafeMoveSnd κ x y := by sorry

lemma mem_letterPart_of_mem_pointsOver (hx : x ∈ S.pointsOver c i e o o') :
    x ∈ S.extensionLattice.letterPart i := by sorry

open scoped Classical in

lemma eq_ite_add_one_of_isLeast_cut {cut : k.Letter → Prop} {l : k.Letter → ℕ}
    (h_least : ∀ i : k.Letter, IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i))
    (i : k.Letter) : l i = (if cut (i.stepBack 1) then 0 else l (i.stepBack 1)) + 1 := by sorry

end Points

lemma liesOver_of_mem_pointsOver {e : ℕ} {o d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o d) : S.LiesOver c i e x := by sorry

lemma liesOver_phi_pow_smul {e l : ℕ} {o d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c (i.stepBack l) e o d) : S.LiesOver c i e (φ ^ l • x) := by sorry

lemma projTrivial_sum_of_liesOver {e : ℕ} {x : k.Letter → S.extensionLattice.Ambient}
    (hx : ∀ i : k.Letter, S.LiesOver c i e (x i)) :
    S.projTrivial.wittMap (∑ i : k.Letter, x i) = p ^ e • DiagTensor.mk 1 c := by sorry

lemma mem_pointsOver_of_le {e : ℕ} {o₁ o₂ d₁ d₂ : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o₁ d₁)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), o₂ a u ≤ o₁ a u)
    (h_depth : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), d₂ a u ≤ d₁ a u) :
    x ∈ S.pointsOver c i e o₂ d₂ := by sorry

lemma mem_pointsOver_of_exponent_le {e : ℕ} {o₁ o₂ d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o₁ d)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), o₂ a u ≤ o₁ a u) :
    x ∈ S.pointsOver c i e o₂ d := by sorry

lemma mem_pointsOver_raisedOrdersAtZero_of_gap {e : ℕ} {t h₀ : ℤ} {o d : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e o d) (h₀_nonneg : 0 ≤ h₀)
    (h_gap : ∀ u ∈ S.jumpSet i, -t ≤ u → -h₀ ≤ u)
    (h_pole : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), raisedOrdersAtZero (-t) a u ≤ o a u)
    (h_depth : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), raisedOrdersAtZero 0 a u ≤ d a u) :
    x ∈ S.pointsOver c i e (raisedOrdersAtZero (-h₀)) d := by sorry

lemma mem_stopPoints_of_le {e η l : ℕ} {o d : ℕ → ℤ → ℤ} {q : S.extensionLattice.Ambient}
    (hq : q ∈ S.pointsOver c i e o d)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), stopOrders η l a u ≤ o a u) :
    q ∈ S.stopPoints c i e η l := by sorry

lemma mem_stopPoints_of_mem_pointsOver {e η l : ℕ} {d : ℕ → ℤ → ℤ} {q : S.extensionLattice.Ambient}
    (hq : q ∈ S.pointsOver c i e (stopOrders η l) d) : q ∈ S.stopPoints c i e η l := by sorry

lemma shiftedOrders_raisedOrdersAtZero_add_ruleBound (l t a : ℕ) (u u' : ℤ) :
    shiftedOrders l 0 (raisedOrdersAtZero (-t)) a (-u - u' - 1) + ruleBound l t a (u + u') = 1 := by sorry

lemma raisedOrdersAtZero_mono {t t' : ℤ} (h_le : t ≤ t') (a : ℕ) (u : ℤ) :
    raisedOrdersAtZero t a u ≤ raisedOrdersAtZero t' a u := by sorry

lemma antitone_raisedOrdersAtZero (t : ℤ) (a : ℕ) : Antitone (raisedOrdersAtZero t a) := by sorry

lemma SidePairing.isSafeMoveFst_of_killsCokernel {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e' l t : ℕ} {o o' d' : ℕ → ℤ → ℤ}
    {y : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack l) κ t) (hy : y ∈ S.kerWithOrders i o)
    (hx' : x' ∈ S'.pointsOver c' i e' o' d')
    (h_sum : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      ruleBound l t a (u + u') ≤ o a u + d' a u') :
    P.IsSafeMoveFst κ y x' := by sorry

lemma SidePairing.isSafeMoveSnd_of_killsCokernel {P : S.SidePairing S'}
    {κ e l t : ℕ} {o o' d : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} {y' : S'.extensionLattice.Ambient}
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack l) κ t) (hy' : y' ∈ S'.kerWithOrders i o')
    (hx : x ∈ S.pointsOver c i e o d)
    (h_sum : ∀ a : ℕ, ∀ u' ∈ S'.jumpSet (i.stepBack a), ∀ u ∈ S.jumpSet (i.stepBack a),
      ruleBound l t a (u' + u) ≤ o' a u' + d a u) :
    P.IsSafeMoveSnd κ x y' := by sorry

lemma ruleBound_le_inf_add_shiftedOrders {l l₀ : ℕ} (hl₀ : 0 < l₀) (t₀ η a : ℕ) (u v : ℤ) :
    ruleBound l t₀ a (u + v) ≤
      (stopOrders η l ⊓ shiftedOrders l 0 (raisedOrdersAtZero (-η))) a u +
        shiftedOrders l 1 (standardDepth t₀ η l₀) a v := by sorry

lemma ruleBound_zero_le_inf_add_standardDepth {l : ℕ} (hl : 0 < l) (t η a : ℕ) (u v : ℤ) :
    ruleBound 0 t a (u + v) ≤
      (raisedOrdersAtZero (-η) ⊓ stopOrders η l) a u + standardDepth t η l a v := by sorry

lemma SidePairing.exists_isSafePath_of_stop {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η l l₀ t t₀ : ℕ}
    {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hl : 0 < l) (hl₀ : 0 < l₀) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_kill₀ : P.tateDualSide.KillsCokernel (i.stepBack l) κ t₀)
    (hx : x ∈ S.standardPoints c i e t η l) (hx' : x' ∈ S'.standardPoints c' i e' t η l)
    (hx₀ : x₀ ∈ S.standardPoints c (i.stepBack l) e t₀ η l₀)
    (hx₀' : x₀' ∈ S'.standardPoints c' (i.stepBack l) e' t₀ η l₀)
    (h_stop : (∃ q ∈ S.stopPoints c i e η l, P.IsSafeMoveSnd κ q (φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i e' η l, P.IsSafeMoveFst κ (φ ^ l • x₀ - x) q') :
    ∃ (w : S.extensionLattice.Ambient) (w' : S'.extensionLattice.Ambient),
      S.LiesOver c i e w ∧ S'.LiesOver c' i e' w' ∧
      P.IsSafePath κ (φ ^ l • x₀) w x (φ ^ l • x₀') w' x' := by sorry

lemma SidePairing.isSafeMoveSnd_cocycle {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η d l t : ℕ}
    {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient} (hl : 0 < l)
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack d) κ t)
    (hx : x ∈ S.standardPoints c (i.stepBack d) e t η l)
    (hx' : x' ∈ S'.standardPoints c' (i.stepBack d) e' t η l) (g : k.galMonoid) :
    P.IsSafeMoveSnd κ (φ ^ d • x) (g • φ ^ d • x' - φ ^ d • x') := by sorry

lemma isSafePath_refl {P : S.SidePairing S'} {κ : ℕ} (x : S.extensionLattice.Ambient)
    (x' : S'.extensionLattice.Ambient) : P.IsSafePath κ x x x x' x' x' := by sorry

lemma smul_sub_mem_letterPart {x : S.extensionLattice.Ambient} (g : k.galMonoid)
    (hx : x ∈ S.extensionLattice.letterPart i) : g • x - x ∈ S.extensionLattice.letterPart i := by sorry

lemma isSafeMoveFst_sum {P : S.SidePairing S'} {κ : ℕ} {y : k.Letter → S.extensionLattice.Ambient}
    {x' : k.Letter → S'.extensionLattice.Ambient}
    (hy : ∀ i : k.Letter, y i ∈ S.extensionLattice.letterPart i)
    (hx' : ∀ i : k.Letter, x' i ∈ S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafeMoveFst κ (y i) (x' i)) :
    P.IsSafeMoveFst κ (∑ i : k.Letter, y i) (∑ i : k.Letter, x' i) := by sorry

lemma isSafeMoveSnd_sum {P : S.SidePairing S'} {κ : ℕ} {x : k.Letter → S.extensionLattice.Ambient}
    {y' : k.Letter → S'.extensionLattice.Ambient}
    (hx : ∀ i : k.Letter, x i ∈ S.extensionLattice.letterPart i)
    (hy' : ∀ i : k.Letter, y' i ∈ S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafeMoveSnd κ (x i) (y' i)) :
    P.IsSafeMoveSnd κ (∑ i : k.Letter, x i) (∑ i : k.Letter, y' i) := by sorry

lemma SidePairing.isScaledCupCoboundary_of_isSafePath {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' N : ℕ} {y w x : k.Letter → S.extensionLattice.Ambient}
    {y' w' x' : k.Letter → S'.extensionLattice.Ambient}
    (hy : ∀ i : k.Letter, S.LiesOver c i e (y i)) (hy' : ∀ i : k.Letter, S'.LiesOver c' i e' (y' i))
    (hw : ∀ i : k.Letter, S.LiesOver c i e (w i)) (hw' : ∀ i : k.Letter, S'.LiesOver c' i e' (w' i))
    (hx : ∀ i : k.Letter, S.LiesOver c i e (x i)) (hx' : ∀ i : k.Letter, S'.LiesOver c' i e' (x' i))
    (h_phi : φ • ∑ i : k.Letter, x i = ∑ i : k.Letter, y i)
    (h_phi' : φ • ∑ i : k.Letter, x' i = ∑ i : k.Letter, y' i)
    (h_cocycles : ∀ (i : k.Letter) (g : k.galMonoid), P.IsSafeMoveSnd κ (x i) (g • x' i - x' i))
    (h_path : ∀ i : k.Letter, P.IsSafePath κ (y i) (w i) (x i) (y' i) (w' i) (x' i))
    (hN : e + e' + κ ≤ N) : P.IsScaledCupCoboundary N c c' := by sorry

lemma SidePairing.isScaledCupCoboundary_of_stops {S S' : PairingSide O} {c : S.paramLattice}
    {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η N : ℕ} (cut : k.Letter → Prop) (l t : k.Letter → ℕ)
    (x : k.Letter → S.extensionLattice.Ambient) (x' : k.Letter → S'.extensionLattice.Ambient)
    (hl_least : ∀ i : k.Letter, IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i))
    (h_kill : ∀ i : k.Letter, cut i → P.tateDualSide.KillsCokernel i κ (t i))
    (hx : ∀ i : k.Letter, cut i → x i ∈ S.standardPoints c i e (t i) η (l i))
    (hx' : ∀ i : k.Letter, cut i → x' i ∈ S'.standardPoints c' i e' (t i) η (l i))
    (h_stop : ∀ i : k.Letter, cut i →
      (∃ q ∈ S.stopPoints c i e η (l i),
        P.IsSafeMoveSnd κ q (φ ^ l i • x' (i.stepBack (l i)) - x' i)) ∨
      ∃ q' ∈ S'.stopPoints c' i e' η (l i),
        P.IsSafeMoveFst κ (φ ^ l i • x (i.stepBack (l i)) - x i) q')
    (hN : e + e' + κ ≤ N) : P.IsScaledCupCoboundary N c c' := by sorry

lemma SidePairing.isScaledCupCoboundary_of_stops_at_all_letters {c' : S'.paramLattice}
    {P : S.SidePairing S'} {κ e e' t η N : ℕ}
    (x : k.Letter → S.extensionLattice.Ambient) (x' : k.Letter → S'.extensionLattice.Ambient)
    (h_kill : ∀ i : k.Letter, P.tateDualSide.KillsCokernel i κ t)
    (hx : ∀ i : k.Letter, x i ∈ S.standardPoints c i e t η 1)
    (hx' : ∀ i : k.Letter, x' i ∈ S'.standardPoints c' i e' t η 1)
    (h_stop : ∀ i : k.Letter,
      (∃ q ∈ S.stopPoints c i e η 1, P.IsSafeMoveSnd κ q (φ ^ 1 • x' (i.stepBack 1) - x' i)) ∨
      ∃ q' ∈ S'.stopPoints c' i e' η 1, P.IsSafeMoveFst κ (φ ^ 1 • x (i.stepBack 1) - x i) q')
    (hN : e + e' + κ ≤ N) : P.IsScaledCupCoboundary N c c' := by sorry

lemma forall_mem_U_stepBack_of_lt_one {Q : ℤ → Prop} (hQ : ∀ u ∈ S.jumpSet i, Q u) :
    ∀ a : ℕ, a < 1 → ∀ u ∈ S.jumpSet (i.stepBack a), Q u := by sorry

lemma mem_stopPoints_of_down {e t η l : ℕ} {x : S.extensionLattice.Ambient} (hl : 0 < l)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η)
    (hx : x ∈ S.standardPoints c i e t η l) : x ∈ S.stopPoints c i e η l := by sorry

lemma ruleBound_zero_le_inf_add_plainDepth {η l a : ℕ} {u : ℤ} (hl : 0 < l) (h_up : a < l → -η ≤ u)
    (t η₀ : ℕ) (v : ℤ) :
    ruleBound 0 t a (u + v) ≤
      (raisedOrdersAtZero (-η) ⊓ shiftedOrders l 0 (raisedOrdersAtZero (-η₀))) a u + plainDepth t η
        l η₀ a v := by sorry

lemma SidePairing.isSafeMoveFst_of_neg_le_jumps {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d d₀ qOrders : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient}
    {q' : S'.extensionLattice.Ambient} (hl : 0 < l) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_jumps_ge : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u)
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η₀)) d₀)
    (hq' : q' ∈ S'.pointsOver c' i e' qOrders (plainDepth t η l η₀)) :
    P.IsSafeMoveFst κ (φ ^ l • x₀ - x) q' := by sorry

lemma SidePairing.isSafeMoveSnd_of_up {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d' d₀' qOrders : ℕ → ℤ → ℤ} {x₀' x' : S'.extensionLattice.Ambient}
    {q : S.extensionLattice.Ambient} (hl : 0 < l) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_jumps_ge : ∀ a : ℕ, a < l → ∀ u ∈ S'.jumpSet (i.stepBack a), -η ≤ u)
    (hx' : x' ∈ S'.pointsOver c' i e' (raisedOrdersAtZero (-η)) d')
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e' (raisedOrdersAtZero (-η₀)) d₀')
    (hq : q ∈ S.pointsOver c i e qOrders (plainDepth t η l η₀)) :
    P.IsSafeMoveSnd κ q (φ ^ l • x₀' - x') := by sorry

lemma mem_standardPoints_of_plainDepth {e t η l η₀ : ℕ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth t η l η₀)) :
    x ∈ S.standardPoints c i e t η l := by sorry

lemma SidePairing.exists_mem_stopPoints_isSafeMoveSnd {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d' d₀' : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    {x₀' x' : S'.extensionLattice.Ambient} (hl : 0 < l)
      (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η)
    (h_up : ∀ a : ℕ, a < l → ∀ u ∈ S'.jumpSet (i.stepBack a), -η ≤ u)
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth t η l η₀))
    (hx' : x' ∈ S'.pointsOver c' i e' (raisedOrdersAtZero (-η)) d')
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e' (raisedOrdersAtZero (-η₀)) d₀') :
    ∃ q ∈ S.stopPoints c i e η l, P.IsSafeMoveSnd κ q (φ ^ l • x₀' - x') := by sorry

lemma SidePairing.exists_mem_stopPoints_isSafeMoveFst {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient}
    {x' : S'.extensionLattice.Ambient} (hl : 0 < l) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S'.jumpSet (i.stepBack a), u ≤ η)
    (h_up : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u)
    (hx' : x' ∈ S'.pointsOver c' i e' (raisedOrdersAtZero (-η)) (plainDepth t η l η₀))
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η₀)) d₀) :
    ∃ q' ∈ S'.stopPoints c' i e' η l, P.IsSafeMoveFst κ (φ ^ l • x₀ - x) q' := by sorry

lemma low_or_far_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} {U : Finset ℤ} {u : ℤ}
    (hU : FitsWindows η σ β V U) (hu : u ∈ U) :
    -η ≤ u ∧ u ≤ η ∨ β ≤ u ∧ u ≤ β + V ∨ β ≤ -u ∧ -u ≤ β + V := by sorry

lemma jump_le_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} (hU : FitsWindows η σ β V (S.jumpSet i))
    (h_sign : σ = -1 ∨ β + V ≤ η) : ∀ u ∈ S.jumpSet i, u ≤ η := by sorry

lemma neg_le_jump_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} (hU : FitsWindows η σ β V (S.jumpSet i))
    (h_sign : σ = 1 ∨ β + V ≤ η) : ∀ u ∈ S.jumpSet i, -η ≤ u := by sorry

end PairingSide

end New.Lift.KummerChart

end
