import New.Congruences.Lifting.SidePoints

namespace New.Lift.KummerChart

section LongGap

open Period Submodule Finset Polynomial JumpLattice algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

abbrev JumpLattice.shiftedStdOrders (l : ℕ) (o : ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  stdOrders l a u + if 0 = a then o u else 0

noncomputable def JumpLattice.constantsModE (l : ℕ) (A : ℕ) (i : k.Letter) :
    Submodule ℤ_[p] (Ambient (k := k) (O := O) (L := L)) :=
  (L.stdOrdersPart l i).restrictScalars ℤ_[p] ⊓
    invariantsMod (withOrders i (shiftedStdOrders l fun _ : ℤ ↦ A))

section ConstantsModE

variable {x : L.Ambient} {l A : ℕ} {i : k.Letter} {o : ℤ → ℤ}

lemma JumpLattice.mem_withOrders_shiftedStdOrders_of_le {o' : ℤ → ℤ}
    (hx : x ∈ L.withOrders i (shiftedStdOrders l o)) (h_le : ∀ u : ℤ, o' u ≤ o u) :
    x ∈ L.withOrders i (shiftedStdOrders l o') := by sorry

lemma JumpLattice.frobEUnit_zpow_smul_mem_withOrders_shiftedStdOrders (m : ℤ)
    (hx : x ∈ L.withOrders i (shiftedStdOrders l o)) :
    k.frobEUnit 0 ^ m • x ∈ L.withOrders i (shiftedStdOrders l fun u : ℤ ↦ o u + m) := by sorry

lemma JumpLattice.shiftedStdOrders_zero : shiftedStdOrders l (fun _ : ℤ ↦ (0 : ℤ)) = stdOrders l := by sorry

lemma JumpLattice.wittFq_smul_mem_constantsModE (w : WittFq k.f)
    (hx : x ∈ L.constantsModE l A i) : (w : k.S) • x ∈ L.constantsModE l A i := by sorry

lemma JumpLattice.Hom.wittMap_mem_constantsModE {L' : JumpLattice O} (F : L.Hom L')
    (hU : L'.jumpSet ≤ L.jumpSet) (hx : x ∈ L.constantsModE l A i) :
    F.wittMap x ∈ L'.constantsModE l A i := by sorry

lemma JumpLattice.frobEUnit_zero_smul : k.frobEUnit 0 • x = k.E • x := by sorry

lemma JumpLattice.mem_withOrders_of_add_E_smul_mem (hl : 0 < l) {ξ y : L.Ambient}
    (hξ : ξ ∈ L.constantsModE l A i) (hy : y ∈ L.withOrders i (stdOrders l))
    (h_exp : ξ + k.E • y ∈ L.withOrders i (shiftedStdOrders l o)) :
    ξ ∈ L.withOrders i (shiftedStdOrders l fun u : ℤ ↦ if o u ≤ 0 then 0 else A) := by sorry

lemma JumpLattice.mem_withOrders_of_expansion_mem (hl : 0 < l) {ξ : ℕ → L.Ambient}
    {y : L.Ambient} {N : ℕ} (hξ : ∀ n : ℕ, ξ n ∈ L.constantsModE l A i)
    (hy : y ∈ L.withOrders i (stdOrders l)) (ho : ∀ u : ℤ, o u ≤ A)
    (h_exp : ∑ n ∈ range (N + 1), k.E ^ n • ξ n + k.E ^ (N + 1) • y ∈
      L.withOrders i (shiftedStdOrders l o)) :
    ξ N ∈ L.withOrders i (shiftedStdOrders l fun u : ℤ ↦ if o u ≤ N then 0 else A) := by sorry

lemma JumpLattice.letterProj_mem_constantsModE (hl : 0 < l) (i : k.Letter)
    (hx_points : x ∈ L.valueFieldPoints (frobKisinAinf l))
    (hx_forms : ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g • μ x - μ x ∈ hodgeFil A) :
    L.letterProj i x ∈ L.constantsModE l A i := by sorry

lemma exists_expansion_pow_E (hk : k.IsUnramified) (s : k.S) :
    ∃ w : ℕ → WittFq k.f, ∀ N : ℕ, ∃ t : k.S,
      s = ∑ n ∈ range N, k.E ^ n * (w n : k.S) + k.E ^ N * t := by sorry

lemma JumpLattice.exists_taylor_expansion_of_mem_stdOrdersPart (hl : 0 < l)
    (hk : k.IsUnramified) {δ : ℕ} (h_three : 3 ≤ p ^ l) (h_depth : A ≤ p ^ l * δ)
    (hx : x ∈ L.stdOrdersPart l i) :
    ∃ ξ : ℕ → L.Ambient,
      (∀ n : ℕ, ξ n ∈ L.constantsModE l A i) ∧
      ∀ N : ℕ, ∃ y ∈ L.stdOrdersPart l i,
        p ^ (4 * δ) • x = ∑ n ∈ range N, k.E ^ n • ξ n + k.E ^ N • y := by sorry

lemma JumpLattice.frobEUnit_zpow_natCast_smul (a n : ℕ) :
    k.frobEUnit a ^ (n : ℤ) • x = k.frobE a ^ n • x := by sorry

lemma JumpLattice.exists_isMonicOfDegree_aeval_smul_mem (hk : k.IsUnramified) {s : ℕ} (g l : ℕ)
    {y : L.Ambient} (hy : y ∈ L.withOrders i (raisedOrdersAtZero (-s))) :
    ∃ f : ℤ[X],
      f.IsMonicOfDegree (s + g * ∑ t ∈ range l, p ^ t) ∧
      aeval k.E f • y ∈ L.withOrders i fun (a : ℕ) (u : ℤ) ↦ (if a < l then g else 0) - u := by sorry

lemma PairingSide.projTrivial_coeff_sub_mem_withOrders {S : PairingSide O} (hl : 0 < l)
    {f : ℤ[X]} {N e : ℕ} (hf : f.IsMonicOfDegree N) (hA : N < A) {c : S.paramLattice}
    {ξ : ℕ → S.extensionLattice.Ambient} {y : S.extensionLattice.Ambient}
    (hξ : ∀ n : ℕ, ξ n ∈ S.extensionLattice.constantsModE l A i)
    (hy : y ∈ S.extensionLattice.withOrders i (stdOrders l))
    (h_over : S.projTrivial.wittMap (∑ n ∈ range (N + 1), k.E ^ n • ξ n + k.E ^ (N + 1) • y) =
      p ^ e • aeval k.E f • S.constantAt i c) :
    S.projTrivial.wittMap (ξ N) - p ^ e • S.constantAt i c ∈
      S.trivialLattice.withOrders i (shiftedStdOrders l fun _ : ℤ ↦ A) := by sorry

end ConstantsModE

lemma PairingSide.exists_lift_pow_smul_of_killsCokernel_stepBack {l κ : ℕ} {i : k.Letter}
    {S : PairingSide O} (h_kill : S.KillsCokernel (i.stepBack l) κ 0) {z : S.trivialLattice.Ambient}
    (hz : z ∈ S.trivialLattice.stdOrdersPart l i) :
    ∃ x ∈ S.extensionLattice.stdOrdersPart l i, S.projTrivial.wittMap x = p ^ κ • z := by sorry

lemma PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap {l A s g δ N : ℕ}
    {i : k.Letter} {S : PairingSide O} (hl : 0 < l) (hk : k.IsUnramified) (h_three : 3 ≤ p ^ l)
    (h_depth : A ≤ p ^ l * δ) (h_kill : S.KillsCokernel i 0 s)
    (h_jumps : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ g)
    (hN : s + g * ∑ a ∈ range l, p ^ a = N) (h_long : N < A) (c : S.paramLattice) :
    ∃ ξ ∈ S.extensionLattice.constantsModE l A i,
      ξ ∈ S.extensionLattice.withOrders i (shiftedStdOrders l fun u : ℤ ↦ if u < -N then A else 0) ∧
      S.projTrivial.wittMap ξ - p ^ (4 * δ) • S.constantAt i c ∈
        S.trivialLattice.withOrders i (shiftedStdOrders l fun _ : ℤ ↦ A) := by sorry

lemma PairingSide.pointsOver_nonempty_of_long_gap {l A κ s g δ N : ℕ} {i : k.Letter}
    {S : PairingSide O} (hk : k.IsUnramified) (h_three : 3 ≤ p ^ l) (h_depth : A ≤ p ^ l * δ)
    (h_kill_before : S.KillsCokernel (i.stepBack l) κ 0) (h_kill : S.KillsCokernel i 0 s)
    (h_jumps : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ g)
    (hN : s + g * ∑ a ∈ range l, p ^ a = N) (h_long : N < A) (c : S.paramLattice) :
    (S.pointsOver c i (κ + 4 * δ) (shiftedStdOrders l fun u : ℤ ↦ if u < -N then A else 0)
      (shiftedStdOrders l fun _ : ℤ ↦ A)).Nonempty := by sorry

end LongGap

end New.Lift.KummerChart
