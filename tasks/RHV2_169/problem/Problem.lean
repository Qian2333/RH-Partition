import Lib.General.Measure.IntegralOperators
import Lib.LocalGL.Green.CuspidalFunctions
import New.UpperBound.ElementaryDivisors.PieriCone
import New.UpperBound.ElementaryDivisors.RootLemma

section FlagsAndVolume

open Subgroup MvPolynomial Matrix Finset Module Nat Fintype Finsupp MeasureTheory Set Filter

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

instance [Finite (IsLocalRing.ResidueField W)] (τ : Fin k → ℕ) :
    (parahoric (k := k) W τ).FiniteIndex := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "W", "inst._@.New.UpperBound.ElementaryDivisors.DefectCount.4168019855._hygCtx._hyg.13", "inst._@.New.UpperBound.ElementaryDivisors.DefectCount.4168019855._hygCtx._hyg.16", "inst._@.New.UpperBound.ElementaryDivisors.DefectCount.4168019855._hygCtx._hyg.22", "τ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma index_borel_le [Finite K] :
    (parabolic (R := K) (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index ≤
      ∏ l : Fin k, ((Nat.card K : ℝ) ^ (l.val + 1) - 1) / (Nat.card K - 1) := by sorry

def FrobeniusCycle.defectCone (T : FrobeniusCycle N W K) (a : Fin k) (h : ℝ) :
    Set (Fin k × ZMod N → ℝ) :=
  {β : Fin k × ZMod N → ℝ |
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → T.defectWeight i b b' ⬝ᵥ β ≤
      (if b = a then h else 0)}

lemma FrobeniusCycle.convex_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) (a : Fin k)
    (h : ℝ) (D : ZMod N → ℝ) :
    Convex ℝ (T.defectCone a h ∩ degreeSlab k D) := by sorry

omit [NeZero N] in

lemma FrobeniusCycle.embedding_pow_q_pow (T : FrobeniusCycle N W K) [CharP K T.p]
    (s : ZMod N) (y : W) (j : ℕ) :
    T.embedding s y ^ T.q ^ j = T.embedding s y := by sorry

lemma FrobeniusCycle.polyAction_commute_expand (T : FrobeniusCycle N W K) [CharP K T.p]
    {m j : ℕ} (hm : m = T.q ^ j) (g : GL (Fin k) W) :
    Commute (T.polyAction g) (expand m) := by sorry

lemma FrobeniusCycle.sum_eq_of_coeff_polyAction_monomial (T : FrobeniusCycle N W K)
    {g : GL (Fin k) W} {γ ε : Fin k × ZMod N →₀ ℕ}
    (hε : (T.polyAction g (monomial γ 1)).coeff ε ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, ε (b, s) = ∑ b : Fin k, γ (b, s) := by sorry

noncomputable def residueExponent (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) :
    Fin k × ZMod N →₀ ℕ :=
  equivFunOnFinite.symm fun x : Fin k × ZMod N ↦
    u x + m * if x.1 = a then k - (∑ b : Fin k, (u (b, x.2)).val) / m else 0

lemma residueExponent_mod (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (x : Fin k × ZMod N) :
    residueExponent a u x % m = u x := by sorry

lemma sum_residueExponent_mem_Icc (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (s : ZMod N) :
    ∑ b : Fin k, residueExponent a u (b, s) ∈ Set.Icc (m * k) (m * k + m) := by sorry

noncomputable def powerPacking (a : Fin k) (n m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponents N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
  ∑ u : Fin k × ZMod N → Fin m, .mulRight K (monomial (residueExponent a u) 1) ∘ₗ
    (expand m).toLinearMap ∘ₗ polyOfCoeffs ∘ₗ .proj u

lemma expand_polyOfCoeffs {n : ℕ} (m : ℕ) (G : Exponents N k n → K) :
    expand m (polyOfCoeffs G) = ∑ δ : Exponents N k n, monomial (m • exponentOf δ) (G δ) := by sorry

lemma powerPacking_apply {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} :
    powerPacking a n m F = ∑ u : Fin k × ZMod N → Fin m,
      expand m (polyOfCoeffs (F u)) * monomial (residueExponent a u) 1 := by sorry

lemma coeff_powerPacking {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (u : Fin k × ZMod N → Fin m) (β : Exponents N k n) :
    (powerPacking a n m F).coeff (m • exponentOf β + residueExponent a u) = F u β := by sorry

lemma FrobeniusCycle.polyAction_powerPacking (T : FrobeniusCycle N W K) {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) :
    T.polyAction g (powerPacking a n m F) =
      ∑ u : Fin k × ZMod N → Fin m, ∑ δ : Exponents N k n,
        monomial (m • exponentOf δ) ((T.letterRep n g *ᵥ F u) δ) *
          T.polyAction g (monomial (residueExponent a u) 1) := by sorry

lemma FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) :
    ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponents N k n) (ε : Fin k × ZMod N →₀ ℕ),
      α = m • exponentOf δ + ε ∧
      (T.letterRep n g *ᵥ F u) δ ≠ 0 ∧
      ∀ s : ZMod N, ∑ b : Fin k, ε (b, s) ∈ Set.Icc (m * k) (m * k + m) := by sorry

lemma FrobeniusCycle.sum_mem_Icc_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, α (b, s) ∈ Set.Icc (m * (n + k)) (m * (n + k + 1)) := by sorry

lemma FrobeniusCycle.weight_defectWeight_le_of_coeff_polyAction_powerPacking
    (T : FrobeniusCycle N W K) {n m j : ℕ} {a a' : Fin k} {h : ℝ} {g : GL (Fin k) W}
    {α : Fin k × ZMod N →₀ ℕ} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ h)
    (hg : g ∈ levi W (twoBlock k a')) (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (i : ZMod N) :
    weight (T.defectWeight i a a') α ≤ m * (h + 2 * (k + 1)) := by sorry

lemma FrobeniusCycle.polyAction_X_sub_mem_gaussFiltration (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    (u : Fin k × ZMod N) :
    T.polyAction g (X u) - C (T.letterMatrix u.2 g u.1 u.1) * X u ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (height u + 1) := by sorry

lemma FrobeniusCycle.coeff_polyAction_of_mem_parahoric (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α)) :
    (T.polyAction g f).coeff α =
      (∏ u : Fin k × ZMod N, T.letterMatrix u.2 g u.1 u.1 ^ α u) * f.coeff α := by sorry

lemma FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos (T : FrobeniusCycle N W K)
    [CharP K T.p] {τ : Fin k → ℕ} {R : Set (levi W τ)}
    (hR : IsComplement ((parahoric W Fin.val).subgroupOf (levi W τ) : Set (levi W τ)) R)
    {f : MvPolynomial (Fin k × ZMod N) K} (hf : f ≠ 0) :
    ∃ (x : R) (α : Fin k × ZMod N →₀ ℕ), (T.polyAction x f).coeff α ≠ 0 ∧
      ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → τ b = τ b' →
        weight (T.defectWeight i b b') α ≤ 0 := by sorry

lemma FrobeniusCycle.defectWeight_dotProduct_permStep (T : FrobeniusCycle N W K) {a a' : Fin k}
    (i : ZMod N) (ν : Fin k × ZMod N → ℝ) :
    T.defectWeight i a a' ⬝ᵥ permStep T.isEven T.P 1 ν =
      permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i)) := by sorry

lemma FrobeniusCycle.exists_mem_defectCone_sum_le (T : FrobeniusCycle N W K) (a : Fin k) :
    ∃ σ ∈ T.defectCone a (-1),
      0 ≤ σ ∧
      (∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) ∧
      ∀ s : ZMod N, ∑ b : Fin k, σ (b, s) ≤ (T.P ^ (2 * (a.val + 1)) - 1 : ℝ) := by sorry

lemma FrobeniusCycle.smul_add_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} {σ β : Fin k × ZMod N → ℝ} {h d : ℝ} (h_factor : 0 ≤ h)
    (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hβ : β ∈ T.defectCone a h ∩ degreeSlab k fun _ : ZMod N ↦ d) :
    h • σ + β ∈
      T.defectCone a 0 ∩ degreeSlab k fun s : ZMod N ↦ d + ∑ b : Fin k, (h • σ) (b, s) := by sorry

lemma FrobeniusCycle.div_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') {n m j : ℕ} (hm : m = T.q ^ j)
    {t : ℝ} (ht : 2 * (k + 1) ≤ t) {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ (3 * t))
    {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k a')) {α : Fin k × ZMod N →₀ ℕ}
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (h_nonpos : ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → twoBlock k a' b = twoBlock k a' b' →
      weight (T.defectWeight i b b') α ≤ 0) :
    (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 := by sorry

open Pointwise in

lemma FrobeniusCycle.finrank_defectConditions_mul_pow_le (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t)
    {m j : ℕ} (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) {D : ZMod N → ℝ}
    (hD : D = fun s : ZMod N ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)) :
    finrank K (T.defectConditions n a a' ⊥ (3 * t)) * m ^ card (Fin k × ZMod N) ≤
      (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
        Nat.card ↥((T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
            Set (Fin k × ZMod N → ℝ))) := by sorry

lemma FrobeniusCycle.exists_finrank_defectConditions_le_volume (T : FrobeniusCycle N W K)
    [CharP K T.p] {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) :
    ∃ D : ZMod N → ℝ,
      (∀ s : ZMod N, D s ∈ Set.Icc 1 (n + 4 * t * T.P ^ (2 * a'.val) : ℝ)) ∧
      finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
        (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab k D) := by sorry

end New

end FlagsAndVolume

section BoundedDefect

open Finset Module MeasureTheory Measure Real Nat Subgroup Set Matrix

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

lemma volume_sum_mem_Icc_le {n : ℕ} {d D : ℝ} (hd : d ≤ D) :
    volume {y : Fin n.succ → ℝ | (∀ b : Fin n.succ, 0 ≤ y b) ∧ univ.sum y ∈ Set.Icc (d - 1) d} ≤
      ‖D ^ n / n !‖ₑ := by sorry

lemma volume_degreeSlab_le {k : ℕ} {D : ZMod N → ℝ} {B : ℝ} (h_deg : ∀ s : ZMod N, D s ≤ B) :
    volume (degreeSlab (k + 1) D) ≤ ‖B ^ k / k !‖ₑ ^ N := by sorry

lemma pow_div_factorial_le_card_monomials (k n : ℕ) :
    (n ^ k / k ! : ℝ) ≤ Fintype.card (Monomials (Fin (k + 1)) n) := by sorry

omit [NeZero N] in

lemma FrobeniusCycle.index_mul_relIndex_le (T : FrobeniusCycle N W K) (r : ℕ) :
    ((parahoric W (twoBlock k r)).index *
        (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ) ≤
      ∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1) := by sorry

lemma FrobeniusCycle.permStep_mem_defectCone_iff (T : FrobeniusCycle N W K) {a' : Fin k}
    (ν : Fin k × ZMod N → ℝ) :
    permStep T.isEven T.P 1 ν ∈ T.defectCone a' 0 ↔ ν ∈ pieriCone T.isEven (T.P : ℝ) := by sorry

lemma FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} (D : ZMod N → ℝ) :
    (∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1)) *
      volume.real (T.defectCone a 0 ∩ degreeSlab k D) = volume.real (degreeSlab k D) := by sorry

lemma FrobeniusCycle.index_mul_finrank_defectConditions_le (T : FrobeniusCycle N W K) {a a' : Fin k}
    [CharP K T.p] (ha : a.val + 1 = a') {n t : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 2 * (k + 1) ≤ t)
    (hθ : θ ≤ 1) (h_large : 8 * N * k * t * T.P ^ (2 * a'.val) ≤ θ * n) :
    (parahoric W (twoBlock k a')).index * finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
      (1 + θ) * Fintype.card (Monomials (Fin k) n) ^ N := by sorry

end New

end BoundedDefect
