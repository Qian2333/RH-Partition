import Lib.General.LinearAlgebra.MatrixNormBounds
import New.Congruences.Lifting.ExponentLattices

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

section HodgeExpansion

open Period Submodule Set FrobGroup Module Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

variable (b) in

abbrev wittPairing : A.Ambient →ₗ[WittCFlat] L.Ambient →ₗ[WittCFlat] C.Ambient :=
  DiagTensor.pair (b.restrictScalars₁₂ ℤ_[p] ℤ_[p])

variable (b) in

def IsEquivariantPairing : Prop :=
  ∀ (g : GroupOverGp.G) (y : A.Carrier) (x : L.Carrier), b (A.ρ g y) (L.ρ g x) = C.ρ g (b y x)

lemma wittPairing_letterProj_left (x : L.Ambient) (y : A.Ambient) :
    wittPairing b (A.letterProj i y) x = C.letterProj i (wittPairing b y x) := by sorry

lemma wittPairing_mem_saturateBy {y : A.Ambient} {T : Submonoid Ainf}
    {s : Submodule Ainf A.Ambient} {t : Submodule Ainf L.Ambient} {Q : Submodule Ainf C.Ambient}
    (hy : y ∈ saturateBy T s) (hx : x ∈ saturateBy T t)
    (h_pair : ∀ {y' : A.Ambient} {x' : L.Ambient}, y' ∈ s → x' ∈ t → wittPairing b y' x' ∈ Q) :
    wittPairing b y x ∈ saturateBy T Q := by sorry

@[simp]
abbrev shiftedOrders (l : ℕ) (n : ℤ) (c : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  if a < l then n else c (a - l) u

abbrev ShiftsHodgeFil (D : L.Functional →ₗ[BdR] BdR) (κ : ℤ) : Prop :=
  ∀ (μ : L.Functional) (m : ℤ),
    (∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) ∈ hodgeFil m) → D μ ∈ hodgeFil (m + κ)

abbrev RespectsGaloisAction (D : L.Functional →ₗ[BdR] BdR) : Prop :=
  ∀ (μ₁ μ₂ : L.Functional) (g : k.subgroup),
    (∀ t : L.Carrier, μ₂ (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ₁ (DiagTensor.mk 1 t)) →
      D μ₂ = toGp g • D μ₁

lemma apply_mem_hodgeFil_of_forall_formsOfType (hx : x ∈ L.fracSpan)
    (h_terms : ∀ κ : ℤ, ∀ ν ∈ L.formsOfType i κ, ∀ D : L.Functional →ₗ[BdR] BdR,
      ShiftsHodgeFil D κ → RespectsGaloisAction D → D μ * ν x ∈ hodgeFil n) :
    μ x ∈ hodgeFil n := by sorry

lemma valueAt_coordRetract_sub_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf) {v : BdR}
    (hv : v ∈ valueField a) (hy : valueAt a μ y - v ∈ hodgeFil n) :
    valueAt a μ (coordRetract y) - v ∈ hodgeFil n := by sorry

lemma valueAt_coordRetract_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf)
    (hy : valueAt a μ y ∈ hodgeFil n) : valueAt a μ (coordRetract y) ∈ hodgeFil n := by sorry

lemma coordRetract_mem_withOrders (y : L.kisinLocAinf) (hy : y.val ∈ L.withOrders i c) :
    (coordRetract y).val ∈ L.withOrders i c := by sorry

lemma apply_phi_pow_succ_smul_mem_hodgeFil_zero (hμ : μ ∈ L.forms) (hx : x ∈ L.kisinLocAinf)
    (m : ℕ) : μ (φ ^ (m + 1) • x) ∈ hodgeFil 0 := by sorry

lemma phi_pow_smul_mem_withOrders (hx : x ∈ L.withOrders (i.stepBack l) c) :
    φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 c) := by sorry

lemma smul_mem_ainfLattice_of_frobE_smul_mem (hx : x ∈ L.withOrders i (stdOrders l))
    (hla : l ≤ a) {r : Ainf} (hr : r • (k.frobE a).val • x ∈ L.ainfLattice) :
    r • x ∈ L.ainfLattice := by sorry

lemma mem_saturateBy_powers_of_mem_withOrders (hx : x ∈ L.withOrders i (stdOrders l)) :
    x ∈ saturateBy (Submonoid.powers (φ ^ l • tau)) L.ainfLattice := by sorry

lemma mem_withOrders_stdOrders_iff :
    x ∈ L.withOrders i (stdOrders l) ↔ x ∈ L.frobKisinAinf l ∧ x ∈ L.letterPart i := by sorry

lemma mem_stdOrdersPart_iff :
    x ∈ L.stdOrdersPart l i ↔
      x ∈ L.valueFieldPoints (L.frobKisinAinf l) ∧ x ∈ L.letterPart i := by sorry

lemma prod_frobEUnit_zpow_smul_mem_withOrders_stdOrders_add_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ stdOrders l a u + if a ∈ s then r a else 0) ↔
      x ∈ L.frobKisinAinf l ∧ x ∈ L.letterPart i := by sorry

lemma prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.kisinLoc ∧
        (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.withOrders i
          (fun (a : ℕ) (u : ℤ) ↦ stdOrders l a u + if a ∈ s then r a else 0) ↔
      x ∈ span k.S ((fun y : L.Ambient ↦ φ ^ l • y) '' (L.kisinModule : Set L.Ambient)) ∧
        x ∈ L.letterPart i := by sorry

lemma letterProj_mem_withOrders (hx : x ∈ L.frobKisinAinf l) :
    L.letterProj i x ∈ L.withOrders i (stdOrders l) := by sorry

lemma letterProj_mem_stdOrdersPart (hx : x ∈ L.valueFieldPoints (L.frobKisinAinf l)) :
    L.letterProj i x ∈ L.stdOrdersPart l i := by sorry

lemma frobEUnit_pow_smul_mem_frobKisinAinf_one {n : ℕ}
    (h_bound : ∀ (i : Letter) (u : ℤ), u ∈ L.jumpSet i → u ≤ n) (hx : x ∈ L.kisinAinf) :
    k.frobEUnit 0 ^ (n : ℤ) • x ∈ L.frobKisinAinf 1 := by sorry

end StandardExponents

lemma apply_smul_wittPairing_mem_hodgeFil {n : ℤ} {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hb : IsEquivariantPairing b) {η : C.Functional}
    (hη : η ∈ C.forms) (hx : x ∈ L.fracSpan) (m : FrobGroup Γ) (j : k.Letter) (u : ℤ)
    (h_terms : ∀ κ : ℤ, ∀ ν ∈ L.formsOfType j κ, ∀ σ ∈ A.forms,
      (η ∈ C.formsOfType j u → σ ∈ A.formsOfType j (u - κ)) →
      σ (m • y) * ν (m • x) ∈ hodgeFil n) :
    η (m • wittPairing b y x) ∈ hodgeFil n := by sorry

lemma wittPairing_mem_ainfLattice {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hy : y ∈ A.ainfLattice) (hx : x ∈ L.ainfLattice) :
    wittPairing b y x ∈ C.ainfLattice := by sorry

lemma wittPairing_mem_kisinAinf {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hb : IsEquivariantPairing b) (hy : y ∈ A.kisinAinf) (hx : x ∈ L.kisinAinf) :
    wittPairing b y x ∈ C.kisinAinf := by sorry

lemma wittPairing_mem_withOrders {i : k.Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient} (hb : IsEquivariantPairing b)
    {c' c'' : ℕ → ℤ → ℤ} (hy : y ∈ A.withOrders i c') (hx : x ∈ L.withOrders i c)
    (h_exps : ∀ a : ℕ, ∀ u ∈ A.jumpSet (i.stepBack a), ∀ u' ∈ L.jumpSet (i.stepBack a),
      ∀ v ∈ C.jumpSet (i.stepBack a), u + u' ≤ v → c'' a v ≤ c a u' + c' a u) :
    wittPairing b y x ∈ C.withOrders i c'' := by sorry

end HodgeExpansion

section OneStepGain

open Period Submodule FrobGroup Module Finset IsDiscreteValuationRing Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

@[grind]
def raiseOrder (o : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a ∧ v = u then 1 else 0

@[grind]
def raiseOrdersAt (o : ℕ → ℤ → ℤ) (a : ℕ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a then 1 else 0

omit [GroupOverGp p] in

lemma exists_thetaBdR_sub_sum_smul_eq_zero {N r : ℕ} (t : Fin N → Fin r → BdRPlus) :
    ∃ d ≤ r, ∃ (s : Fin d → Fin N) (A : Fin N → Fin d → Ainf),
      ∀ (j : Fin N) (m : Fin r), thetaBdR (t j m - ∑ i : Fin d, A j i • t (s i) m) = 0 := by sorry

lemma exists_sub_sum_smul_mem_withOrders_raiseOrder (o : ℕ → ℤ → ℤ) {u : ℤ} {b N : ℕ} {l : k.Letter}
    (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v) (x : Fin N → L.Ambient)
    (hx : ∀ j : Fin N, x j ∈ L.withOrders l o) :
    ∃ d ≤ L.jumpMultiplicity (l.stepBack b) u, ∃ (s : Fin d → Fin N) (A : Fin N → Fin d → Ainf),
      ∀ j : Fin N, x j - ∑ m : Fin d, A j m • x (s m) ∈
        L.withOrders l (raiseOrder o b u) := by sorry

lemma exists_eq_one_and_sum_smul_eq_zero {d n : ℕ} (hd : d ≤ n)
    (w : Fin (k.f * n + 1) → Fin d → WittFq k.f) :
    ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),
      c j₀ = 1 ∧ ∀ m : Fin d, ∑ j : Fin (k.f * n + 1), c j • w j m = 0 := by sorry

lemma exists_sub_smul_one_eq_E_mul (h_unram : k.IsUnramified) (r : k.S) :
    ∃ (w : WittFq k.f) (y : k.S), r - w • 1 = k.E * y := by sorry

lemma exists_sum_smul_mem_locKisinPart_sup (o : ℕ → ℤ → ℤ) (h_unram : k.IsUnramified) {u : ℤ}
    {n : ℕ} (b : ℕ) (l : k.Letter) (hn : L.jumpMultiplicity (l.stepBack b) u ≤ n)
    (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v)
    (x : Fin (k.f * n + 1) → L.kisinLoc)
    (hx : ∀ j : Fin (k.f * n + 1), (x j : L.Ambient) ∈ L.withOrders l o) :
    ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),

      c j₀ = 1 ∧

      ∑ j : Fin (k.f * n + 1), c j • x j ∈
        locKisinPart (L.withOrders l (raiseOrdersAt o 0)) ⊔
          locKisinPart (L.withOrders l (raiseOrder o b u)) := by sorry

end OneStepGain

end New.Lift.KummerChart.JumpLattice

end
