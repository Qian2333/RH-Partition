import Lib.PadicHodge.Kisin.FrameTheorem

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open Period MulAction Pointwise Submodule Set FrobGroup NeZero MulSemiringAction Polynomial Finset
  Algebra LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

def cost (a : ℕ) (n : ℤ) : ℕ := padicValInt p n + (k.differentBound + 3 * a)

lemma associated_pow_natAbs_sub_one {R : Type*} [CommRing R] (ω : Rˣ) (n : ℤ) :
    Associated (ω.val ^ n.natAbs - 1) ((ω ^ n).val - 1) := by sorry

lemma zTau_dvd_sub_one_of_mul_eq_smul_E {g : k.subgroup} {ω : Ainf}
    (hω : k.E.val * ω = toGp g.val • k.E.val) : k.zTau ∣ ω - 1 := by sorry

lemma theta_sub_one_dvd_pow_mul_theta_zTau {g : k.subgroup} {ω : Ainf}
    (hz : toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp g.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by sorry

lemma p_mul_theta_mul_theta_z_dvd_pow {r : Ainf} (hr : k.zTau ∣ r) :
    p * theta r * theta k.z ∣ theta r ^ p := by sorry

lemma theta_zTau_dvd_pow_mul_thetaPhiInv :
    theta k.zTau ∣ p ^ (2 * a) * thetaPhiInv a k.zTau := by sorry

structure IsDepthStep (a : ℕ) (n : ℤ) (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf) : Prop where

  smul_frobE : g • (k.frobE a).val = ω.val * (k.frobE a).val

  frobE_dvd_smul_sub : ∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val

  frobE_dvd_mul_sub_pow : (k.frobE a).val ∣ υ * X - p ^ cost a n

  zTau_mul_eq_pow_sub_one : k.zTau * X = (ω ^ n).val - 1

lemma exists_isDepthStep (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf), IsDepthStep a n g ω υ X := by sorry

lemma exists_smul_frobE_eq_mul_and_zTau_mul_eq (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf),
      g • (k.frobE a).val = ω.val * (k.frobE a).val ∧
      (∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val) ∧
      (k.frobE a).val ∣ υ * X - p ^ cost a n ∧
      k.zTau * X = (ω ^ n).val - 1 := by sorry

omit [KummerChart Γ] in

lemma isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt :
    IsPrimitiveRoot (thetaPhiInv a (WittVector.teichmuller p epsTilt)) (p ^ a) := by sorry

lemma sum_pow_eq_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {q N m : ℕ} (hζ : IsPrimitiveRoot ζ q) (hN : q ∣ N) (hm : ¬q ∣ m) :
    ∑ l : Fin N, (ζ ^ m) ^ l.val = 0 := by sorry

lemma exists_frobE_dvd_smul_sum_sub_sum (a : ℕ) :
    ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
      (k.frobE a).val ∣
        g • ∑ l : Fin (p ^ cost a 0), t l • s.val - ∑ l : Fin (p ^ cost a 0), t l • s.val := by sorry

namespace JumpLattice

def withOrders : Submodule Ainf L.Ambient :=
  L.kisinLocAinf ⊓ L.letterPart i ⊓
    { carrier :=
        {x : L.Ambient |
          ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
            L.valueAt a μ x ∈ hodgeFil (c a u)}
      add_mem' := fun hx hy a u hu μ hμ ↦ by simpa using add_mem (hx a u hu μ hμ) (hy a u hu μ hμ)
      zero_mem' := fun a u _ μ _ ↦ by simp
      smul_mem' := fun r x hx a u hu μ hμ ↦ by
        have hr : phiInvToBdR a r ∈ hodgeFil 0 := algebraMap_mem_hodgeFil_zero
        simpa using mul_mem_hodgeFil hr (hx a u hu μ hμ) }

abbrev stdOrdersPart (l : ℕ) (i : Letter) : Submodule k.S L.Ambient :=
  L.kisinLoc ⊓ (L.withOrders i (stdOrders l)).restrictScalars k.S

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := by sorry

@[simp]
lemma valueAt_zero : L.valueAt 0 μ x = μ x := by sorry

lemma mem_kisinLocAinf_of_smul_of_dvd_frobE {r : Ainf} (hr : r ∣ (k.frobE a).val)
    (hrx : r • x ∈ L.kisinLocAinf) : x ∈ L.kisinLocAinf := by sorry

lemma frobE_smul_mem_kisinLocAinf_iff :
    (k.frobE a).val • x ∈ L.kisinLocAinf ↔ x ∈ L.kisinLocAinf := by sorry

lemma mem_kisinLocAinf_of_mem_kisinLoc (hx : x ∈ L.kisinLoc) : x ∈ L.kisinLocAinf := by sorry

lemma kisinModule_le_kisinLoc : L.kisinModule ≤ L.kisinLoc := by sorry

lemma kisinLoc_induction {C : L.Ambient → Prop} (hx : x ∈ L.kisinLoc)
    (h_base : ∀ y ∈ L.kisinModule, C y)
    (h_step : ∀ a : ℕ, ∀ y ∈ L.kisinLoc, C ((k.frobE a).val • y) → C y) : C x := by sorry

lemma frobEUnit_zpow_smul_mem_kisinLoc_iff :
    k.frobEUnit a ^ n • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc := by sorry

lemma Hom.wittMap_mem_kisinLocAinf {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLocAinf) : F.wittMap x ∈ L'.kisinLocAinf := by sorry

lemma Hom.wittMap_mem_kisinLoc {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLoc) : F.wittMap x ∈ L'.kisinLoc := by sorry

lemma galMonoid_smul_mem_kisinAinf (hx : x ∈ L.kisinAinf) : g • x ∈ L.kisinAinf := by sorry

lemma galMonoid_smul_frobE_dvd_frobE (g : k.galMonoid) : g • (k.frobE a).val ∣ (k.frobE a).val := by sorry

lemma galMonoid_smul_mem_kisinLocAinf (hx : x ∈ L.kisinLocAinf) : g • x ∈ L.kisinLocAinf := by sorry

lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) := by sorry

lemma withOrders_le_kisinLocAinf : L.withOrders i c ≤ L.kisinLocAinf := by sorry

lemma withOrders_le_letterPart : L.withOrders i c ≤ L.letterPart i := by sorry

lemma valueAt_mem_hodgeFil_of_mem_withOrders (hx : x ∈ L.withOrders i c)
    (hu : u ∈ L.jumpSet (i.stepBack a)) (hμ : μ ∈ L.formsOfType (i.stepBack a) u) :
    L.valueAt a μ x ∈ hodgeFil (c a u) := by sorry

lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by sorry

lemma mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' := by sorry

lemma valueAt_mem_hodgeFil_of_mem_ainfLattice (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (hx : x ∈ L.ainfLattice) (hi : x ∈ L.letterPart i) : L.valueAt a μ x ∈ hodgeFil (-u) := by sorry

lemma Hom.wittMap_mem_withOrders {i : Letter} {c : ℕ → ℤ → ℤ} {L' : JumpLattice O} {x : L.Ambient}
    (F : L.Hom L') (hU : L'.jumpSet ≤ L.jumpSet) (hx : x ∈ L.withOrders i c) :
    F.wittMap x ∈ L'.withOrders i c := by sorry

lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by sorry

lemma frobEUnit_zpow_smul_mem_withOrders_add {i : Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c) :
    k.frobEUnit b ^ m • x ∈
      L.withOrders i fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0 := by sorry

lemma frobEUnit_zpow_smul_mem_withOrders (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0) :
    k.frobEUnit b ^ m • x ∈ L.withOrders i c' := by sorry

lemma frobEUnit_zpow_smul_mem_withOrders_add_iff (b : ℕ) (m : ℤ) :
    k.frobEUnit b ^ m • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0) ↔
      x ∈ L.withOrders i c := by sorry

lemma prod_frobEUnit_zpow_smul_mem_withOrders_add_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ c a u + if a ∈ s then r a else 0) ↔
      x ∈ L.withOrders i c := by sorry

lemma prod_frobEUnit_zpow_smul_mem_kisinLoc_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc := by sorry

lemma kisinLocAinf_le_fracSpan : L.kisinLocAinf ≤ L.fracSpan := by sorry

lemma valueAt_smul_sub {a : ℕ} {μ : L.Functional} {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) :
    L.valueAt a μ (g • x - x) = g • L.valueAt a μ x - L.valueAt a μ x := by sorry

lemma smul_sub_mem_withOrders (hx : x ∈ L.withOrders i c) (g : k.galMonoid) :
    g • x - x ∈ L.withOrders i c := by sorry

lemma galMonoid_smul_eq_toGp_smul {g : k.galMonoid} {γ : k.subgroup} (hγ : inr γ.val = g.val)
    (y : BdR) : g • y = toGp γ.val • y := by sorry

lemma exists_zTau_smul_eq_smul_sub {x : L.Ambient} (g : k.galMonoid) (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf, k.zTau • y = g • x - x := by sorry

lemma zTauUnit_inv_smul_sub_mem_kisinLocAinf {x : L.Ambient} (g : k.galMonoid)
    (hx : x ∈ L.kisinLoc) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.kisinLocAinf := by sorry

lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule := by sorry

lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by sorry

lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by sorry

lemma span_kisinModule : span Ainf (L.kisinModule : Set L.Ambient) = L.kisinAinf := by sorry

lemma span_kisinLoc : span Ainf (L.kisinLoc : Set L.Ambient) = L.kisinLocAinf := by sorry

lemma sum_map_smul_eq_zero_of_mem_valueFieldPoints (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 := by sorry

lemma sum_map_smul_eq_zero_of_mem_kisinLoc (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.kisinLoc)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 := by sorry

lemma tau_pow_smul_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.ainfLattice) :
    tau ^ L.jumpBound • x ∈ L.kisinAinf := by sorry

lemma valueAt_mem_valueField {a : ℕ} {μ : L.Functional} {x : L.Ambient} (hμ : μ ∈ L.forms)
    (hx : x ∈ L.kisinLoc) : valueAt a μ x ∈ valueField a := by sorry

lemma exists_coordRetract :
    ∃ r : L.kisinLocAinf →ₗ[k.S] L.kisinLoc, ∀ a : Ainf, ∀ x ∈ L.kisinLoc,
      ∀ hax : a • x ∈ L.kisinLocAinf, (r ⟨a • x, hax⟩).val = k.coord₀ a • x := by sorry

def coordRetract : L.kisinLocAinf →ₗ[k.S] L.kisinLoc := L.exists_coordRetract.choose

lemma coordRetract_smul (a : Ainf) {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hax : a • x ∈ L.kisinLocAinf) : (coordRetract ⟨a • x, hax⟩).val = k.coord₀ a • x := by sorry

lemma coordRetract_sum {ι : Type*} [Fintype ι] {a : ι → Ainf} {v : ι → L.Ambient}
    (hv : ∀ i : ι, v i ∈ L.kisinLoc) {y : L.kisinLocAinf} (hy : ∑ i : ι, a i • v i = y.val) :
    (coordRetract y).val = ∑ i : ι, k.coord₀ (a i) • v i := by sorry

lemma coordRetract_of_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hx_span : x ∈ L.kisinLocAinf) : (coordRetract ⟨x, hx_span⟩).val = x := by sorry

lemma Hom.wittMap_coordRetract {L' : JumpLattice O} (F : L.Hom L') (y : L.kisinLocAinf)
    (y' : L'.kisinLocAinf) (hyy' : F.wittMap y = y') :
    F.wittMap (coordRetract y) = coordRetract y' := by sorry

lemma valueAt_mem_of_hodgeFil_le {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {u : ℤ}
    {μ : L.Functional} {x : L.Ambient} (W : Submodule BdRPlus BdR)
    (hx : x ∈ L.withOrders i c) (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (h_le : ∀ v ∈ L.jumpSet (i.stepBack a), v ≤ u → hodgeFil (c a v) ≤ W) :
    L.valueAt a μ x ∈ W := by sorry

lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by sorry

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

namespace New.Lift.KummerChart.JumpLattice

open Period Submodule DistribSMul algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

instance : Module ℤ_[p] L.kisinLoc := inferInstance

abbrev locKisinPart : Submodule ℤ_[p] L.kisinLoc :=
  (Q.restrictScalars ℤ_[p]).comap (L.kisinLoc.subtype.restrictScalars ℤ_[p])

def invariantsMod : Submodule ℤ_[p] L.Ambient :=
  (⨅ g : k.galMonoid, (Q.restrictScalars ℤ_[p]).comap (toLinearMap ℤ_[p] L.Ambient g - 1)).copy
    {x : L.Ambient | ∀ g : k.galMonoid, g • x - x ∈ Q} (by aesop)

lemma cost_le_of_isUnramified (hk : k.IsUnramified) (hn : (p : ℤ) ∣ n → n = 0) :
    k.cost a n ≤ 3 * a := by sorry

@[simp]
abbrev improvedOrders (lo hi : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  min (hi a u) (if 0 < lo a u then hi a u else 0)

lemma improvedOrders_le {lo hi : ℕ → ℤ → ℤ} {u : ℤ} : improvedOrders lo hi a u ≤ hi a u := by sorry

lemma min_pos_of_improvedOrders_pos {lo hi : ℕ → ℤ → ℤ} {u : ℤ}
    (h_pos : 0 < improvedOrders lo hi a u) : 0 < min (lo a u) (hi a u) := by sorry

lemma exists_const_sub_mem_hodgeFil_of_smul_sub_mem {y : BdR}
    (h_fix : ∀ g : k.galMonoid, g • y - y ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, y - c ∈ hodgeFil n := by sorry

lemma exists_valueAt_sub_mem_hodgeFil {μ : L.Functional} (hx : x ∈ L.kisinLocAinf)
    (hμ : μ ∈ L.forms) (h_smul_sub : ∀ g : k.galMonoid, valueAt a μ (g • x - x) ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n := by sorry

lemma galMonoid_smul_localFieldOf (c : localFieldOf k.subgroup) (g : k.galMonoid) :
    g • (c : BdR) = c := by sorry

lemma valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem {μ : L.Functional}
    {c : localFieldOf k.subgroup}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) (h_close : valueAt a μ x - c ∈ hodgeFil n)
    (g : k.galMonoid) : valueAt a μ (g • x - x) ∈ hodgeFil n := by sorry

lemma mem_invariantsMod_withOrders_iff {i : Letter} {x : L.Ambient} {o : ℕ → ℤ → ℤ}
    (h_span : x ∈ L.kisinLocAinf) (h_letter : x ∈ L.letterPart i) :
    x ∈ invariantsMod (L.withOrders i o) ↔
      ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
        ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil (o a u) := by sorry

lemma mem_withOrders_improvedOrders {i : Letter} {x : L.Ambient} {lo hi : ℕ → ℤ → ℤ}
    (hx : x ∈ L.withOrders i lo) (h_inv : x ∈ invariantsMod (L.withOrders i hi)) :
    x ∈ L.withOrders i (improvedOrders lo hi) := by sorry

lemma smul_sub_mem_hodgeFil_one_of_mem_valueField {t : k.galMonoid} {y : BdR}
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_int : y ∈ hodgeFil 0) : t • y - y ∈ hodgeFil 1 := by sorry

lemma smul_sub_phiInvToBdR_mul_mem_hodgeFil_succ {a : ℕ} {n : ℤ} {t : k.galMonoid} {ω : Ainfˣ}
    {y : BdR} (hω : t • (k.frobE a).val = ω.val * (k.frobE a).val)
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_fil : y ∈ hodgeFil n) :
    t • y - phiInvToBdR a (ω ^ n).val * y ∈ hodgeFil (n + 1) := by sorry

variable (L) in

def depthStepOperator (e : ℕ) (υ : Ainf) {m : ℕ} (t : Fin m → k.galMonoid) (x : L.Ambient) :
    L.Ambient :=
  p ^ e • x + ∑ l : Fin m, υ • k.zTauUnit⁻¹ • (t l • x - x)

lemma depthStepOperator_apply (e : ℕ) (υ : Ainf) {m : ℕ} (t : Fin m → k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ t x = p ^ e • x + ∑ l : Fin m, υ • k.zTauUnit⁻¹ • (t l • x - x) := by sorry

lemma depthStepOperator_singleton (e : ℕ) (υ : Ainf) (t : k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ ![t] x = p ^ e • x + υ • k.zTauUnit⁻¹ • (t • x - x) := by sorry

lemma exists_valueAt_depthStepOperator_sub_smul_mem {n : ℤ} (a : ℕ) (hn : n ≠ 0) :
    ∃ (t : k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms, ∀ c : localFieldOf k.subgroup,
      valueAt a μ x - c ∈ hodgeFil n →
      valueAt a μ (L.depthStepOperator (cost a n) υ ![t] x) - p ^ cost a n • (c : BdR) ∈
        hodgeFil (n + 1) := by sorry

lemma exists_valueAt_sub_mem_hodgeFil_succ (a : ℕ) (n : ℤ) :
    ∃ (m : ℕ) (t : Fin m → k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms,
      (∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n) →
      ∃ c : localFieldOf k.subgroup,
        valueAt a μ (L.depthStepOperator (cost a n) υ t x) - c ∈ hodgeFil (n + 1) := by sorry

end New.Lift.KummerChart.JumpLattice

end
