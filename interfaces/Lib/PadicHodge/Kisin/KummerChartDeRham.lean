import Lib.PadicHodge.Kisin.PeriodMatrixBasis

noncomputable section

namespace New.Lift.KummerChart

open Period Polynomial FrobGroup ValuationRing NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

def galMonoid : Submonoid (FrobGroup Γ) := MonoidHom.mrange (inr.comp k.subgroup.subtype)

def zTau : Ainf := tau * k.z

lemma val_frobE : (k.frobE a).val = φ ^ a • k.E := by sorry

lemma not_p_dvd_val_frobE : ¬↑p ∣ (k.frobE a).val := by sorry

def frobEUnit : WittCFlatˣ := (isUnit_algebraMap_wittCFlat_of_not_p_dvd
  (not_p_dvd_val_frobE a)).unit

def zTauUnit : WittCFlatˣ :=
  (isUnit_algebraMap_wittCFlat_of_not_p_dvd
    (Ainf.prime_p.not_dvd_mul not_p_dvd_tau k.not_p_dvd_z)).unit

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

@[simp high]
lemma frobE_ne_zero : (k.frobE a).val ≠ 0 := by sorry

lemma exists_derivative_dvd_p_pow :
    ∃ P : (WittFq k.f)[X],
      k.E ∣ aeval k.z P ∧ theta (aeval k.z P.derivative).val ∣ p ^ k.differentBound := by sorry

@[simps]
instance : OverGp k.subgroup p where
  toGp := toGp.comp k.subgroup.subtype
  isOpen_range :=
    ⟨Subgroup.isOpen_of_mem_nhds _ (nhds_one_le_map_nearOne Γ (nearOne_le fun g ↦ ⟨g, rfl⟩))⟩

lemma not_frobE_dvd_p (a : ℕ) : ¬(k.frobE a).val ∣ p := by sorry

lemma frobE_dvd_phi_pow_tau (h_lt : a < b) : (k.frobE a).val ∣ φ ^ b • tau := by sorry

lemma not_frobE_dvd_frobE_of_ne (h_ne : a ≠ b) : ¬(k.frobE a).val ∣ k.frobE b := by sorry

lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by sorry

lemma phi_pow_smul_z : φ ^ a • k.z.val = k.z ^ p ^ a := by sorry

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by sorry

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by sorry

lemma zTau_mul_E_dvd_smul_sub (s : k.S) : k.zTau * k.E ∣ g • s - s := by sorry

end New.Lift.KummerChart

namespace New.Lift

open Period Algebra IntermediateField algebraAdjoinAdjoin BdRPlus Submodule FrobGroup Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

def phiInvToBdR : Ainf →+* BdR :=
  (algebraMap Ainf BdR).comp (MulSemiringAction.toRingHom (FrobGroup Γ) Ainf (φ ^ a)⁻¹)

def KummerChart.valueField : IntermediateField (localFieldOf k.subgroup) BdR :=
  IntermediateField.adjoin (localFieldOf k.subgroup)
    (Set.range fun q : k.bicommutant × k.S ↦
      algebraMap k.bicommutant BdR q.1 * phiInvToBdR a q.2)

variable {a}

omit [KummerChart Γ] in
@[simp] lemma phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0 := by sorry

omit Γ k in
lemma smul_mem_hodgeFil (g : Gp p) (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n := by sorry

namespace KummerChart

variable (g : k.galMonoid)

instance : MulSemiringAction k.galMonoid BdR := .compHom _ ((toGp.comp snd).domRestrict _)

instance : SMulDistribClass k.galMonoid Ainf BdR := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.KummerChartDeRham.3395488251._hygCtx._hyg.5", "Γ", "k"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by sorry

lemma galMonoid_smul_mem_hodgeFil (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n := by sorry

lemma phiInvToBdR_mem_hodgeFil_one_iff :
    phiInvToBdR a r ∈ hodgeFil 1 ↔ (k.frobE a : Ainf) ∣ r := by sorry

lemma mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr : ¬(k.frobE a : Ainf) ∣ r) (m : ℤ) :
    phiInvToBdR a r ^ m * y ∈ hodgeFil n ↔ y ∈ hodgeFil n := by sorry

lemma phiInvToBdR_frobE_zpow_mem_hodgeFil (a : ℕ) (m : ℤ) :
    phiInvToBdR a (k.frobE a) ^ m ∈ hodgeFil m := by sorry

lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a := by sorry

lemma algebraMap_bicommutant_mem_valueField (b : k.bicommutant) :
    algebraMap k.bicommutant BdR b ∈ valueField a := by sorry

lemma valueField_eq_adjoin_union :
    valueField a = IntermediateField.adjoin (localFieldOf k.subgroup)
      (Set.range (algebraMap k.bicommutant BdR) ∪ Set.range fun s : k.S ↦ phiInvToBdR a s) := by sorry

private lemma algebraMap_ainf_eq_algebraMap_bicommutant (s : k.S) :
    algebraMap Ainf BdR s =
      algebraMap k.bicommutant BdR ⟨Chart.ainfToBPlus s, k.ainfToBPlus_mem_bicommutant s⟩ := by sorry

lemma valueField_zero_le : valueField 0 ≤ valueField a := by sorry

lemma mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed
    (h_fixed : ∀ g : k.subgroup, x = toGp (g : Γ) • x) :
    x ∈ hodgeFil 0 ∧ x ∈ valueField 0 := by sorry

@[simp]
lemma coord₀_one : k.coord₀ 1 = 1 := by sorry

lemma sum_phiInvToBdR_map_mul_mem_of_mem_valueField (f : Ainf →ₗ[k.S] k.S) {ι : Type*} [Fintype ι]
    (v : ι → BdR) (r : ι → Ainf) (hv : ∀ l : ι, v l ∈ valueField a) {W : Submodule BdRPlus BdR}
    (h_sum : ∑ l : ι, phiInvToBdR a (r l) * v l ∈ W) :
    ∑ l : ι, phiInvToBdR a (f (r l)) * v l ∈ W := by sorry

lemma smul_sub_mem_hodgeFil_of_valueField {m : ℕ} (t : Fin m → k.galMonoid)
    (hx : x ∈ valueField a) (hx_int : x ∈ hodgeFil 0)
    (hg : ∀ s : k.S,
      (k.frobE a : Ainf) ∣ g • ∑ l : Fin m, t l • (s : Ainf) - ∑ l : Fin m, t l • (s : Ainf)) :
    g • ∑ l : Fin m, t l • x - ∑ l : Fin m, t l • x ∈ hodgeFil 1 := by sorry

end KummerChart

end New.Lift

end
