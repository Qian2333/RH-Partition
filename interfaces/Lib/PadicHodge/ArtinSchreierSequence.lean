import Lib.PadicHodge.Kisin.KummerChartExistence

noncomputable section

namespace New.Lift

open Period WittVector Ideal RingHom Algebra algebraMap Valued IsLocalRing IsLocalization
  MonoidWithZeroHom.ValueGroup₀ Witt Variety NeZero Metric Perfection OC nonZeroDivisors

variable {p : ℕ} [ThePrime p]

noncomputable def wittOfMaxIdeal : Ideal Ainf := ker toWittResidue

lemma mem_wittOfMaxIdeal {a : Ainf} : a ∈ wittOfMaxIdeal ↔ ∀ n : ℕ, ¬IsUnit (a.coeff n) := by sorry

lemma teichmuller_mem_wittOfMaxIdeal {x : OFlat} (hx : ¬IsUnit x) :
    WittVector.teichmuller p x ∈ wittOfMaxIdeal := by sorry

private lemma smul_oFlat_eq_tiltMap (σ : Gp p) (x : OFlat) :
    σ • x = tiltMap (MulSemiringAction.toRingHom (Gp p) OC σ) x := by sorry

private lemma coeff_oFlat_mul (n : ℕ) (a b : OFlat) :
    Perfection.coeff (ModP OC p) p n (a * b) =
      Perfection.coeff (ModP OC p) p n a * Perfection.coeff (ModP OC p) p n b := by sorry

private lemma coeff_oFlat_sub (n : ℕ) (a b : OFlat) :
    Perfection.coeff (ModP OC p) p n (a - b) =
      Perfection.coeff (ModP OC p) p n a - Perfection.coeff (ModP OC p) p n b := by sorry

lemma eventually_coeff_smul_eq (x : OFlat) (g : Gp p) (n : ℕ) :
    ∀ᶠ h : Gp p in nhds g, Perfection.coeff (ModP OC p) p n (h • x) =
      Perfection.coeff (ModP OC p) p n (g • x) := by sorry

private lemma continuous_smul_cFlat (y : CFlat) :
    letI : Valued CFlat (ValuationRing.ValueGroup OFlat CFlat) :=
      mk' (ValuationRing.valuation OFlat CFlat)
    Continuous fun g : Gp p ↦ g • y := by sorry

lemma WittCFlat.eventually_smul_sub_mem (a d : WittCFlat) (m : ℕ) :
    ∀ᶠ g : Gp p in nhds 1, ∃ b ∈ wittOfMaxIdeal, (p : WittCFlat) ^ m ∣ (g • a - a) * d - b := by sorry

end New.Lift

section DiagonalTensor

open TensorProduct New Period

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ') (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'')
  {R R' : Type*} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R WittCFlat] [Semiring R']
  [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

def New.Lift.DiagTensor (T : Rep ℤ_[p] Γ) : Type _ := WittCFlat ⊗[ℤ_[p]] T
  deriving AddCommGroup

namespace New.Lift.DiagTensor

instance : Module R (DiagTensor ρ) := leftModule

deriving instance IsScalarTower R R' for DiagTensor ρ

instance : DistribMulAction (FrobGroup Γ) (DiagTensor ρ) :=
  .compHom (WittCFlat ⊗[ℤ_[p]] ρ)
    ((actionRep ℤ_[p] WittCFlat (.id (FrobGroup Γ))).tprod (ρ.ρ.comp FrobGroup.snd))

instance : SMulCommClass (FrobGroup Γ) ℤ_[p] (DiagTensor ρ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3529538038._hygCtx._hyg.5", "Γ", "ρ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def map : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' := f.baseChange WittCFlat

def pair : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' →ₗ[WittCFlat] DiagTensor ρ'' :=
  baseChangePairing b

def mk : WittCFlat →ₗ[WittCFlat] ρ →ₗ[ℤ_[p]] DiagTensor ρ :=
  AlgebraTensorModule.mk ℤ_[p] WittCFlat WittCFlat ρ

@[elab_as_elim]
protected lemma induction {P : DiagTensor ρ → Prop} (x : DiagTensor ρ)
    (h_mk : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y)) : P x := by sorry

lemma _root_.New.Lift.diagTensor_induction {P : DiagTensor ρ → Prop}
    (h : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y) := by simp +contextual <;> grind)
    (x : DiagTensor ρ) : P x := by sorry

@[simp]
lemma smul_mk (m : FrobGroup Γ) (a : WittCFlat) (t : ρ) :
    m • no_index (mk a t) = mk (m • a) (ρ.ρ (FrobGroup.snd m) t) := by sorry

instance [SMul (FrobGroup Γ) R] [SMulDistribClass (FrobGroup Γ) R WittCFlat] :
    SMulDistribClass (FrobGroup Γ) R (DiagTensor ρ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.5", "Γ", "ρ", "R", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.65", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.68", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.72", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.104", "inst._@.Lib.PadicHodge.ArtinSchreierSequence.3252397888._hygCtx._hyg.111"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma map_mk (a : WittCFlat) (t : ρ) : map f (no_index (mk a t)) = mk a (f t) := by sorry

@[simp]
lemma pair_mk (a a' : WittCFlat) (t : ρ) (t' : ρ') :
    pair b (no_index (mk a t)) (no_index (mk a' t')) = mk (a * a') (b t t') := by sorry

end New.Lift.DiagTensor

end DiagonalTensor

namespace New.Lift

open Period Algebra TensorProduct Ideal Ideal.Quotient FrobGroup algebraMap WittVector Witt

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

noncomputable def smallPart (m : ℕ) :
    Submodule Ainf (DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :=
  Submodule.map
    (LinearMap.toSpanSingleton Ainf (DiagTensor (Rep.of (charRep (QuotSpan (p ^ m : ℤ_[p])) χ)))
      (DiagTensor.mk 1 1))
    wittOfMaxIdeal

@[simp]
lemma FrobGroup.snd_inr (g : GroupOverGp.G) : snd (FrobGroup.inr g) = g := by sorry

@[simp]
lemma FrobGroup.snd_phi : snd φ = 1 := by sorry

lemma FrobGroup.commute_phi (n : FrobGroup Γ) : Commute φ n := by sorry

lemma smul_mem_smallPart {m : ℕ} (g : Γ)
    {x : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))} :
    x ∈ smallPart m → inr g • x ∈ smallPart m := by sorry

lemma exists_const_of_frobenius_sub {m : ℕ} (x : WittCFlat) {a : Ainf} (ha : a ∈ wittOfMaxIdeal)
    (h_dvd : (p : WittCFlat) ^ m ∣ WittVector.frobenius x - x - algebraMap Ainf WittCFlat a) :
    ∃ c : ℤ_[p], ∃ b ∈ wittOfMaxIdeal,
      (p : WittCFlat) ^ m ∣ x - algebraMap ℤ_[p] WittCFlat c - algebraMap Ainf WittCFlat b := by sorry

omit Γ in

lemma pow_dvd_of_pow_dvd_algebraMap_sub {m : ℕ} (c : ℤ_[p]) {a : Ainf} (ha : a ∈ wittOfMaxIdeal)
    (h_dvd : (p : WittCFlat) ^ m ∣ algebraMap ℤ_[p] WittCFlat c - algebraMap Ainf WittCFlat a) :
    (p : ℤ_[p]) ^ m ∣ c := by sorry

lemma TateTwist.pow_smul_eq_zero {m : ℕ}
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) : p ^ m • d = 0 := by sorry

private def TateTwist.oneTmul (m : ℕ) (x : WittCFlat) :
    DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)) :=
  .mk x 1

private lemma TateTwist.oneTmul_surjective (m : ℕ) :
    Function.Surjective (TateTwist.oneTmul (Γ := Γ) m) := by sorry

private lemma TateTwist.oneTmul_sub_oneTmul {m : ℕ} (x y : WittCFlat) :
    TateTwist.oneTmul (Γ := Γ) m x - TateTwist.oneTmul m y = TateTwist.oneTmul m (x - y) := by sorry

private lemma TateTwist.phi_smul_oneTmul {m : ℕ} (x : WittCFlat) :
    φ • TateTwist.oneTmul (Γ := Γ) m x = TateTwist.oneTmul m (frobenius x) := by sorry

private lemma TateTwist.mk_one_mk_eq_oneTmul {m : ℕ} (c : ℤ_[p]) :
    .mk 1 (mk (span {(p : ℤ_[p]) ^ m}) c) =
      TateTwist.oneTmul (Γ := Γ) m (algebraMap ℤ_[p] WittCFlat c) := by sorry

private lemma TateTwist.oneTmul_mem_smallPart_iff {m : ℕ} (x : WittCFlat) :
    TateTwist.oneTmul (Γ := Γ) m x ∈ smallPart m ↔
      ∃ a ∈ wittOfMaxIdeal, (p : WittCFlat) ^ m ∣ x - algebraMap Ainf WittCFlat a := by sorry

lemma TateTwist.exists_eq_phi_smul_sub {m : ℕ}
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∃ e : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)), d = φ • e - e := by sorry

lemma TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem {m : ℕ}
    {d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))}
    (hd : φ • d - d ∈ smallPart m) :
    ∃ k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type),
      d - DiagTensor.mk 1 k ∈ smallPart m := by sorry

lemma TateTwist.eq_zero_of_mk_one_mem_smallPart {m : ℕ}
    {k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type)}
    (hk : DiagTensor.mk 1 k ∈ smallPart m) : k = 0 := by sorry

lemma TateTwist.eventually_map_smul_sub_mem_smallPart {m : ℕ} {ρ : Rep ℤ_[p] Γ}
    (h_near : ∀ y : ρ, ∀ᶠ g : GroupOverGp.G in nearOne Γ, ∃ w : ρ, ρ.ρ g y - y = p ^ m • w)
    (L : DiagTensor ρ →ₗ[WittCFlat] DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)))
    (v : DiagTensor ρ) :
    ∀ᶠ g : GroupOverGp.G in nearOne Γ, L (inr g • v - v) ∈ smallPart m := by sorry

lemma TateTwist.smallPart_spec {m : ℕ} {ρ : Rep ℤ_[p] Γ}
    (h_near : ∀ y : ρ, ∀ᶠ g : GroupOverGp.G in nearOne Γ, ∃ w : ρ, ρ.ρ g y - y = p ^ m • w)
    (L : DiagTensor ρ →ₗ[WittCFlat] DiagTensor (Rep.of (charRep (QuotSpan (p ^ m : ℤ_[p])) χ))) :
    let S := smallPart m
    (∀ d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)),

      p ^ m • d = 0 ∧

      (∃ e : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)), d = φ • e - e) ∧

      (φ • d - d ∈ S →
       ∃ k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type), d - DiagTensor.mk 1 k ∈ S)) ∧

    (∀ k, DiagTensor.mk 1 k ∈ S → k = 0) ∧

    ∀ v : DiagTensor ρ, ∀ᶠ g : GroupOverGp.G in nearOne Γ, L (inr g • v - v) ∈ S := by sorry

end New.Lift

end
