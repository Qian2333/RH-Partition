import Lib.PadicHodge.Crystalline.HodgeTateForms
import Lib.PadicHodge.Kisin.Charts

noncomputable section

namespace New.Lift

section WittEmbedding

open Period WittVector

variable {p : ℕ} [ThePrime p] {𝔣 : ℕ+} {g : Gp p} {c : WittFq 𝔣}

noncomputable def wittToQpBar : WittFq 𝔣 →ₐ[ℤ_[p]] PadicAlgCl p :=
  (exists_algHom_lift (OC.toPadicIntAlgHom (theta.comp (algebraMap (WittFq 𝔣) Ainf)))).choose

lemma coe_wittToQpBar : wittToQpBar c = (theta (algebraMap (WittFq 𝔣) Ainf c)).val := by sorry

lemma wittToQpBar_injective : Function.Injective (wittToQpBar (p := p) (𝔣 := 𝔣)) := by sorry

lemma smul_algebraMap_wittFq_eq_iff :
    g • algebraMap (WittFq 𝔣) Ainf c = algebraMap (WittFq 𝔣) Ainf c ↔
      g (wittToQpBar c) = wittToQpBar c := by sorry

end WittEmbedding

section FrobeniusGroup

open Period WittVector MulSemiringAction HasEnoughRootsOfUnity OFlat

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

def FrobGroup (Γ : GroupOverGp p) : Type := Multiplicative ℤ × Γ
  deriving Group

def FrobGroup.snd : FrobGroup Γ →* Γ := MonoidHom.snd (Multiplicative ℤ) Γ

def FrobGroup.φ : FrobGroup Γ := (Multiplicative.ofAdd 1, 1)

def FrobGroup.inr : Γ →* FrobGroup Γ := MonoidHom.inr (Multiplicative ℤ) Γ

instance : MulSemiringAction (FrobGroup Γ) OFlat :=

  .compHom OFlat <|
    (zpowersHom _ (frobeniusEquiv OFlat p)).noncommCoprod ((toRingAut (Gp p) OFlat).comp toGp)
      fun n g ↦ Commute.zpow_left (RingEquiv.ext fun x ↦ by simp [frobenius_def]) _

lemma phi_smul_oFlat (x : OFlat) : FrobGroup.φ • x = frobEnd x := by sorry

lemma phi_smul_ainf (x : Ainf) : FrobGroup.φ • x = frobEnd x := by sorry

lemma phi_smul_wittCFlat (x : WittCFlat) : FrobGroup.φ • x = WittVector.frobenius x := by sorry

lemma FrobGroup.phi_pow_smul (n : ℕ) (x : Ainf) : φ ^ n • x = frobEnd^[n] x := by sorry

omit Γ

lemma isUnit_teichmuller_sub {a b : flatFq f} (h_ne : a ≠ b) :
    IsUnit (teichmuller p a - teichmuller p b) := by sorry

instance : HasEnoughRootsOfUnity (flatFq f) (p ^ f.val - 1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.KummerChartExistence.3084290430._hygCtx._hyg.5", "f"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_flatFq_teichmuller_eq {K : Type*} [Field K] (s : WittFq f →+* K) (x : K)
    (hx : x ≠ 0 → x ^ (p ^ f.val - 1) = 1) :
    ∃ a : flatFq f, s (teichmuller p a) = x := by sorry

lemma fixes_roots_iff_fixesLambda (g : Gp p) :
    (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f.val - 1) = 1 → g ζ = ζ) ↔ FixesLambda f g := by sorry

end FrobeniusGroup

section KummerChartExists

open Period OFlat Variety PadicComplex NeZero PowerSeries Ideal WittVector Selmer IsLocalRing
  PreTilt

attribute [local instance low] Fintype.ofFinite

variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))

lemma exists_smul_teichmuller_eq (C : Subgroup (Gp p)) [hC : IsClosed (C : Set (Gp p))]
    {π : PadicAlgCl p}
    (h_transitive :
      ∀ {x y : PadicAlgCl p} {n : ℕ}, 0 < n → x ^ n = π → y ^ n = x ^ n → ∃ g ∈ C, g • x = y)
    (u v : OFlat) (e : ℕ) [NeZero e] (hu : (u.untilt ^ e).val = π)
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g ∈ C, g • teichmuller p u = teichmuller p v := by sorry

class KummerChart extends chart : Chart where

  subgroup : Subgroup Γ

  index_coprime : subgroup.index.Coprime p

  fixes (g : subgroup) : chart.FixesThetaZ (toGp (g : Γ))

  isChartOf : chart.IsChartOf (toGp.comp subgroup.subtype)

  nearOne_le : nearOne Γ ≤ Filter.map subgroup.subtype ⊤

  exists_smul_z (l : ℕ) :
    ∃ g : subgroup, toGp (g : Γ) • (chart.z : Ainf) = teichmuller p epsTilt ^ l * chart.z

@[simp]
lemma KummerChart.thetaPhiInv_phi_pow [GroupOverGp p] (a : ℕ) (r : Ainf) :
    thetaPhiInv a (FrobGroup.φ ^ a • r) = theta r := by sorry

variable {Γ} [k : KummerChart Γ]

def KummerChart.differentBound : ℕ := if k.e = 1 then 0 else padicValNat p k.e + 1

def KummerChart.IsUnramified : Prop := k.E = k.z + p ∧ k.e = 1 ∧ k.differentBound = 0

lemma KummerChart.chart_isChartOf : k.chart.IsChartOf Γ.overGp.toGp := by sorry

lemma Chart.exists_smul_z_eq_of_transitive (c : Chart) (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p]
    {π₀ : PadicAlgCl p}
    (h_transitive : ∀ {x y : PadicAlgCl p} {n : ℕ}, 0 < n → x ^ n = π₀ → y ^ n = x ^ n →
      ∃ g ∈ 𝒥.toGp.range, g • x = y)
    (h_untilt : (c.varpiFlat.untilt : ℂ_[p]) = π₀) (l : ℕ) :
    ∃ g : Γ, 𝒥.toGp g • (c.z : Ainf) = teichmuller p epsTilt ^ l * c.z := by sorry

lemma associated_pow_neg_of_irreducible (V : OpenSubgroup (Gp p)) {e : ℕ}
    (L : IsLocalGalois (V : Subgroup (Gp p)) (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p))
    (h_ord : ordRat (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p) =
      e • ordRat ℚ_[p] (intQpBar p))
    {π : valRingBelow (fixedFieldOf (V : Subgroup (Gp p))) (intQpBar p)} (hπ : Irreducible π) :
    Associated (π ^ e) (-p) := by sorry

structure KummerChart.IsChartFor (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p] (k : KummerChart ⟨Γ⟩) :
    Prop where

  fixes_thetaZ : ∀ g : Γ, k.FixesThetaZ (𝒥.toGp g)

  e_mul_f_eq_index : k.e * k.f = 𝒥.toGp.range.index

  isUnramified_of_inertia_le : inertiaGroup (Gp p) (intQpBar p) ≤ 𝒥.toGp.range → k.IsUnramified

  exists_isFrob : ∃ φ ∈ 𝒥.toGp.range, IsFrob (intQpBar p) (p ^ k.f.val) φ

lemma exists_kummerChart (Γ : Type) [Group Γ] [𝒥 : OverGp Γ p] :
    ∃ k : KummerChart ⟨Γ⟩, KummerChart.IsChartFor Γ k := by sorry

end KummerChartExists

end New.Lift

end
