import Lib.Adelic.Adeles.StrongApproximation
import Lib.General.Groups.ProfiniteCharacters
import Lib.General.Measure.HaarModulus

noncomputable section

section Ideles

open IsDedekindDomain Set Units FiniteAdeleRing

namespace New

variable {K : Type*} [Field K] [NumberField K]

abbrev principalIdele : Kˣ →* (𝔸f K)ˣ := map (algebraMap K (𝔸f K)).toMonoidHom

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)

abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ :=
  map (MonoidHom.inr (NumberField.InfinitePlace K → ℂ) (𝔸f K))

def locFullIdele : (LocField v)ˣ →* (𝔸 K)ˣ := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))

def ideleAt : (𝔸f K)ˣ →* (LocField v)ˣ := map (evalAt v).toMonoidHom

def idelesUnitOff : Subgroup (𝔸f K)ˣ := ⨅ v ∉ S, ((map Valued.v.toMonoidHom).comp (ideleAt v)).ker

@[simp]
lemma locIdele_apply_self (x : (LocField v)ˣ) : (locIdele v x).val v = x := by sorry

@[simp]
lemma ideleAt_locIdele (x : (LocField v)ˣ) : ideleAt v (locIdele v x) = x := by sorry

@[fun_prop]
lemma continuous_ideleAt : Continuous (ideleAt v) := by sorry

lemma finite_setOf_valued_val_ne_one : {v : FinPlace K | Valued.v (a.val v) ≠ 1}.Finite := by sorry

lemma idelesUnitOff_empty : idelesUnitOff ∅ = (Ô K).units := by sorry

lemma isOpen_idelesUnitOff : (idelesUnitOff S).IsOpen := by sorry

variable {S a v} {w : FinPlace K}

@[simp]
lemma locIdele_apply_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : (locIdele v x).val w = 1 := by sorry

@[simp]
lemma ideleAt_locIdele_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : ideleAt w (locIdele v x) = 1 := by sorry

@[simp]
lemma mem_idelesUnitOff :
    a ∈ idelesUnitOff S ↔ ∀ v : FinPlace K, v ∉ S → Valued.v (a.val v) = 1 := by sorry

lemma idelesUnitOff_mono {T : Set (FinPlace K)} (h_sub : S ⊆ T) :
    idelesUnitOff S ≤ idelesUnitOff T := by sorry

lemma isCompact_idelesUnitOff_empty : IsCompact (idelesUnitOff (K := K) ∅ : Set (𝔸f K)ˣ) := by sorry

lemma principalIdele_mem_idelesUnitOff {x : Kˣ} :
    principalIdele x ∈ idelesUnitOff S ↔ x ∈ S.unit K := by sorry

lemma exists_finset_cover_mulSupport_ideleAt {U : Set (𝔸f K)ˣ} (hU : IsOpen U) (h_one : 1 ∈ U) :
    ∃ T : Finset (FinPlace K),
      (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ := by sorry

lemma mem_of_locIdele_mem {H : Subgroup (𝔸f K)ˣ} (hH : IsClosed H.carrier)
    (ha : ∀ v : FinPlace K, locIdele v (ideleAt v a) ∈ H) : a ∈ H := by sorry

lemma locIdele_mem_idelesUnitOff {x : (LocField v)ˣ} (hx_unit : Valued.v x.val = 1)
    {S : Set (FinPlace K)} : locIdele v x ∈ idelesUnitOff S := by sorry

lemma eventually_unramified {C : Type*} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h_open : ψ.ker.IsOpen) :
    ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → ψ (locIdele v x) = 1 := by sorry

def IsTotallyPositive (x : K) : Prop := ∀ φ : K →+* ℝ, 0 < φ x

end New

end Ideles

section IdeleClasses

open NumberField IsDedekindDomain FractionalIdeal WithZero Subgroup ClassGroup HeightOneSpectrum
  Function Units FiniteAdeleRing Valued

namespace New

variable {K : Type*} [Field K] [NumberField K] {R S : Set (FinPlace K)}

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

@[ext]
lemma fractionalIdeal_count_ext {I J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ}
    (h_count : ∀ v : FinPlace K, count K v I.val = count K v J) :
    I = J := by sorry

lemma exists_idele_divisor_hom :
    ∃ d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,

      (∀ (a : (𝔸f K)ˣ) (w : FinPlace K), v (a.val w) ≤ 1 ↔ 0 ≤ count K w (d a).val) ∧

      d.ker = idelesUnitOff ∅ ∧

      (∀ w : FinPlace K, d (locIdele w (uniformizer w)) =
        FractionalIdeal.mk0 K ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ∧

      ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x := by sorry

lemma exists_idele_classGroup_hom :
    ∃ c : (𝔸f K)ˣ →* ClassGroup (𝓞 K), c.ker = principalIdele.range ⊔ idelesUnitOff ∅ := by sorry

lemma pow_classNumber_mem_principal_sup (a : (𝔸f K)ˣ) :
    a ^ classNumber K ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by sorry

lemma exists_valuation_eq_of_mem_sup {a : (𝔸f K)ˣ}
    (ha : a ∈ principalIdele.range ⊔ idelesUnitOff S) :
    ∃ x : Kˣ, ∀ w : FinPlace K, w ∉ S → w.valuation K x.val = v (a.val w) := by sorry

lemma exists_sup_idelesUnitOff_eq_top (hR : R.Finite) (R' : Set (FinPlace K)) (hR' : R'.Finite) :
    ∃ T : Set (FinPlace K), T.Finite ∧ R ⊆ T ∧ (∀ v ∈ R', v ∈ T → v ∈ R) ∧
      principalIdele.range ⊔ idelesUnitOff T = ⊤ := by sorry

lemma exists_superset_sup_idelesUnitOff_eq_top (hR : R.Finite) :
    ∃ S : Set (FinPlace K), S.Finite ∧ R ⊆ S ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ := by sorry

lemma finiteIndex_idele_subgroup_of_isOpen (H : Subgroup (𝔸f K)ˣ) (h_open : H.IsOpen)
    (h_pos : ∀ x : Kˣ, IsTotallyPositive x.val → principalIdele x ∈ H) : H.FiniteIndex := by sorry

instance : NonarchimedeanGroup (𝔸f K)ˣ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.ClassField.Places.Ideles.449262018._hygCtx._hyg.3", "inst._@.Lib.ClassField.Places.Ideles.449262018._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end IdeleClasses

end
