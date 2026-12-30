import Lib.GLn.SchurModule.SchurNorm

namespace New

open DoubleCoset Finset Function LinearMap HasFiniteType Module

variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W]
  {e : Γ →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G]

lemma levelSpace_smoothFormRep_apply [IsTopologicalGroup G] {φ : SmoothForm e ρ}
    (hφ : φ ∈ levelSpace (smoothFormRep e ρ) K χ) (γ : Γ) (g : G) (k : K) :
    φ.val (e γ * g * k) = χ k • ρ γ (φ.val g) := by sorry

lemma levelSpace_ext_doubleCosets [IsTopologicalGroup G] {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    {φ ψ : levelSpace (smoothFormRep e ρ) K χ}
    (h_rep : ∀ c : DoubleCosets e.range K, φ.val.val (r c) = ψ.val.val (r c)) : φ = ψ := by sorry

variable (e ρ χ) in

def evalClassReps [IsTopologicalGroup G] (r : DoubleCosets e.range K → G) :
    levelSpace (smoothFormRep e ρ) K χ →ₗ[ℂ] DoubleCosets e.range K → W :=
  ((funLeft ℂ W r).domRestrict (SmoothForm e ρ)).domRestrict (levelSpace (smoothFormRep e ρ) K χ)

lemma evalClassReps_apply [IsTopologicalGroup G] (r : DoubleCosets e.range K → G)
    (φ : levelSpace (smoothFormRep e ρ) K χ) (c : DoubleCosets e.range K) :
    evalClassReps e ρ χ r φ c = φ.val.val (r c) := by sorry

lemma evalClassReps_injective [IsTopologicalGroup G] {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c) :
    Function.Injective (evalClassReps e ρ χ r) := by sorry

instance : Fact ((1 : K →* ℂ) =ᶠ[nhds 1] 1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.3055896924._hygCtx._hyg.5", "K", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.3055896924._hygCtx._hyg.40"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (e ρ χ)
  [o : Fact (χ =ᶠ[nhds 1] 1)]
  [H : HasFiniteType e.range K]

  [i : Fact (Injective e)]

omit H i in

lemma mem_smoothFunctions_of_eigen [IsTopologicalGroup G] (hK : IsOpen (K : Set G)) {f : G → W}
    (hf : ∀ k : K, rightRegular ℂ G W k f = χ k • f) :
    f ∈ (smoothFunctions ℂ).toSubmodule := by sorry

variable (K) in

noncomputable def transporter (x y : G) : Finset Γ :=
  (exists_transporter e.range i.out .rfl K x y).choose

open scoped Classical in
variable {e} in

lemma mem_transporter_iff_and_card (x y : G) :
    (∀ γ : Γ, γ ∈ transporter K e x y ↔ e γ ∈ e.range ∧ x⁻¹ * e γ * y ∈ K) ∧
      #(transporter K e x y) = if DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K y then
        Nat.card (classAut e.range K x) else 0 := by sorry

variable {e} in
lemma mem_transporter {x y : G} {γ : Γ} : γ ∈ transporter K e x y ↔ x⁻¹ * e γ * y ∈ K := by sorry

open scoped Classical in

lemma card_transporter (x y : G) :
    #(transporter K e x y) = if DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K y then
      Nat.card (classAut e.range K x) else 0 := by sorry

open scoped Classical in

noncomputable def deltaFun (x : G) : W →ₗ[ℂ] G → W :=
  .pi fun y : G ↦ ∑ γ ∈ transporter K e x y,
    if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ else 0

open scoped Classical in
omit o in

lemma deltaFun_apply (x : G) (v : W) (y : G) :
    deltaFun e ρ χ x v y = ∑ γ ∈ transporter K e x y,
      if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ v else 0 := by sorry

omit o in

lemma rightRegular_deltaFun (x : G) (v : W) (k : K) :
    rightRegular ℂ G W k (deltaFun e ρ χ x v) = χ k • deltaFun e ρ χ x v := by sorry

omit o in

lemma deltaFun_map_mul (x : G) (v : W) (γ : Γ) (y : G) :
    deltaFun e ρ χ x v (e γ * y) = ρ γ (deltaFun e ρ χ x v y) := by sorry

variable [IsTopologicalGroup G]

noncomputable def deltaForm (x : G) : W →ₗ[ℂ] levelSpace (smoothFormRep e ρ) K χ :=
  .codRestrict (levelSpace (smoothFormRep e ρ) K χ)
    (.codRestrict (SmoothForm e ρ) (deltaFun e ρ χ x) fun v ↦
      ⟨mem_smoothFunctions_of_eigen χ H.isOpen (rightRegular_deltaFun e ρ χ x v),
        deltaFun_map_mul e ρ χ x v⟩)
    fun v k ↦ Subtype.ext (rightRegular_deltaFun e ρ χ x v k)

open scoped Classical in

lemma deltaForm_apply (x : G) (v : W) (y : G) :
    (deltaForm e ρ χ x v).val.val y = ∑ γ ∈ transporter K e x y,
      if h : x⁻¹ * e γ * y ∈ K then χ ⟨x⁻¹ * e γ * y, h⟩ • ρ γ⁻¹ v else 0 := by sorry

lemma sum_deltaForm_apply_rep (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (f : DoubleCosets e.range K → W) (d : DoubleCosets e.range K) :
    (∑ c : DoubleCosets e.range K, deltaForm e ρ χ (r c) (f c)).val.val (r d) = f d := by sorry

noncomputable def freeLevelEquiv (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c) :
    levelSpace (smoothFormRep e ρ) K χ ≃ₗ[ℂ] DoubleCosets e.range K → W where
  toLinearMap := evalClassReps e ρ χ r
  invFun f := ∑ c : DoubleCosets e.range K, deltaForm e ρ χ (r c) (f c)
  left_inv φ :=
    levelSpace_ext_doubleCosets hr (sum_deltaForm_apply_rep e ρ χ h_free hr
      (evalClassReps e ρ χ r φ))
  right_inv f := funext (sum_deltaForm_apply_rep e ρ χ h_free hr f)

lemma freeLevelEquiv_apply (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (φ : levelSpace (smoothFormRep e ρ) K χ) (c : DoubleCosets e.range K) :
    freeLevelEquiv e ρ χ h_free hr φ c = φ.val.val (r c) := by sorry

lemma freeLevelEquiv_symm_apply (h_free : ∀ g : G, classAut e.range K g = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (f : DoubleCosets e.range K → W) :
    (freeLevelEquiv e ρ χ h_free hr).symm f =
      ∑ c : DoubleCosets e.range K, deltaForm e ρ χ (r c) (f c) := by sorry

variable {e ρ χ}

lemma classSum_deltaForm (L : G → W →+ ℂ) {x : G} {v : W}
    (hL : ∀ (γ : Γ) (k : K), L (e γ * x * k) (χ k • ρ γ v) = L x v) :
    classSum e.range K (fun g : G ↦ L g ((deltaForm e ρ χ x v).val.val g)) = L x v := by sorry

instance finite_levelSpace_smoothFormRep [Module.Finite ℂ W] :
    Module.Finite ℂ (levelSpace (smoothFormRep e ρ) K χ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "Γ", "W", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.5", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.8", "K", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.13", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.16", "e", "ρ", "χ", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.40", "H", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.66", "inst._@.Lib.Adelic.AutomorphicForms.HeckeEigenforms.2377486082._hygCtx._hyg.69"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma finrank_levelSpace_smoothFormRep [Module.Finite ℂ W]
    (h_free : ∀ g : G, classAut e.range K g = ⊥) :
    finrank ℂ (levelSpace (smoothFormRep e ρ) K χ) =
      Nat.card (DoubleCosets e.range K) * finrank ℂ W := by sorry

end New

section FormRepresentation

open Submodule Subgroup ComplexOrder

namespace New.Space

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n] [CMType E] (V : Space E n 1)
  (κ : Weight E)

lemma exists_isUnitary_formTranslation :
    ∃ B : V.forms κ →ₗ⋆[ℂ] V.forms κ →ₗ[ℂ] ℂ, IsUnitary (V.formTranslation κ) B := by sorry

lemma finite_formTranslation_levelSpace {K : Subgroup (Gf E n)} (hK : K.IsOpen) (χ : K →* ℂ := 1) :
    Module.Finite ℂ (levelSpace (V.formTranslation κ) K χ) := by sorry

end New.Space

end FormRepresentation

namespace New

open Submodule Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma exists_inf_trivialOn_le {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ S : Finset (FinPlace E), (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E n ⊓ trivialOn n S ≤ H := by sorry

lemma eventually_maxCompactAt_le {K : Subgroup (Gf E n)} (hK : K.IsOpen) :
    ∀ᶠ v : FinPlace E in Filter.cofinite, maxCompactAt n v ≤ K := by sorry

variable {V : Space E n 1} {κ : Weight E} {S : Finset (FinPlace E)} {f : V.forms κ} {w : FinPlace E}

lemma hasHeckePolyAt_iff (hw : star w ≠ w) {P : Polynomial ℂ} :
    HasHeckePolyAt f.val w hw P ↔
      f ∈ sphericalAt (V.formTranslation κ) w ∧
        ∃ t : ℕ → ℂ, P = heckePoly w.q (Fintype.card n) t ∧
          ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by sorry

noncomputable def offPartComap (hw : star w ≠ w) (H : OpenSubgroup (Gf E n)) :
    OpenSubgroup (Gf E n) :=
  H.comap
    (MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hw (g.atPlace w))⁻¹) (by
      simp [(commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) _).inv_left.eq,
        mul_assoc]))
    (by simp; fun_prop)

lemma le_span_isSphericalOff (M : Submodule ℂ (V.forms κ))
    (h_level : M ≤ levelSpace (V.formTranslation κ) (stdLevel E n ⊓ trivialOn n S) 1)
    [Module.Finite ℂ M]
    (h_hecke : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → star w ∉ S →
      ∀ j : ℕ, ∀ f ∈ M, heckeSplit (V.formTranslation κ) hw j f ∈ M) :
    M ≤ span ℂ {f ∈ M | ∃ P : FinPlace E → Polynomial ℂ, IsSphericalOff S f.val P} := by sorry

end New
