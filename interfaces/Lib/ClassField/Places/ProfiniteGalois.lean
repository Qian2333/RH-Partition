import Lib.ClassField.GaloisCohomology.ContinuousCocycles

open Function MulSemiringAction InfiniteGalois Subgroup Units IntermediateField IsScalarTower Module
  Fact Subtype DFunLike MulAction Topology algebraMap

namespace New

instance {K : Type*} [Field K] [CharZero K] [Algebra K Ω] : IsAlgClosure K Ω := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.ClassField.Places.ProfiniteGalois.897415183._hygCtx._hyg.3", "inst._@.Lib.ClassField.Places.ProfiniteGalois.897415183._hygCtx._hyg.6", "inst._@.Lib.ClassField.Places.ProfiniteGalois.897415183._hygCtx._hyg.9"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def Ω.fieldEmb (K : Type*) [Field K] [NumberField K] : K →+* Ω := Classical.ofNonempty

section

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  (H U : Subgroup Γ) [h : IsClosed (X := Γ) H] [Fact (IsOpen (X := Γ) U)]

instance (U : OpenSubgroup Γ) : Fact (IsOpen (X := Γ) U.toSubgroup) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "inst._@.Lib.ClassField.Places.ProfiniteGalois.625695942._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.625695942._hygCtx._hyg.8", "U"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [IsGalois K Ω] : IsProGalois Gal(Ω/K) K Ω := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "Ω", "inst._@.Lib.ClassField.Places.ProfiniteGalois.2282919679._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ProfiniteGalois.2282919679._hygCtx._hyg.14", "inst._@.Lib.ClassField.Places.ProfiniteGalois.2282919679._hygCtx._hyg.17", "inst._@.Lib.ClassField.Places.ProfiniteGalois.2282919679._hygCtx._hyg.35"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [ContinuousMul Γ] : IsClosed (X := Γ) U := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3782344416._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3782344416._hygCtx._hyg.8", "U", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3782344416._hygCtx._hyg.28", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3782344416._hygCtx._hyg.35"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [CompactSpace Γ] : CompactSpace H := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "inst._@.Lib.ClassField.Places.ProfiniteGalois.690370076._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.690370076._hygCtx._hyg.8", "H", "h", "inst._@.Lib.ClassField.Places.ProfiniteGalois.690370076._hygCtx._hyg.35"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (H U : Subgroup Γ) [h : IsClosed (X := Γ) H] [Fact (IsOpen (X := Γ) U)]
  {Γ' L Ω' : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

instance : @IsProGalois H (fixedFieldOf H) Ω _ _ _ inferInstance _ _ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "K", "Ω", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.14", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.17", "inst._@.Lib.ClassField.Places.ProfiniteGalois.420759779._hygCtx._hyg.21", "G", "H", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

include G

lemma isLocallyConstant_smul (x : Ω) : IsLocallyConstant fun g : Γ ↦ g • x := by sorry

lemma isClosed_setOf_smul (x : Ω) (P : Ω → Prop) : IsClosed {g : Γ | P (g • x)} := by sorry

lemma continuous_of_equivariant_emb [IsProGalois Γ' L Ω'] {φ : Γ' → Γ}
    (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) : Continuous φ := by sorry

variable (Γ Γ')

lemma toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) := by sorry

lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K)) := by sorry

lemma exists_apply_smul_eq_of_comp_algebraMap_eq (j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x := by sorry

lemma exists_galois_restrict [IsProGalois Γ' L Ω']
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃ φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x := by sorry

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)

include J in
omit [Algebra K L] [IsScalarTower K L Ω] in

lemma isClosedEmbedding_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    IsClosedEmbedding φ := by sorry

omit [Algebra K L] [IsScalarTower K L Ω] in

lemma range_eq_fixingSubgroup_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by sorry

lemma index_range_eq_finrank_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range.index = finrank K L := by sorry

lemma isClosedEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x := by tauto) :
    IsClosedEmbedding φ ∧
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧
    φ.range.index = finrank K L := by sorry

lemma isOpenEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x)
    [Module.Finite K L] : IsOpenEmbedding φ := by sorry

lemma fixedFieldOf_fixingSubgroup (L : IntermediateField K Ω) :
    fixedFieldOf (fixingSubgroup Γ (L : Set Ω)) = L := by sorry

lemma eq_fixingSubgroup_of_isProGalois {V : Subgroup Γ} [J : IsProGalois V L Ω] :
    V = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧ V.index = finrank K L := by sorry

lemma fixingSubgroup_fixedFieldOf : fixingSubgroup Γ (fixedFieldOf H : Set Ω) = H := by sorry

lemma finrank_fixedFieldOf : finrank K (fixedFieldOf H) = H.index := by sorry

instance finiteDimensional_fixedFieldOf : FiniteDimensional K (fixedFieldOf U) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "K", "Ω", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.14", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.17", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.21", "G", "U", "inst._@.Lib.ClassField.Places.ProfiniteGalois.3751498215._hygCtx._hyg.36"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [NumberField K] : NumberField (fixedFieldOf U) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Γ", "K", "Ω", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.5", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.8", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.11", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.14", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.17", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.21", "G", "U", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.36", "inst._@.Lib.ClassField.Places.ProfiniteGalois.598233729._hygCtx._hyg.97"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New
