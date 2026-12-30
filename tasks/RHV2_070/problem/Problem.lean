import Lib.General.LinearAlgebra.IntegralLattices

section NonUnitalUnits

@[simps! apply_val]
def New.unitsMapNonUnital {K R : Type*} [Ring K] [Ring R] (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  Units.map
    { toFun (x : K) := 1 + f (x - 1)
      map_one' := by simp

      map_mul' := by noncomm_ring [← map_mul, ← map_add, implies_true] }

open Matrix Module Basis Submodule

lemma New.exists_GL_col_mem_of_span {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (s : Set (n → K)) (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by sorry

end NonUnitalUnits

section HaarModulus

open MeasureTheory Measure Set Pointwise ENNReal Function AddSubgroup

namespace New

section Invariant

variable {Z G : Type _} [Group Z] [MeasurableSpace Z] [MeasurableMul Z]

@[to_additive]
lemma measure_le_of_div_mem {ζ : Measure Z} [IsMulRightInvariant ζ] {E K : Set Z}
    (h_transl : ∀ y ∈ E, ∃ g : Z, ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K := by sorry

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

@[to_additive HasAddStableLifts
]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

@[to_additive]
lemma map_restrict_apply_preimage_mul_mul (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) (a b : G) {S : Set G} (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by sorry

@[to_additive]
lemma isMulLeftInvariant_map_restrict (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) : ((μ.restrict O).map π).IsMulLeftInvariant := by sorry

variable [MeasurableInv G]

@[to_additive measure_smul_map_restrict_eq_smul_neg]
lemma measure_smul_map_restrict_eq_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by sorry

@[to_additive isAddLeftInvariant_measure_smul_neg]
lemma isMulLeftInvariant_measure_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant := by sorry

@[to_additive]
lemma map_restrict_haar_eq (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv ∧
      (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant := by sorry

end Invariant

section ScalingFactor

variable {A B G : Type _} [Group G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [ContinuousConstSMul G A] [PolishSpace A]

lemma inv_distribHaarChar_eq_relIndex_div (L : AddSubgroup A) (hL_open : IsOpen (L : Set A))
    (hL_compact : IsCompact (L : Set A)) (g : G) :
    (distribHaarChar A g : ℝ)⁻¹ = ((g • L).relIndex L : ℝ) / (L.relIndex (g • L) : ℝ) := by sorry

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace A] [BorelSpace A]

lemma map_addHaar_eq_smul_of_semiconj (μ : Measure B) [μ.IsAddHaarMeasure] {ν : Measure A}
    [ν.IsAddHaarMeasure] (e : B ≃ₜ+ A) {ψ : A → A} {φ : B → B}
    (h_semiconj : ∀ x : B, e (φ x) = ψ (e x)) (hψ : Measurable ψ) {c : ℝ≥0∞}
    (hν : ν.map ψ = c • ν) : μ.map φ = c • μ := by sorry

lemma map_const_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = (distribHaarChar A a)⁻¹ • ν := by sorry

lemma map_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = ENNReal.ofReal (distribHaarChar A a : ℝ)⁻¹ • ν := by sorry

end ScalingFactor

variable {n R : Type _} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace R]

instance : ContinuousSMul (GL n R) (n → R) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "R", "inst._@.Lib.General.Measure.HaarModulus.2243565876._hygCtx._hyg.4", "inst._@.Lib.General.Measure.HaarModulus.2243565876._hygCtx._hyg.7", "inst._@.Lib.General.Measure.HaarModulus.2243565876._hygCtx._hyg.10", "inst._@.Lib.General.Measure.HaarModulus.2243565876._hygCtx._hyg.13", "inst._@.Lib.General.Measure.HaarModulus.2243565876._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : ContinuousConstSMul (GL n R) (n → R) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "R", "inst._@.Lib.General.Measure.HaarModulus.4198417651._hygCtx._hyg.4", "inst._@.Lib.General.Measure.HaarModulus.4198417651._hygCtx._hyg.7", "inst._@.Lib.General.Measure.HaarModulus.4198417651._hygCtx._hyg.10", "inst._@.Lib.General.Measure.HaarModulus.4198417651._hygCtx._hyg.13", "inst._@.Lib.General.Measure.HaarModulus.4198417651._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def genIndex : MulChar R ℝ :=
  MulChar.ofUnitHom (NNReal.toRealHom.toMonoidHom.comp (distribHaarChar R)).toHomUnits⁻¹

lemma genIndex_eq_inv_distribHaarChar (a : Rˣ) :
    genIndex (a : R) = (distribHaarChar R a : ℝ)⁻¹ := by sorry

lemma genIndex_pos (a : Rˣ) : 0 < genIndex (a : R) := by sorry

lemma genIndex_eq_relIndex_div [PolishSpace R] (L : AddSubgroup R) (hL_open : IsOpen (L : Set R))
    (hL_compact : IsCompact (L : Set R)) (u : Rˣ) :
    genIndex (u : R) = ((u • L).relIndex L : ℝ) / (L.relIndex (u • L) : ℝ) := by sorry

variable [PolishSpace R] {O : Subring R}

lemma genIndex_eq_card (hO_open : IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {a : R} (ha : a ∈ O) (h_unit : IsUnit a) :
    genIndex a = Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by sorry

lemma genIndex_det_eq_one (hO_open : IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {V : GL n R} (hV : V ∈ intGL n O) : genIndex V.val.det = 1 := by sorry

lemma distribHaarChar_eq_one_of_mem_intGL (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) {k : GL n R} (hk : k ∈ intGL n O) :
    distribHaarChar (n → R) k = 1 := by sorry

lemma distribHaarChar_diagGL (d : n → Rˣ) :
    distribHaarChar (n → R) (diagGL d) = ∏ i : n, distribHaarChar R (d i) := by sorry

lemma inv_distribHaarChar_GL_eq_genIndex_det (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) (hO_val : IsValuationPair O) (g : GL n R) :
    (distribHaarChar (n → R) g : ℝ)⁻¹ = genIndex g.val.det := by sorry

end New

end HaarModulus

section GeneralisedIndex

open Units AddSubgroup
open scoped Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

lemma IsIntMatrix.det_mem {M : Matrix n n A} (hM : IsIntMatrix R M) : M.det ∈ R := by sorry

lemma IsIntMatrix.adjugate {M : Matrix n n A} (hM : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate := by sorry

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

lemma one_le_genIndex [hR : IsAdelic R] {u : A} (hu : u ∈ R) (h_unit : IsUnit u) :
    1 ≤ genIndex u := by sorry

@[simp]
lemma genIndex_star [hR : IsAdelic R] (a : A) : genIndex (star a) = genIndex a := by sorry

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] in

lemma toAddSubgroup_colLattice (M : GL n A) :
    (colLattice R M.val).toAddSubgroup = M • (intVectors R n).toAddSubgroup := by sorry

lemma submoduleIndex_colLattice_div [hR : IsAdelic R] {M : GL n A} :
    (submoduleIndex (colLattice R M.val) (intVectors R n) : ℝ) /
        (submoduleIndex (intVectors R n) (colLattice R M.val) : ℝ) =
      genIndex M.val.det := by sorry

lemma submoduleIndex_colLattice_intVectors [hR : IsAdelic R] {M : GL n A}
    (hM : IsIntMatrix R M.val) :
    submoduleIndex (colLattice R M.val) (intVectors R n) = genIndex M.val.det := by sorry

end New

end GeneralisedIndex
