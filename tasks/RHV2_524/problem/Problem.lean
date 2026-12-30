import Lib.Adelic.QuotientMeasure.UnfoldingInStages
import Lib.Weil.DualPair.WeilAction

namespace New.Grading

open Space Matrix MeasureTheory Measure Subgroup Fintype

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

private lemma exists_matrix_eq_ite_of_sub_one_lowers (w : ι → ℤ) (q : 𝔸 E → E)
    {n : Matrix ι ι (𝔸 E)} (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ Z : Matrix ι ι E, ∀ i k : ι,
      Z i k = if w k ≤ w i then (1 : Matrix ι ι E) i k else q (((n - 1) * Z.map toAdele) i k) := by sorry

private lemma exists_unitriangular_mul_map_mem_matrix (w : ι → ℤ) {A : Set (𝔸 E)} {q : 𝔸 E → E}
    (hq : ∀ a : 𝔸 E, toAdele (q a) + a ∈ A) (n : Matrix ι ι (𝔸 E))
    (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ r ∈ unitriangular w E,
      n * (r : Matrix ι ι E).map toAdele ∈ (insert 0 (insert 1 A)).matrix := by sorry

open scoped Pointwise in

lemma isCocompact_ratBessel : (Y.ratBessel.subgroupOf Y.besselGroup).IsCocompact := by sorry

lemma exists_ratCoordMatrix_eq_eichlerMap (x y : ι → 𝔸 E) (k : ℤ)
    (hx : ∀ p : ι, Y.gradeOf p ≤ 0 ⊔ k → x p = 0)
    (hy : ∀ q : ι, Y.gradeOf q ≠ -k → y q = 0) :
    let J : Matrix ι ι (𝔸 E) := V.J.map toAdele
    ∃ u ∈ Y.unipotent, V.ratCoordMatrix u = eichlerMap J x y (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) := by sorry

noncomputable abbrev besselMeasure : Measure Y.besselGroup :=
  (Y.ratBessel.subgroupOf Y.besselGroup).quotMeasure haar

instance isFiniteMeasure_besselMeasure : IsFiniteMeasure Y.besselMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "ι", "X", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.5", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.8", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.14", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.17", "inst._@.Lib.Weil.Periods.BesselIntegral.2700773587._hygCtx._hyg.20", "s", "ε", "N", "V", "Y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isMulRightInvariant_haar_besselGroup : IsMulRightInvariant (G := Y.besselGroup) haar := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "ι", "X", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.5", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.8", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.14", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.17", "inst._@.Lib.Weil.Periods.BesselIntegral.3784866715._hygCtx._hyg.20", "s", "ε", "N", "V", "Y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

private noncomputable def besselRow {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1}) (n : G E ε)
    (p : q × X) : 𝔸 E :=
  ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))

omit [Fintype X] in

private lemma besselRow_mul_of_mem_unipotent {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1})
    {n m : G E ε} (hn : n ∈ Y.unipotent) (hm : m ∈ Y.unipotent) :
    Y.besselRow v (n * m) = Y.besselRow v n + Y.besselRow v m := by sorry

private lemma besselRow_eq_of_ratCoordMatrix_eq_eichlerMap {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) (b : q × X → 𝔸 E) (ς : 𝔸 E) {u : G E ε}
    (hu : V.ratCoordMatrix u = eichlerMap (V.J.map toAdele) (Pi.single 1 1 ∘ Y.gradeOf)
      (fun l : ι ↦ ∑ k : q × X,
        (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)) ς) :
    Y.besselRow v u = b := by sorry

private lemma exists_continuous_unipotent_besselRow_mul {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    ∃ u : (q × X → 𝔸 E) → G E ε, Continuous u ∧ (∀ b : q × X → 𝔸 E, u b ∈ Y.unipotent) ∧
      ∀ n : G E ε, n ∈ Y.unipotent → ∀ b : q × X → 𝔸 E,
        Y.besselRow v (n * u b) = b + Y.besselRow v n := by sorry

private lemma isMulRightInvariant_haar_comap_Gamma {pr : Y.besselGroup →* G E (1 : X → ℤˣ)}
    [S_closed : IsClosed ((stdSpace E X).Γ.comap pr).carrier]
    (pr_rat : ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → pr r ∈ (stdSpace E X).Γ) :
    (haar : Measure ((stdSpace E X).Γ.comap pr)).IsMulRightInvariant := by sorry

omit [DecidableEq X] in

private lemma integral_add_sub_quotMean_eq_zero {q : Type*} [Fintype q] {F : (q × X → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (ratVectors E (q × X)) F) (c : q × X → 𝔸 E) :
    ∫ b : q × X → 𝔸 E, F (b + c) - quotMean (ratVectors E (q × X)) F
      ∂(ratVectors E (q × X)).quotMeasure = 0 := by sorry

lemma integral_besselMeasure_eq_of_mean {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    let row (n : G E ε) (p : q × X) : 𝔸 E :=
      ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))
    ∃ κ : ℂ, ∀ {φ : Y.besselGroup → ℂ} {f : G E (1 : X → ℤˣ) → (q × X → 𝔸 E) → ℂ}
      {M : G E (1 : X → ℤˣ) → ℂ},
      (φ_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft φ) → (φ_cont : Continuous φ) →
      (φ_eq : ∀ (n : G E ε) (hn : n ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)),
        φ (⟨n, Y.unipotent_le_besselGroup hn⟩ * ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩) =
          f a (row n)) →
      (f_mean : ∀ a : G E (1 : X → ℤˣ), IsContPeriodic (ratVectors E (q × X)) (f a) ∧
        quotMean (ratVectors E (q × X)) (f a) = M a) →
      (M_cont : Continuous M) → (M_inv : (stdSpace E X).Γ.FixesLeft M) →
      ∫ r : Y.besselGroup, φ r ∂Y.besselMeasure =
        κ * ∫ a : G E (1 : X → ℤˣ), M a ∂(stdSpace E X).quotMeasure := by sorry

end New.Grading

section SurvivingOrbit

namespace New.Grading

open Matrix WeilData Finset Space Finite

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' (s - 1)) [WeilData E]

abbrev Survives (D : ι' → ℤ) (w : Matrix ι' ι (𝔸 E)) : Prop :=
  ∀ u ∈ Y.unipotent,
    HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) ∧
    HasDegreeGe D Y.gradeOf 1 (w * (V.ratCoordMatrix u - 1)) →
    V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') =
      V.homBicharacter V' (w * V.ratCoordMatrix u) w

omit [Fintype X'] in

lemma formAdjoint_mul_self_mulVec_apply_eq_of_survives {w : Matrix ι' ι (𝔸 E)} {D : ι' → ℤ}
    (survives : Y.Survives Y' D w) (v : ι → 𝔸 E) (k : ι)
    (hv : ∀ p : ι, Y.gradeOf p < 1 ⊔ (2 + Y.gradeOf k) → v p = 0)
    (hwv : ∀ p : ι', D p ≤ Y.gradeOf k ⊔ -1 → (w *ᵥ v) p = 0)
    (hw_col : ∀ (p : ι') (q : ι), D p + Y.gradeOf q ≤ 0 → w p (Y.stringReversal k) = 0 ∨ v q = 0) :
    ((V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y') *ᵥ v) k =
      ((V.formAdjoint V' w * w) *ᵥ v) k := by sorry

omit [WeilData E] [Fintype X] in

lemma exists_gradeOf_succ_isUnit_stringMap (k : ι')
    (hk : (if (Y'.indexEquiv.symm k).isRight then 0 else 1) ≤ Y'.gradeOf k) :
    ∃ a : ι,
      Y.gradeOf a = Y'.gradeOf k + 1 ∧
      IsUnit (Y.stringMap Y' k a) ∧
      ∀ {w : Matrix ι' ι (𝔸 E)}, Y.AgreesWithStringMap Y' w → ∀ m : ι' → 𝔸 E,
        (∀ l : ι', Y'.gradeOf l ≤ Y'.gradeOf k ∨ m l = 0) →
        m ⬝ᵥ (fun l : ι' ↦ w l a) = m k * Y.stringMap Y' k a := by sorry

omit [WeilData E] in

lemma agreesWithStringMap_mul_iff {w : Matrix ι' ι (𝔸 E)} {γ : G E ε} (hγ : γ ∈ Y.besselGroup)
    (hw : Y.AgreesWithStringMap Y' w) (δ : G E ε') :
    Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ)) ↔ δ ∈
      Y'.besselGroup := by sorry

lemma hasDegreeGe_of_survives {w : Matrix ι' ι (𝔸 E)} (hw : Y.AgreesWithStringMap Y' w)
    (survives : Y.Survives Y' Y'.gradeOf w) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0 (w - Y.stringMap Y') := by sorry

private lemma hasLeftInv_submatrix_of_survives {x : Matrix ι' ι E}
    (hx : Y.Survives Y' 0 (x.map toAdele)) :
    HasLeftInv (k := univ.filter fun a : ι ↦ 0 < Y.gradeOf a) (x.submatrix id (↑)) := by sorry

lemma exists_agreesWithStringMap (w : Matrix ι' ι (𝔸 E)) (hw : w ∈ ratMatrices E ι' ι)
    (survives : Y.Survives Y' 0 w) :
    ∃ δ ∈ V'.Γ, Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * w) := by sorry

end New.Grading

end SurvivingOrbit
