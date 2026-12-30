import New.UpperBound.Divisibility.MarkedPrimes

noncomputable section

section PlacesAtLevel

open Matrix Finset Valued WithZero New IsSplitLevel Gf

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

open scoped Classical in

def nonInducedPlaces : Finset (FinPlace D.E) :=
  univ.image fun τ : D.Φ ↦ star (D.inducedPlace τ)

lemma star_inducedPlace_mem_nonInducedPlaces (τ : D.Φ) :
    star (D.inducedPlace τ) ∈ D.nonInducedPlaces := by sorry

lemma natCast_mem_of_mem_nonInducedPlaces {w : FinPlace D.E} (hw : w ∈ D.nonInducedPlaces) :
    ↑D.N ∈ w.asIdeal := by sorry

instance isSplitLevel_nonInducedPlaces : IsSplitLevel D.nonInducedPlaces D.N := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "inst._@.New.UpperBound.Divisibility.SetupAtLevel.3647760375._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) : Gf D.E (D.X j) :=
  embedGL (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S)

abbrev diagPointN (j : ℕ) : Gf D.E (D.X j) := D.diagPoint j D.piNPlaces

abbrev dualPointN (j : ℕ) : Gf D.E (D.X j) :=
  D.diagPointN j * (D.diagPoint j D.nonInducedPlaces)⁻¹

def conjEmbedGL (j : ℕ) : GL (D.X j) (LocProd D.nonInducedPlaces) →* Gf D.E (D.X j) :=
  (MulAut.conj (D.diagPointN j)).toMonoidHom.comp embedGL

abbrev formRepAtN (j : ℕ) : Rep ℂ (GL (D.X j) (LocProd D.nonInducedPlaces)) :=
  Rep.of (X := D.FormX j) ((smoothFormRep (stdSpace D.E (D.X j)).embFin _).comp (D.conjEmbedGL j))

open scoped Classical in

lemma map_adeleExtension_diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) (τ : D.Φ) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.diagPoint j S).val =
      diagGL fun i : D.X j ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1 := by sorry

lemma directDatum_ne_zero_iff {j : ℕ} (M : Matrix (D.X j) (D.X j) (LocProd D.nonInducedPlaces)) :
    directDatum M ≠ 0 ↔ ∀ w : D.nonInducedPlaces,
      (∀ b c : D.X j, v (M b c w) ≤ 1) ∧
      ∀ b : D.X j, v (M b (.inr ()) w - if b.isLeft then 0 else 1) ≤ exp (-1) := by sorry

lemma directDatum_conj_ne_zero_iff {j : ℕ} (k : Gf D.E (D.X j)) :
    directDatum (atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k * D.diagPointN j)).val ≠ 0 ↔
      ∀ w ∈ D.nonInducedPlaces,
        (∀ b c : D.X j, v (k.atPlace w b c) ≤ 1) ∧
        (star w ∈ D.piNPlaces → ∀ b : D.X j,
          v (((k⁻¹.atPlace (star w)).val - 1) (.inr ()) b) ≤ exp (-1)) ∧
        (w ∈ D.piNPlaces → ∀ b : D.X j, v (((k.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1)) := by sorry

lemma atPlaces_conj_mem_mirabolic {j : ℕ} (k : D.levelX j) :
    atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k.val * D.diagPointN j) ∈ mirabolic := by sorry

lemma mem_levelX_of_mem_mirabolic {j : ℕ} {g : Gf D.E (D.X j)}
    (h_supp : g ∈ supportedOn (D.X j) D.nonInducedPlaces)
    (h_mir : atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * g * D.diagPointN j) ∈ mirabolic) :
    g ∈ D.levelX j := by sorry

lemma mem_ramified_of_mem_ramifiedSourceForms {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    φ.val ∈ ramified (D.formRepAtN 0) := by sorry

lemma conjEmbedGL_mem_supportedOn (j : ℕ) (a : GL (D.X j) (LocProd D.nonInducedPlaces)) :
    D.conjEmbedGL j a ∈ supportedOn (D.X j) D.nonInducedPlaces := by sorry

lemma conjEmbedGL_mem_levelX {j : ℕ} {a : GL (D.X j) (LocProd D.nonInducedPlaces)}
    (ha : a ∈ mirabolic) : D.conjEmbedGL j a ∈ D.levelX j := by sorry

lemma upOperator_mem_sourceForm {φ : D.FormX 0} (hφ : φ ∈ D.SourceForm) :
    upOperator (D.formRepAtN 0) φ ∈ D.SourceForm := by sorry

abbrev upIntegralForms : Submodule embValRing (D.FormX 0) :=
  (integralFormsAt D.SourceForm (D.diagPointN 0)).comap
    ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)).restrictScalars embValRing)

end New.Data

end PlacesAtLevel

end
