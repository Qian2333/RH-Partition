import New.Determinant.AuxiliaryForms.PathData
import New.Determinant.Chain.Moduli
import New.OneLift.ComparisonOperator.GluedLattices
import New.UpperBound.Seesaw.LevelIdeles

noncomputable section

namespace New.Data

section GridStart

open Function Matrix Fintype Finset Exchange Rows Ideal Quotient Space Gf LevelPlaces

variable {P : Parameters}

lemma finMean_isUnit_indicator {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype R]
    [DecidablePred fun x : Matrix n n R ↦ IsUnit x] [Fintype (GL n R)] :
    finMean (fun x : Matrix n n R ↦ if IsUnit x then (1 : ℂ) else 0) =
      card (GL n R) / card R ^ card n ^ 2 := by sorry

lemma disjoint_edges_column {D : Data P} {b : ℕ} (hb : b ≤ D.m) :
    Disjoint ((GridPath.column hb).edges false) ((GridPath.column hb).edges true) := by sorry

instance (D : Data P) (ϑ : D.MFoldTwist) : IsLocalHom (reduceToTriangle ϑ false) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "ϑ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_triangleGLCard_eq_mul_levelIndex (D : Data P) (j : ℕ) :
    ∃ C : ℂ, ∀ ϑ : D.MFoldTwist, D.triangleGLCard false ϑ j = C * levelIndex ϑ false 0 j := by sorry

lemma diagonalPeriodForm_formRep (D : Data P) (ϑ : D.MFoldTwist) {j : ℕ} {hj : j ≤ D.m}
    {g : GInf D.E (D.gridSigns true 0 j j)} (u : Gf D.E (D.GridIndex false j j))
    (y : D.GridForm false j j) (φ : D.GridForm true j j) :
    diagonalPeriodForm ϑ hj g
        ((D.gridSpace 0 false j j).formRep (D.gridKernel false j j true) u y)
        ((D.gridSpace 0 true j j).formRep (D.gridKernel true j j true)
          (U.block (D.gridDiagEquiv j) (u, 1)) φ) =
      diagonalPeriodForm ϑ hj g y φ := by sorry

lemma formRep_block_one_eq_self (D : Data P) (φ : D.gridLevelForms 0)
    {u : Gf D.E (D.GridIndex false 0 0)}
    (hu : u ∈ principalLevel (D.GridIndex false 0 0) D.gridLevelGen) :
    (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true)
      (U.block (D.gridDiagEquiv 0) (u, 1)) φ.val = φ.val := by sorry

lemma gridKernel_zero_true_eq_star (D : Data P) :
    D.gridKernel false 0 0 true = star (D.gridKernel false 0 0 false) := by sorry

lemma exists_petersson_eq_diagonalPeriodForm (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    ∃ periodRepr : D.gridLevelForms 0 →ₗ[ℂ]
        levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)) D.chosenLevel,
      ∀ (φ : D.gridLevelForms 0) (ϑ : D.MFoldTwist),
        ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
          (levelOf (D.levelPlaces ϑ).placeAt ⊥),
        (D.gridSpace 0 false 0 0).petersson y (periodRepr φ) =
          diagonalPeriodForm ϑ zero_le g (conjForm D.gridKernel_zero_true_eq_star y) φ := by sorry

lemma formRep_formMap_column_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    {z : Bool} {b : ℕ} (hb : b ≤ D.m)
    (hg_end : g (z, 0, D.m) = 1) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m)
    (k : stdLevel D.E (D.NodeIndex (z, 0, b))) (hk : g (z, 0, b) = (gridModulus ϑ).reductionGL k)
    (hk_end : b = D.m → k = 1) :
    (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.val
        ((GridPath.column hb).formMap (tupleAction g S) z F) =
      edgeCharProd g ((GridPath.column hb).edges z) • (GridPath.column hb).formMap S z F := by sorry

lemma diagonalPeriodForm_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg_end : ∀ z : Bool, g (z, 0, D.m) = 1)
    (hg_diag : g (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (g (false, 0, 0)))
    (gInf : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
    (φ : D.GridForm true 0 D.m) (S : EdgeTuple ϑ) :
    diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) false y')
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) true φ) =
      edgeCharProd g (TwoGridPath.first D.m).edges * diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap S false y')
        ((GridPath.column D.m.zero_le).formMap S true φ) := by sorry

end GridStart

section GridFirstColumns

open Function Matrix Fintype Finset Exchange Rows Subgroup MulAction Equiv

variable {P : Parameters} {D : Data P}

lemma sum_tuplesOn_union {ϑ : D.MFoldTwist} {w w' : Finset (GridNode × GridNode)}
    (hw : Disjoint w w') (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (w ∪ w'), F S =
      ∑ S ∈ tuplesOn ϑ w, ∑ S' ∈ tuplesOn ϑ w', F (w.piecewise S S') := by sorry

lemma edges_column {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    (GridPath.column hb).edges z = (Ico b D.m).image (columnEdge z 0) := by sorry

lemma mem_edges_first {e : GridNode × GridNode} :
    e ∈ (TwoGridPath.first D.m).edges ↔ ∃ z : Bool, ∃ i < D.m, columnEdge z 0 i = e := by sorry

def edgePointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ)
    (y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing) :
    ℂ :=
  pointDatum (triangleModulus z ϑ).ResidueRing (y.map (reduceToTriangle ϑ z))

def columnPointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ) (S : EdgeTuple ϑ) : ℂ :=
  ∏ i ∈ Ico b D.m, edgePointDatum z i (S (columnEdge z 0 i))

def firstPointDatum {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) : ℂ :=
  columnPointDatum false 0 S * columnPointDatum true 0 S

lemma columnPointDatum_congr {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} {S S' : EdgeTuple ϑ}
    (hS : ∀ i ∈ Ico b D.m, S (columnEdge z 0 i) = S' (columnEdge z 0 i)) :
    columnPointDatum z b S = columnPointDatum z b S' := by sorry

lemma isSumOfRootsOfUnity_firstPointDatum {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity 1 (firstPointDatum S) := by sorry

lemma hasLeftInv_of_edgePointDatum_ne_zero {ϑ : D.MFoldTwist} {b : ℕ}
    {y : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing} (hy : edgePointDatum false b y ≠ 0) : HasLeftInv y := by sorry

lemma pointTransposedLift_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} :
    pointTransposedLift ϑ z b = (triangleGLCard z ϑ b : ℂ) •
      ∑ y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing,
        edgePointDatum z b y • transposedMove (ϑ := ϑ) y := by sorry

lemma transposedChain_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    transposedChain ϑ z b = (∏ i ∈ Ico b D.m, (triangleGLCard z ϑ i : ℂ)) •
      ∑ S ∈ tuplesOn ϑ ((GridPath.column hb).edges z),
        columnPointDatum z b S • (GridPath.column hb).formMap S z := by sorry

lemma transposedChain_one_true_eq_transposedChain {b : ℕ} (ϑ : D.MFoldTwist) (hb : b ≤ D.m) :
    D.transposedChain 1 true b = transposedChain ϑ true b := by sorry

lemma pairing_transposedChain_eq_sum {ϑ : D.MFoldTwist}
    (B : D.GridForm false 0 0 →ₗ[ℂ] D.GridForm true 0 0 →ₗ[ℂ] ℂ)
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    B (transposedChain ϑ false 0 y') (D.transposedChain 1 true 0 φ) =
      (∏ i ∈ range D.m, (triangleGLCard false ϑ i : ℂ) * triangleGLCard true ϑ i) *
        ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPointDatum S *
          B ((GridPath.column D.m.zero_le).formMap S false y')
            ((GridPath.column D.m.zero_le).formMap S true φ) := by sorry

seal Finset.univ in

lemma map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel {ϑ : D.MFoldTwist} {z : Bool} {b i : ℕ}
    {k : GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing}
    (hk : k ∈ nodeLevel ϑ (z, 0, i)) :
    k.map (reduceToTriangle ϑ z) = 1 ∧ edgeChar ϑ (columnEdge z 0 b) k.val.det = 1 := by sorry

lemma firstPointDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg : ∀ z : Bool, ∀ i ≤ D.m, g (z, 0, i) ∈ nodeLevel ϑ (z, 0, i)) (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPointDatum (tupleAction g S) =
      firstPointDatum S := by sorry

instance fintypeQuotientNodeLevel {ϑ : D.MFoldTwist} (z : Bool) (a b : ℕ) :
    Fintype (GL (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (z, a, b)) :=
  .ofFinite _

abbrev LevelCosets (ϑ : D.MFoldTwist) : Type :=
  ∀ p : Bool × Fin D.m,
    GL (D.NodeIndex (p.1, 0, p.2)) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (p.1, 0, p.2)

def LevelCosets.out {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ
  | (z, 0, i) => if h : i < D.m then (x (z, ⟨i, h⟩)).out else 1
  | _ => 1

def LevelCosets.family {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ :=
  update x.out (true, 0, 0) (blockInlGL (D.gridDiagEquiv 0) (x.out (false, 0, 0)))

def firstPathDatum (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) : ℂ :=
  ∑ x : LevelCosets ϑ, edgeCharProd x.family (TwoGridPath.first D.m).edges *
    firstPointDatum (tupleAction x.family S)

lemma firstPathDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPathDatum ϑ (tupleAction g S) =
      firstPathDatum ϑ S := by sorry

lemma card_levelCosets_le {ϑ : D.MFoldTwist} :
    card (LevelCosets ϑ) ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) := by sorry

lemma isPathDatum_firstPathDatum (ϑ : D.MFoldTwist) :
    IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges
      (firstPathDatum ϑ) := by sorry

lemma sum_firstPathDatum_mul {ϑ : D.MFoldTwist} (gInf : GInf D.E (D.gridSigns true 0 0 0))
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    let periodAt (S : EdgeTuple ϑ) : ℂ := diagonalPeriodForm ϑ zero_le gInf
      ((GridPath.column D.m.zero_le).formMap S false y')
      ((GridPath.column D.m.zero_le).formMap S true φ)
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPathDatum ϑ S * periodAt S =
      card (LevelCosets ϑ) * ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges,
        firstPointDatum S * periodAt S := by sorry

lemma card_levelCosets_eq (ϑ : D.MFoldTwist) : (card (LevelCosets ϑ) : ℂ) =
    ∏ i ∈ range D.m, levelIndex ϑ false 0 i * triangleGLCard true ϑ i := by sorry

lemma exists_diagonalPeriodForm_transposedChain_eq :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (g : GInf D.E (D.gridSigns true 0 0 0))
      (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m),
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
          (D.transposedChain 1 true 0 φ) =
        C * gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) := by sorry

lemma exists_isPathDatum_diagonalPeriodForm_eq :
    ∃ (C : ℂ) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ), ∀ ϑ : D.MFoldTwist,
      IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ) ∧
      ∀ (g : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
        (φ : D.GridForm true 0 D.m),
        diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
            (D.transposedChain 1 true 0 φ) =
          C * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by sorry

end GridFirstColumns

end New.Data

end
