import New.Determinant.AuxiliaryForms.PathData
import New.Determinant.Chain.Moduli
import New.Determinant.Exchange.OneSquare

noncomputable section

namespace New.Data

section GridMove

open Matrix Fintype Function Finset Exchange

variable {P : Parameters}

structure Corner (D : Data P) (B T : Type) where

  low : GridNode

  lowExt : GridNode

  fst : GridNode

  snd : GridNode

  high : GridNode

  highExt : GridNode

  sndEquiv : B ≃ D.NodeIndex snd

  lowEquiv : D.NodeIndex low ⊕ T ≃ D.NodeIndex lowExt

  highEquiv : D.NodeIndex high ⊕ T ≃ D.NodeIndex highExt

namespace Corner

section Definitions

variable {D : Data P} {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
  (c : D.Corner B T) {ϑ : D.MFoldTwist}

abbrev oldEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.lowExt, c.snd) (insert (c.low, c.fst) w)

abbrev newEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.snd, c.highExt) (insert (c.fst, c.high) w)

def char (ϑ : D.MFoldTwist) : MulChar (gridModulus ϑ).ResidueRing ℂ :=
  (edgeChar ϑ (c.low, c.fst) * edgeChar ϑ (c.lowExt, c.snd))⁻¹

structure IsTurn (ϑ : D.MFoldTwist) (w : Finset (GridNode × GridNode)) : Prop where

  fst_ne_snd : c.fst ≠ c.snd

  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt

  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]

  vertical : IsVerticalEdge c.low c.fst ∧ ¬IsVerticalEdge c.fst c.high ∨
    IsVerticalEdge c.lowExt c.snd ∧ ¬IsVerticalEdge c.snd c.highExt

  edgeChar_fst : edgeChar ϑ (c.fst, c.high) = edgeChar ϑ (c.lowExt, c.snd)

  edgeChar_snd : edgeChar ϑ (c.snd, c.highExt) = edgeChar ϑ (c.low, c.fst)

  apply_highExt (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g) :
    g c.highExt = blockInlGL c.highEquiv (g c.high)

  exists_eq_low (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g)
      (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) :
    ∃ g' : NodeFamily ϑ, IsAdmissibleFamily g' ∧ g' c.low = k ∧
      g' c.lowExt = blockInlGL c.lowEquiv k ∧ ∀ q : GridNode, q ≠ c.low → q ≠ c.lowExt → g' q = g q

variable (S : EdgeTuple ϑ)

def oldMatrix : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing :=
  fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁

def oldColumn : Matrix B T (gridModulus ϑ).ResidueRing :=
  ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂

def newMatrix : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  fromCols (S (c.fst, c.high)) ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁

def newRow : Matrix T B (gridModulus ϑ).ResidueRing :=
  ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂

def oldTuple (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v : Matrix B T (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
    ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm)

def newTuple (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
    ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm)

def columnFourier (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ)
    (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) : ℂ :=
  ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, ψ (v' * v).trace * Ψ' (c.oldTuple S y v)

def turned (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ) (S : EdgeTuple ϑ) : ℂ :=
  matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S)

abbrev sndGL (g : NodeFamily ϑ) : GL B (gridModulus ϑ).ResidueRing :=
  reindexGL c.sndEquiv.symm (g c.snd)

abbrev sumGL (g : NodeFamily ϑ) : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  blockGL (g c.fst, c.sndGL g)

end Definitions

variable {D : Data P} {B T : Type} [Fintype T] [DecidableEq T]
  {c : D.Corner B T} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)} {N : ℕ}
  {Ψ' : EdgeTuple ϑ → ℂ}

section Tuples

variable {S : EdgeTuple ϑ}
  (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
  (v : Matrix B T (gridModulus ϑ).ResidueRing)
  (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
  (v' : Matrix T B (gridModulus ϑ).ResidueRing)

omit [Fintype T] [DecidableEq T] in
lemma oldColumn_oldTuple : c.oldColumn (c.oldTuple S y v) = v := by sorry

omit [Fintype T] [DecidableEq T] in
lemma newRow_newTuple : c.newRow (c.newTuple S x v') = v' := by sorry

namespace IsTurn

lemma low_notMem (hc : c.IsTurn ϑ w) : (c.low, c.fst) ∉ w := by sorry

lemma lowExt_notMem (hc : c.IsTurn ϑ w) : (c.lowExt, c.snd) ∉ w := by sorry

lemma high_notMem (hc : c.IsTurn ϑ w) : (c.fst, c.high) ∉ w := by sorry

lemma highExt_notMem (hc : c.IsTurn ϑ w) : (c.snd, c.highExt) ∉ w := by sorry

lemma oldTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.oldTuple S y v e = S e := by sorry

lemma newTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.newTuple S x v' e = S e := by sorry

lemma oldTuple_low (hc : c.IsTurn ϑ w) : c.oldTuple S y v (c.low, c.fst) = y.toRows₁ := by sorry

lemma newTuple_fst (hc : c.IsTurn ϑ w) : c.newTuple S x v' (c.fst, c.high) = x.toCols₁ := by sorry

lemma oldMatrix_oldTuple (hc : c.IsTurn ϑ w) : c.oldMatrix (c.oldTuple S y v) = y := by sorry

lemma newMatrix_newTuple (hc : c.IsTurn ϑ w) : c.newMatrix (c.newTuple S x v') = x := by sorry

end IsTurn

end Tuples

variable [Fintype B] [DecidableEq B]

namespace IsTurn

lemma sum_tuplesOn_oldEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing,
        ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, F (c.oldTuple S y v) := by sorry

lemma sum_tuplesOn_newEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.newEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
        ∑ x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
          F (c.newTuple S x v') := by sorry

section Turned

variable {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}

lemma columnFourier_congr {S S' : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ') (h_eq : ∀ e ∈ w, S e = S' e) :
    c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' := by sorry

lemma columnFourier_tupleAction (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) (S : EdgeTuple ϑ) :
    c.char ϑ k.val.det * edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
      edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w *
      c.columnFourier ψ Ψ' (tupleAction g S) (v' * (c.sndGL g).val)
        ((c.sumGL g)⁻¹.val * y * k.val) =
    c.columnFourier ψ Ψ' S v' y := by sorry

lemma hasLeftInv_of_columnFourier_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (h_ne : c.columnFourier ψ Ψ' S v' y ≠ 0) :
    (IsVerticalEdge c.low c.fst → HasLeftInv y.toRows₁) ∧
    (IsVerticalEdge c.lowExt c.snd → HasLeftInv y.toRows₂) ∧
    ∀ e ∈ w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by sorry

lemma newRow_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) : c.newRow (tupleAction g S) = c.newRow S * (c.sndGL g).val := by sorry

lemma newMatrix_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    c.newMatrix (tupleAction g S) = (g c.high)⁻¹.val * (c.newMatrix S * (c.sumGL g).val) := by sorry

lemma areMatched_columnFourier (hc : c.IsTurn ϑ w) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    AreMatched ⊤ ε (c.char ϑ) (matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S v'))
      (c.columnFourier ψ Ψ' S v') := by sorry

lemma turned_tupleAction (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g) (S : EdgeTuple ϑ) :
    edgeCharProd g (c.newEdges w) * c.turned ε ψ Ψ' (tupleAction g S) = c.turned ε ψ Ψ' S := by sorry

lemma exists_turned_eq {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∃ γ : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
      c.newMatrix S = invLastRows ε γ ∧
      c.turned ε ψ Ψ' S =
        c.char ϑ γ.val.det * c.columnFourier ψ Ψ' S (c.newRow S) (firstCols ε γ) := by sorry

lemma hasLeftInv_of_turned_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∀ e ∈ c.newEdges w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by sorry

lemma isSumOfRootsOfUnity_turned (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity (card (Matrix B T (gridModulus ϑ).ResidueRing) * N)
      (c.turned ε ψ Ψ' S) := by sorry

end Turned

theorem exists_isPathDatum (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) :
    ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (card (Matrix B T (gridModulus ϑ).ResidueRing) * N) (c.newEdges w) Ψ ∧
      ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ ε (c.char ϑ)
          (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
            Ψ (c.newTuple S x v'))
          (c.columnFourier ψ Ψ' S v') := by sorry

lemma sum_eq_of_squareLaw (hc : c.IsTurn ϑ w) {Ψ : EdgeTuple ϑ → ℂ}
    {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}
    {ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B}
    (h_match : ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ ε (c.char ϑ)
        (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
          Ψ (c.newTuple S x v'))
        (c.columnFourier ψ Ψ' S v'))
    {J : Type} {C : ℂ}
    {L : J → Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing → ℂ}
    {L' : J → Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing → ℂ}
    (h_law : ∀ i : J, SquareLaw (c.char ϑ) ε C (L i) (L' i))
    {f : EdgeTuple ϑ → Matrix T B (gridModulus ϑ).ResidueRing → J} (hf : DependsOn f w) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), Ψ' S *
        ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
          ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) =
      C * ∑ S ∈ tuplesOn ϑ (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S) := by sorry

end IsTurn

end Corner

end GridMove

section GridSquare

open Fintype Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

variable (D) in

noncomputable def turnRatio (i j : ℕ) (ϑ : D.MFoldTwist) : ℝ :=
  D.lRatioProd (D.untwistedLiftChar (i + 1) * D.untwistedLiftChar (j + 1)) D.t (ϑ.pow (j + 1))

noncomputable def squarePair (ha : a < D.m) (hb : b < D.m) : D.CriticalPair where
  character := D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)
  negWeight := D.liftWeight (b + 1) + D.liftWeight (a + 1)
  tamePart := D.chiMLocal ^ (a + 1 + (b + 1) : ℤ)
  z := D.t
  hasWeight := by

    simpa [← zpow_add] using! (D.untwistedLiftChar_hasWeight a.succ).mul
      (D.untwistedLiftChar_hasWeight b.succ)
  tamePart_eq_one := by simp_all
  z_mem := by grind
  le_negWeight := by grind [Pi.add_apply]
  negWeight_le v := by
    simp only [Pi.add_apply]
    grind [liftWeight_le_two_mul_b]

lemma isRamified_squarePair (ha : a < D.m) (hb : b < D.m) : (squarePair ha hb).IsRamified := by sorry

lemma isRamifiedRatio_turnRatio {i j : ℕ} (hi : i < D.m) (hj : j < D.m) :
    D.IsRamifiedRatio (D.turnRatio i j) := by sorry

lemma isRamifiedRatio_turnRatio_of_mem (s : ℕ × ℕ)
    (hs : s ∈ Finset.range D.m ×ˢ Finset.range D.m) : D.IsRamifiedRatio (D.turnRatio s.1 s.2) := by sorry

lemma card_gridIndex_square (z : Bool) (a b : ℕ) :
    card (D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1)) =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by sorry

lemma charOfTamePart_gridModulus_mul {ϑ : D.MFoldTwist}
    (ψ ψ' : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ) :
    (gridModulus ϑ).charOfTamePart (ψ * ψ') =
      (gridModulus ϑ).charOfTamePart ψ * (gridModulus ϑ).charOfTamePart ψ' := by sorry

lemma edgeChar_columnEdge_mul_rowEdge (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist) :
    edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b) =
      (gridModulus ϑ).charOfTamePart ((squarePair ha hb).tamePart * ϑ.tamePart ^
        ((if z then a else b) + 1)) := by sorry

lemma gridChar_mul_gridChar_eq_rankTwist (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {p q : Type} [Fintype p] [Fintype q]
    (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
    gridChar ϑ z a p * gridChar ϑ (!z) b q =
      rankTwist ((squarePair ha hb).character * ϑ.toAutChar ^ ((if z then a else b) + 1))
        (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by sorry

lemma card_gridIndex_square_le (z : Bool) (ha : a < D.m) (hb : b < D.m)
    (τ : NumberField.InfinitePlace D.E) :
    (card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) : ℤ) ≤
      2 * ((squarePair ha hb).negWeight τ : ℤ) +
        2 * (negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) : ℤ) := by sorry

lemma exists_squareLaw_grid_hasAbsUpToNormPower (z : Bool) (ha : a < D.m) (hb : b < D.m) :
    ∃ (κ : ℂ) (σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
        D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (c : D.MFoldTwist → ℂˣ),
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (ϑ : D.MFoldTwist) (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw (edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b))⁻¹ σ (κ / c ϑ)

          (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
              (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
            l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))

          (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
              (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
            l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) := by sorry

end GridSquare

section RowLadder

open Fintype Finset Matrix Function Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

def TransfersPeriods (Γ' Γ : TwoGridPath D.m) (k : D.MFoldTwist → ℕ) (c : D.MFoldTwist → ℂˣ) :
    Prop :=
  ∀ (N : D.MFoldTwist → ℕ) (Ψ' : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ),
    (∀ ϑ : D.MFoldTwist, IsPathDatum (N ϑ) Γ'.edges (Ψ' ϑ)) →
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (k ϑ * N ϑ) Γ.edges (Ψ ϑ)) ∧
      ∀ Ξ : D.PeriodTriple → ℂ, IsProportional Γ Ψ Ξ →
        IsProportional Γ' Ψ' fun x : D.PeriodTriple ↦ Ξ x / c x.1

lemma TransfersPeriods.refl (Γ : TwoGridPath D.m) : TransfersPeriods Γ Γ 1 1 := by sorry

lemma TransfersPeriods.mono {Γ' Γ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c : D.MFoldTwist → ℂˣ} (h_transfer : TransfersPeriods Γ' Γ k c) (hk : k ≤ k') :
    TransfersPeriods Γ' Γ k' c := by sorry

lemma TransfersPeriods.trans {Γ₁ Γ₂ Γ₃ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c c' : D.MFoldTwist → ℂˣ} (h₁₂ : TransfersPeriods Γ₁ Γ₂ k c)
    (h₂₃ : TransfersPeriods Γ₂ Γ₃ k' c') :
    TransfersPeriods Γ₁ Γ₃ (k * k') (c * c') := by sorry

variable (D) in

abbrev innerCorner (z : Bool) (a b : ℕ) : D.Corner (D.GridIndex z (a + 1) b) Empty where
  low := (z, a, b)
  lowExt := (z, a, b)
  fst := (z, a, b + 1)
  snd := (z, a + 1, b)
  high := (z, a + 1, b + 1)
  highExt := (z, a + 1, b + 1)
  sndEquiv := .refl _
  lowEquiv := .sumEmpty _ Empty
  highEquiv := .sumEmpty _ Empty

lemma isTurn_innerCorner {z : Bool} (hab : a < b) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {w : Finset (GridNode × GridNode)}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (D.innerCorner z a b).IsTurn ϑ w := by sorry

lemma edges_eq_oldEdges_innerCorner {z : Bool} (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    Γ'.edges = (D.innerCorner z a b).oldEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by sorry

lemma edges_update_eq_newEdges_innerCorner (z : Bool) (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex) :
    (⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ : TwoGridPath D.m).edges =
      (D.innerCorner z a b).newEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by sorry

lemma sum_formMap_eq_of_squareLaw {z : Bool} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)}
    (h_turn : (D.innerCorner z a b).IsTurn ϑ w) {k : ℕ} {q : GridPath 0 D.m a (b + 1)}
    {r : GridPath (a + 1) b k k} (hq : q.edges z ⊆ w) (hr : r.edges z ⊆ w)
    {σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
      D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b} {Ψ Ψ' : EdgeTuple ϑ → ℂ} {C : ℂ}
    (h_match : ∀ (S : EdgeTuple ϑ)
      (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ σ ((D.innerCorner z a b).char ϑ)
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          Ψ ((D.innerCorner z a b).newTuple S x v'))
        ((D.innerCorner z a b).columnFourier 1 Ψ' S v'))
    (h_law : ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
      SquareLaw ((D.innerCorner z a b).char ϑ) σ C
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
        (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
            (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
          l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))))
    (F : D.GridForm z 0 D.m) {l : EdgeTuple ϑ → D.GridForm z k k →ₗ[ℂ] ℂ} (hl : DependsOn l w) :
    ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).oldEdges w),
        Ψ' S * l S ((q.down.right.append r).formMap S z F) =
      C * ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).newEdges w),
        Ψ S * l S ((q.right.down.append r).formMap S z F) := by sorry

lemma exists_transfersPeriods_off_diagonal (z : Bool) (hab : a < b) (hb : b < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (Γ' : TwoGridPath D.m) (q : GridPath 0 D.m a (b + 1))
        (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex),
        Γ'.half z = q.down.right.append r →
        TransfersPeriods Γ' ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ 1 c := by sorry

end RowLadder

end New.Data

end
