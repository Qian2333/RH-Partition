import New.Determinant.AuxiliaryForms.DeepLevelVanishing
import New.Determinant.AuxiliaryForms.GridFirstColumns
import New.Determinant.Chain.ChainNorms

namespace New.Data

section DescentOnto

open Space Submodule MeasureTheory Modulus

variable {P : Parameters} (D : Data P)

lemma gridChar_detFin_eq_one (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) (n' : Type) [Fintype n']
    {n : Type} [Fintype n] [DecidableEq n] (s : n → ℤˣ) {u : stdLevel D.E n}
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (gridChar ϑ (!z) i n').val (detFin s u.val) = 1 := by sorry

lemma pairWeil_gridChar_modDatum_eq_self (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    {u : stdLevel D.E (D.GridIndex z 0 i)} (hu : (triangleModulus z ϑ).reductionGL u = 1)
    {u' : stdLevel D.E (D.GridIndex z 0 (i + 1))} (hu' : (triangleModulus z ϑ).reductionGL u' = 1)
    (Ψ : Matrix (D.GridIndex z 0 (i + 1)) (D.GridIndex z 0 i) (triangleModulus z ϑ).ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model
      (Fock.realHeisenberg
        (realSigns D.E (homSigns (D.gridSigns z 0 0 i) (D.gridSigns z 0 0 (i + 1)))))) :
    pairWeil (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1))
        (gridChar ϑ (!z) i (D.GridIndex z 0 i)) (gridChar ϑ (!z) i (D.GridIndex z 0 (i + 1)))
        ((1, u.val), 1, u'.val)
        (modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v) =
      modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v := by sorry

lemma formRep_transposedChain_eq_self (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ} (hi_lt : i < D.m)
    (φ : D.GridForm z 0 D.m) (u : stdLevel D.E (D.GridIndex z 0 i))
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (transposedChain ϑ z i φ) =
      transposedChain ϑ z i φ := by sorry

lemma triangleRep_weightedChain_eq_self (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ} (hi_ne : i ≠ 0)
    (hi_le : i ≤ D.m) (y : D.TriangleForm z 0 0) (u : stdLevel D.E (D.GridIndex z 0 i))
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    D.triangleRep z 0 i u.val (Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i
      y) =
      Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i y := by sorry

lemma integral_transposedChain_mul_weightedChain (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ}
    (hi_le : i ≤ D.m) (y : D.TriangleForm z 0 0) (φ : D.GridForm z 0 D.m) :
    ∫ g : New.G D.E (D.gridSigns z 0 0 i),
        transposedChain ϑ z i φ g *
          Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i y g
        ∂(D.gridSpace 0 z 0 i).quotMeasure =
      ∫ g : New.G D.E (D.gridSigns z 0 0 0), transposedChain ϑ z 0 φ g * y g
        ∂(D.gridSpace 0 z 0 0).quotMeasure := by sorry

lemma eq_zero_of_weightedChain_triangleLift_eq_zero {y : D.triangleBase true}
    (hy : Exchange.weightedChain (D.triangleGLCard true) (D.triangleLift true) 1 0 D.m y = 0) :
    y = 0 := by sorry

lemma map_transposedChain_le_gridLevelForms :
    (D.gridLevelForms D.m).map (D.transposedChain 1 true 0) ≤ D.gridLevelForms 0 := by sorry

lemma gridLevelForms_eq_map_transposedChain :
    D.gridLevelForms 0 = (D.gridLevelForms D.m).map (D.transposedChain 1 true 0) := by sorry

end DescentOnto

section FirstPath

open MeasureTheory Function Exchange Space Submodule

variable {P : Parameters} (D : Data P)

lemma exists_forall_diagonalPeriodForm_ne_zero :
    ∃ g₀ : GInf D.E (D.gridSigns true 0 0 0), ∀ y ∈ D.principalForms (D.spaceY 0), y ≠ 0 →
      ∃ φ ∈ D.gridLevelForms D.m,
        diagonalPeriodForm 1 zero_le g₀ (conjForm D.gridKernel_zero_true_eq_star y)
          (D.transposedChain 1 true 0 φ) ≠ 0 := by sorry

variable {D} in

def IsFlatRestriction (g : GInf D.E (D.gridSigns true 0 0 0))
    (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) : Prop :=
  ∀ (φ : D.gridLevelForms D.m) (ϑ : D.MFoldTwist),
    ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
      (levelY ϑ 0),
    (D.spaceY 0).petersson y (r φ) =
      diagonalPeriodForm ϑ zero_le g (conjForm D.gridKernel_zero_true_eq_star y)
        (D.transposedChain 1 true 0 φ)

lemma exists_isFlatRestriction (g : GInf D.E (D.gridSigns true 0 0 0)) :
    ∃ r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0), IsFlatRestriction g r := by sorry

lemma exists_isFlatRestriction_range_eq_top :
    ∃ (g : GInf D.E (D.gridSigns true 0 0 0))
      (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
      IsFlatRestriction g r ∧ r.range = ⊤ := by sorry

variable {D} in

lemma IsFlatRestriction.integral_lowerChainUpTo {g : GInf D.E (D.gridSigns true 0 0 0)}
    {r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)} (hr : IsFlatRestriction g r)
    (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m) :
    ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
        (D.transposedChain 1 true 0 φ) := by sorry

lemma exists_isPathDatum_integral_eq :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ α : ℂ, ∀ (g : GInf D.E (D.gridSigns true 0 0 0))
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)), IsFlatRestriction g r →
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by sorry

lemma exists_isPathDatum_first :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ (g : GInf D.E (D.gridSigns true 0 0 0)) (α : ℂ)
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by sorry

end FirstPath

end New.Data
