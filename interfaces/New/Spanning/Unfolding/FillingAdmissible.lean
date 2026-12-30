import Lib.General.Groups.IndexOfProduct
import New.Spanning.Unfolding.FrameMass
import New.Spanning.Unfolding.PoincareSeries
import New.Spanning.Unfolding.ReducedGroups
import New.UpperBound.Seesaw.EdgePairEvaluation
import New.UpperBound.Size.ShortColumns

noncomputable section

namespace New.Data

open Matrix Shape Unitary Units

variable {P : Parameters} (D : Data P)

lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by sorry

lemma inclXFin_zero_mem_stdLevel_iff {a : Gf D.E (D.X 0)} :
    (D.gradingY 0).inclXFin a ∈ stdLevel D.E (D.Y 0) ↔
      a.val ∈ congruenceGL (Ô D.E ∙ D.piNIdele.val) Sum.inr := by sorry

lemma comap_inclXFin_zero_chosenLevel :
    (D.chosenLevel (n := D.Y 0)).comap (D.gradingY 0).inclXFin = D.levelX 0 := by sorry

def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  LinearEquiv.ofBijective (D.centralRep (D.latticeScale 0))
    (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.sourceFormCoords

abbrev goodProjTranslate (s : D.chosenGL) :
    ↥(D.principalForms (D.spaceY 0)) →ₗ[ℂ]
      LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) :=
  (Nat.card D.chosenGL : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s

end New.Data

section DegreeBounds

open Nat Finset Real

namespace New.Data

variable {P : Parameters} (D : Data P)

lemma card_besselSystem_le_add_pow (v : D.Φ) :
    Fintype.card (D.filling.besselSystem v).Index ≤ (D.k + D.a) ^ D.k := by sorry

lemma card_besselSystem_le_pow (v : D.Φ) :
    (Fintype.card (D.filling.besselSystem v).Index : ℝ) ≤ D.b ^ (2 * D.k) := by sorry

lemma card_besselCoord_le_pow :
    (Fintype.card D.filling.BesselCoord : ℝ) ≤ D.b ^ (2 * D.k * D.f) := by sorry

lemma card_besselCoord_mul_factorial_le :
    (Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f : ℝ) ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by sorry

lemma targetParameter_sub_mem_Icc (v : D.Φ) {i l : ℕ} (hil : i < l) :
    (D.targetParameter v i - D.targetParameter v l : ℝ) ∈ Set.Icc 1
      ↑(D.liftWeight (l + 2 - D.k) v) := by sorry

lemma filling_besselDegree_eq_exp_sum :
    D.filling.besselDegree = exp (∑ v : D.Φ, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) := by sorry

lemma log_filling_besselDegree_mem_Icc :
    Real.log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, Real.log l ! ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by sorry

end New.Data

end DegreeBounds

namespace New.Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField

variable {P : Parameters} (D : Data P)

lemma relIndex_latticeStabilizer :
    (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) =
      (D.N ^ D.k - 1 : ℝ) ^ D.f := by sorry

lemma card_classes_eq_card_mul_pow_mul_mass :
    (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by sorry

lemma prod_frameMass_mul_div_eq :
    ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
        (D.filling.besselSystem v).deg =
      (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree := by sorry

lemma prod_unitSphereMass_mul_div_eq :
    ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
        Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) =
      (D.N ^ D.k) ^ D.f * ((∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree) := by sorry

lemma filling_mainSecondMoment_eq :
    D.filling.mainSecondMoment =
      (Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k *
        Fintype.card D.filling.BesselCoord) ^ 2 / (D.filling.besselDegree * mass D.E D.r) := by sorry

lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 := by sorry

theorem card_sq_mul_mass_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) ^ 2 * mass D.E D.k *
        ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
          Fintype.card (D.filling.besselSystem v).Index ^ 2 /
            (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by sorry

theorem card_mul_card_classes_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by sorry

theorem card_mul_prod_frameMass_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment ∧
    Nat.card (D.filling.reducedImage besselH) ^ 2 * mass D.E D.k *
        ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
          Fintype.card (D.filling.besselSystem v).Index ^ 2 /
            (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by sorry

seal Finset.univ in

lemma scaledSiegelConst_le : D.filling.scaledSiegelConst ≤
    (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * D.filling.besselDegree * D.shape.openCellConst ^
      D.f /
      volÔ D.E ^ D.shape.n * (D.filling.unipotentCovolume * D.filling.frameScaleProd /
        Fintype.card D.filling.BesselCoord) ^ 2 := by sorry

lemma filling_reduction_surjective : Function.Surjective D.filling.reduction := by sorry

lemma mainSecondMoment_div_identitySecondMoment_eq :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment =
      Fintype.card D.filling.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
        (D.filling.besselDegree * mass D.E D.r * D.filling.unipotentOrder) := by sorry

lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le :
    |log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by sorry

theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by sorry

lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by sorry

lemma pow_div_le_pow_sub_one : (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k - 1 := by sorry

instance : D.filling.IsAdmissible := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Data

end
