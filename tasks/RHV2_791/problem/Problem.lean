import New.Determinant.Chain.NormOfChain
import New.Reduction.Lattices.TwistedLattice

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

lemma levelOf_lastResidueLevel_le_chosenLevel (ϑ : D.TameChar) :
    levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ) ≤ D.chosenLevel := by sorry

lemma classAut_lastResidueLevel_eq_bot (ϑ : D.TameChar) (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)) g = ⊥ := by sorry

variable (D) in

def targetLattice : TwistedLattice D.targetForms D.MFoldTwist where
  Space (ϑ : D.MFoldTwist) := (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
    (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m)
  lift := D.Θ
  IsAllowed (l : ℕ) (ϑ : D.MFoldTwist) := l.Coprime ϑ.normQ
  lattice (_ : D.MFoldTwist) (ι : PrimePadicIso) := integralForms ι.place
  norm_inner_le_one {ϑ} ι _ φ hφ φ' hφ' := by

    have hφ_conj : φ ∈ integralForms ⟨ι.place.ιₚ.comp (starRingEnd ℂ)⟩ := hφ
    have h_card (g : Gf D.E (D.Y D.m)) : Nat.card (classAut stdRatPoints
        (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)) g) ∣ 1 := by
      rw [classAut_lastResidueLevel_eq_bot, Subgroup.card_bot]
    have h_bound : ‖ι.place.ιₚ ((1 : ℕ) • inner ℂ φ φ')‖ ≤ 1 :=
      norm_nsmul_inner_le_one φ φ' ι.place h_card hφ_conj hφ'
    rwa [one_nsmul, ι.norm_place] at h_bound
  Coord := ValueIndex (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  coord := valueCoord
  gramMatrix := valueMetric (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  posDef_gramMatrix := posDef_valueMetric
  inner_eq := inner_eq_valueCoord (classAut_lastResidueLevel_eq_bot _)

lemma mem_integralVectors_targetLattice {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ → D.Θ ϑ y ∈ integralForms ι.place := by sorry

lemma normSqAt_targetLattice (y : D.targetForms) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ := by sorry

lemma volume_targetLattice (ϑ : D.MFoldTwist) : D.targetLattice.volume ϑ = D.chainDeterminant ϑ := by sorry

lemma injective_lift_targetLattice (ϑ : D.MFoldTwist) :
    Function.Injective (D.targetLattice.lift ϑ) := by sorry

end New.Data

end
