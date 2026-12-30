import Lib.DiscreteSeries.Bruhat.ComplexPlace
import New.UpperBound.Divisibility.ChainValuation
import New.UpperBound.Objects.PoincareMap
import New.UpperBound.Seesaw.Cut
import New.UpperBound.Seesaw.GoodDatum

noncomputable section

section TopStage

open New Seesaw Space Fintype Matrix Grading MeasureTheory

namespace New.Data
variable {P : Parameters} {D : Data P} {M : ℕ}

noncomputable def restrictToFormY (hM : D.m = M) : D.FormX M →ₗ[ℂ] D.FormY M := by
  subst hM
  exact (toAlgForm _ D.isHCParam_paramY).symm.toLinearMap ∘ₗ D.restrictToY

lemma lowerChain_eq_of_lowerChainUpTo_eq (hM : D.m = M) {ϑ : D.TameChar}
    {f : D.principalForms (D.spaceY 0)}
    {ψ : D.FormX M} (h_lift : lowerChainUpTo ϑ M f = restrictToFormY hM ψ) :
    lowerChain ϑ f = restrictToYOfEq hM ψ := by sorry

lemma exists_integral_eq_mul_inner_restrictToFormY (hM : D.m = M)
    (t : (WeylIndex (D.X M) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ C : ℂ, ∀ (x : D.FormY M) {ψ : D.FormX M} {F : New.G D.E (D.signsY M) → ℂ}
      (_hF : ∀ k : New.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
        algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm
          (k, 1))),
      ∫ g : New.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
        C * inner ℂ x (restrictToFormY hM ψ) := by sorry

end New.Data

end TopStage

section SeesawTheorem

open MeasureTheory Function Finset MulAction
namespace New.Data
open Seesaw Space TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

abbrev ConjFormY (D : Data P) (j : ℕ) : Type :=
  (D.spaceY j).Form (star (typeKernel (D.paramY j) (D.signsY j)))

def transposedLiftY (ϑ : D.TameChar) (j : ℕ) : D.ConjFormY (j + 1) →ₗ[ℂ] D.ConjFormY j :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j).swap
    (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
    (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j)

lemma transposedLiftY_apply (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1))
    (g : New.G D.E (D.signsY j)) :
    transposedLiftY ϑ j z g = stdLevelIndex (levelY ϑ j) *
      ∫ h : New.G D.E (D.signsY (j + 1)),
        θ ((D.spaceY j).hom (D.spaceY (j + 1)))
          (twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) (g, h) (datumY ϑ j)) * z h
        ∂(D.spaceY (j + 1)).quotMeasure := by sorry

lemma integral_mul_liftY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1))
    (f : D.FormY j) :
    ∫ h : New.G D.E (D.signsY (j + 1)), z h * liftY ϑ j f h ∂(D.spaceY (j + 1)).quotMeasure =
      ∫ g : New.G D.E (D.signsY j), transposedLiftY ϑ j z g * f g ∂(D.spaceY j).quotMeasure := by sorry

lemma twistedPairWeil_datumY_of_mem_levelY (ϑ : D.TameChar) {j : ℕ} {u : Gf D.E (D.Y j)}
    (hu : u ∈ levelY ϑ j) :
    twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1) (datumY ϑ j) =
      datumY ϑ j := by sorry

lemma hasLevel_transposedLiftY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1)) :
    HasLevel (transposedLiftY ϑ j z) (levelY ϑ j) := by sorry

lemma isRapid_conjFormY {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1)) :
    (D.spaceY (j + 1)).IsRapid z := by sorry

def unfoldedPeriod (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i))
    (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} {s : ℕ} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY (k + 1)) D.N X s) (z : D.ConjFormY (k + 1)) : ℂ :=
  ∫ h : New.G D.E (D.signsY (k + 1)),
    (unfoldStage ϑ t φ ξ y k hk Y * z.val) h ∂Y.ratBessel.quotMeasure

lemma integrable_unfoldStage_mul (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i))
    {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] (Y : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1)))
    (z : D.ConjFormY (k + 1)) :
    Integrable (unfoldStage ϑ t φ ξ y k hk Y * z.val) Y.ratBessel.quotMeasure := by sorry

lemma integral_unfoldStageOn_mul_transposedLiftY (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i))
    {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1))) (z : D.ConjFormY (k + 1)) :
    ∫ r : (gradingY k hk).besselGroup,
      unfoldStageOn ϑ t φ ξ y k hk r * transposedLiftY ϑ k z (r.val * (ξ k, y k))
        ∂(D.gradingY k hk).besselMeasure =
      stdLevelIndex (levelY ϑ k) * unfoldedPeriod ϑ t φ ξ y k hk Y z := by sorry

lemma sum_quotient_chosenLevel_eq_sum_cutPoints (ϑ : D.TameChar)
    [Fintype (D.chosenLevel ⧸ (levelY ϑ 0).subgroupOf D.chosenLevel)] {f : Gf D.E (D.Y 0) → ℂ}
    (hf : ∀ x : Gf D.E (D.Y 0), ∀ u ∈ levelY ϑ 0, f (x * u) = f x) :
    ∑ q : D.chosenLevel ⧸ (levelY ϑ 0).subgroupOf D.chosenLevel, f q.out =
      ∑ c ∈ cutPoints ϑ 0 (2 * D.ϱ + 1).zero_le, f c.out := by sorry

lemma integral_mul_liftY_poincareAt (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (φ : D.SourceForm) (g : GInf D.E (D.signsY 0)) {X : Type} [Fintype X] [DecidableEq X]
    (Y : Grading (D.spaceY 1) D.N X (2 * D.ϱ)) (z : D.ConjFormY 1) :
    ∫ h : New.G D.E (D.signsY 1),
      z h * liftY ϑ 0 (D.poincareAt g t φ).val h ∂(D.spaceY 1).quotMeasure =
      stdLevelIndex (D.chosenLevel (n := D.Y 0)) * ∑ c ∈ cutPoints ϑ 0 (2 * D.ϱ + 1).zero_le,
        unfoldedPeriod ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 (2 * D.ϱ + 1).zero_le Y z := by sorry

lemma exists_integral_mul_lowerChainUpTo_eq_cutSum
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] {s : ℕ} (Y : Grading (D.spaceY (k + 1)) D.N X s)
    (hs : s = 2 * D.ϱ + 1 - (k + 1)) (a : (∀ i : ℕ, GInf D.E (D.signsY i)) → ℂ) :
    ∃ c : ℂ, ∀ (ϑ : D.TameChar) (φ : D.ramifiedSourceForms) (z : D.ConjFormY (k + 1))
      (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℂ)
      (_h_period : ∀ (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i)),
        y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
          unfoldedPeriod ϑ t φ ξ y k hk Y z = a ξ * S fun i : ℕ ↦ y i),
      ∫ h : New.G D.E (D.signsY (k + 1)),
        z h * lowerChainUpTo ϑ (k + 1) (D.poincareAt g t φ) h ∂(D.spaceY (k + 1)).quotMeasure =
        c * cutSum ϑ (k + 1) (Nat.succ_le_succ hk) S := by sorry

def evaluatedTensor (ϑ : D.TameChar) (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    D.ChainTensor :=
  pure (evaluatedDatum ϑ fun i ↦ (c i).out) (D.ϱ + 1)

lemma evaluatedTensor_mk (ϑ : D.TameChar) (y : ∀ i : ℕ, Gf D.E (D.Y i)) :
    (evaluatedTensor ϑ fun i : ℕ ↦ y i) = pure (evaluatedDatum ϑ y) (D.ϱ + 1) := by sorry

def seesawDatum (ϑ : D.TameChar) : D.ChainTensor :=
  cutSum ϑ (2 * D.ϱ + 2) le_rfl (evaluatedTensor ϑ)

lemma isInvariant_seesawDatum (ϑ : D.TameChar) : (seesawDatum ϑ).IsInvariant ϑ := by sorry

lemma exists_lowerChainUpTo_poincareAt_eq (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) :
    ∃ c₀ : ℂ, ∀ (ϑ : D.TameChar) (φ : D.ramifiedSourceForms),
      lowerChainUpTo ϑ (2 * D.ϱ + 2) (D.poincareAt g t φ) =
        c₀ • restrictToFormY D.m_eq_two_mul_varrho_add_two (chainOfTensor ϑ φ (seesawDatum ϑ)) := by sorry

lemma exists_isAdmissibleCombination_seesawDatum (D : Data P) :
    ∃ C : ℂ, ∀ ϑ : D.TameChar,
      IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • D.gluedVacuum x)
        (admissibleTranslations ϑ.normQ)
        ϑ.normQ (D.residueMatrixCount ^ (2 * D.m)) (ϑ.Q = ∅) (D.residueMatrixCount ^ (2 * D.ϱ + 2))
        (seesawDatum ϑ) := by sorry

end Unfolding

theorem seesaw_identity {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0)) :
    ∃ c : ℂˣ, ∀ ϑ : D.Twist, ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      ∀ φ : D.ramifiedSourceForms,
        lowerChain ϑ (D.poincareAt g t φ) = (c : ℂ) • compositeLift ϑ Ψ φ := by sorry

end New.Data

end SeesawTheorem

end
