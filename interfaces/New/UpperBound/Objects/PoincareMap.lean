import New.UpperBound.Seesaw.EdgePairEvaluation

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

section Riesz
variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

lemma bijective_flip_innerₛₗ : Function.Bijective (innerₛₗ ℂ (E := F)).flip := by sorry

def rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) : M →ₗ[ℂ] F :=
  (LinearEquiv.ofBijective (innerₛₗ ℂ).flip bijective_flip_innerₛₗ).symm.toLinearMap ∘ₗ B

lemma inner_rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (x : M) (y : F) :
    inner ℂ y (rieszMap B x) = B x y := by sorry

end Riesz

namespace Space
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {e : GInf E s → ℂ}

lemma Form.add_apply (y z : V.Form e) (x : G E s) : (y + z) x = y x + z x := by sorry

lemma Form.smul_apply (c : ℂ) (y : V.Form e) (x : G E s) : (c • y) x = c * y x := by sorry

def Form.levelTrace (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)] (z : V.Form e) :
    V.Form e :=
  ∑ q : K ⧸ J.subgroupOf K, V.formRep e q.out z

lemma Form.levelTrace_apply (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)]
    (z : V.Form e) (x : G E s) :
    z.levelTrace J K x = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (q.out : Gf E n))) := by sorry

lemma Form.hasLevel_levelTrace {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {z : V.Form e} (hz : HasLevel z J) :
    HasLevel (z.levelTrace J K) K := by sorry

lemma Form.integral_levelTrace_mul {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {e' : GInf E s → ℂ} (z : V.Form e) {y : V.Form e'}
    (hy : HasLevel y K) :
    ∫ x : G E s, z.levelTrace J K x * y x ∂V.quotMeasure =
      J.relIndex K * ∫ x : G E s, z x * y x ∂V.quotMeasure := by sorry

end Space

namespace Grading
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.1 * x)) Y.besselMeasure := by sorry

end Grading

namespace Data
variable {P : Parameters} (D : Data P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)

lemma isEquivariant_sourceFn (φ : D.SourceForm) :
    (D.gradingY 0).IsEquivariant ((D.gradingY 0).sourceFn t φ.1) := by sorry

def besselPeriod : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) →ₗ⋆[ℂ] ℂ :=
  have h_int (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) : Integrable
      (fun r : (D.gradingY 0).besselGroup ↦
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1))))
      (D.gradingY 0).besselMeasure :=
    (D.isEquivariant_sourceFn t φ).integrable_mul y.1.2.toIsAutomorphic.conj (g, 1)
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) ↦
      ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure)
    (fun φ ψ y ↦ by
      simp [Grading.sourceFn_add, add_mul, integral_add (h_int φ y) (h_int ψ y)])
    (fun c φ y ↦ by simp [Grading.sourceFn_smul, mul_assoc, integral_const_mul])
    (fun φ y y' ↦ by
      simp [Space.Form.add_apply, mul_add, integral_add (h_int φ y) (h_int φ y')])
    (fun c φ y ↦ by
      simp [Space.Form.smul_apply, mul_left_comm _ (conj c), integral_const_mul])

lemma besselPeriod_apply (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    D.besselPeriod g t φ y =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure := by sorry

def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  rieszMap (D.besselPeriod g t)

theorem inner_poincareAt (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    inner ℂ y (D.poincareAt g t φ) =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure := by sorry

theorem poincareAt_smul (c : ℂ) : D.poincareAt g (c • t) = c • D.poincareAt g t := by sorry

theorem integral_mul_poincareAt (g : GInf D.E (D.signsY 0))
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure =
      ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
        ∫ r : (D.gradingY 0).besselGroup,
          (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
          ∂(D.gradingY 0).besselMeasure := by sorry

end Data

end New

end
