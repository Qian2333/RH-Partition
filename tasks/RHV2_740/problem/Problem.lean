import New.OneLift.HeckeValues.CharacterLiftNorm
import New.OneLift.TestedForms
import New.Reduction.Lattices.Heights

namespace New.Data

section LValueRatio

variable {P : Parameters} {D : Data P}

lemma Twist.toAutChar_one : (1 : D.Twist).toAutChar = 1 := by sorry

lemma Twist.Q_one : (1 : D.Twist).Q = ∅ := by sorry

lemma MFoldTwist.toTwist_one : (1 : D.MFoldTwist).toTwist = 1 := by sorry

lemma toAutChar_one_and_toTwist_one_and_Q_one :
    ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).toTwist = 1) ∧
      (1 : D.Twist).Q = ∅ := by sorry

noncomputable def CriticalPair.ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ := 1) : ℂ :=
  (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z‖ /
    ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ)

end LValueRatio

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

abbrev RankOneIndex (z : ℕ) : Type := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

noncomputable abbrev goodLift (ϑ : D.TameChar) (j : ℕ) :
    D.goodForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  D.singleLift ϑ j ∘ₗ (D.goodForms (D.spaceW j)).subtype

def CriticalPair.IsRamified {D : Data P} (p : D.CriticalPair) : Prop :=
  ∀ w : FinPlace D.E, p.tamePart w ≠ 1 ↔ D.IsChosen w

structure CriticalPair.IsMainPair {D : Data P} (p : D.CriticalPair) (j : ℕ) : Prop where

  hasLiftRank : p.HasLiftRank (RankOneIndex p.z)

  z_mem : p.z ∈ Ioc D.m D.r

  j_mem : j ∈ D.LiftIndex

  tamePart_eq : p.tamePart = D.chiMLocal ^ (j : ℤ)

  negWeight_le (v : D.Φ) : p.negWeight v ≤ D.liftWeight j v

  le_negWeight (v : D.Φ) : D.liftWeight j v + D.r ≤ p.negWeight v + D.t

lemma CriticalPair.IsMainPair.isRamified {D : Data P} {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) :
    p.IsRamified := by sorry

noncomputable abbrev denominatorBudget : ℝ := D.errorUnit / (D.m * D.k)

open scoped Classical in

def ClearsProjection {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    Real.exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y →
        (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto y) : (D.descentPair ϑ j).FormV) ∈
          LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

structure HasDenominatorsLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop where

  clearsProjection : D.ClearsProjection ι ϑ j β

  mainPair (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ)
    (hΞ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ)
      ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ'))‖ ≤ Real.exp β

structure IsDenominatorBound (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where

  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget

  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

structure IsNegligible (C : ℕ) (e : ℕ → ℝ) : Prop where

  nonneg (ℓ : ℕ) : 0 ≤ e ℓ

  sum_mul_log_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, e ℓ * Real.log ℓ ≤ D.x ^ C

structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) : Prop where

  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ

  height_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe (D.x₁) fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹

structure IsRegularFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where

  exists_denominator_bound (j : D.LiftIndex) : ∃ γ : ℕ → ℝ, D.IsDenominatorBound θ j γ

end FitTwists

end New.Data
