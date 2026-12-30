import Lib.Base

namespace New

section SignedCount

open Finset Matrix MeasureTheory Measure Equiv Fintype Set Bornology Tuple LinearMap Fin Perm List

variable {k m : ℕ}

section StepMap

variable {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ)

@[simps!]
def permStep (σ : T → Equiv.Perm (Fin k)) : Module.End ℝ (Fin k × T → ℝ) :=
  LinearMap.pi fun x : Fin k × T ↦
    (if v x.2 then (1 : ℝ) else -1) • (P • .proj (x.1, x.2 + 1) - .proj (σ x.2 x.1, x.2))

def degreeSlab (k : ℕ) (D : T → ℝ) : Set (Fin k × T → ℝ) :=
  {β : Fin k × T → ℝ | 0 ≤ β ∧ ∀ j : T, ∑ b : Fin k, β (b, j) ∈ Set.Icc (D j - 1) (D j)}

def pieriCone : Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    ∀ (j : T) (b b' : Fin k), b.val + 1 = b' →
      permStep v P 1 ν ((if v j then b' else b), j) ≤ ν (b, j) - ν (b', j)}

def positiveStepSet (D : T → ℝ) (σ τ : T → Perm (Fin k)) (Y : Set (Fin k × T → ℝ)) :
    Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    (∀ j : T, ∑ b : Fin k, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)) ∧
      (∀ (j : T) (b : Fin k), 0 < permStep v P σ (ν ∘ prodCongrLeft τ) (b, j)) ∧
        permStep v P σ (ν ∘ prodCongrLeft τ) ∈ Y}

lemma det_interlacing_indicator {x y : Fin k → ℝ} (hx : Antitone x) (hy : Antitone y) :
    det (of fun b c : Fin k ↦ if y c < x b then (1 : ℝ) else 0) =
      if (∀ b : Fin k, y b < x b) ∧ ∀ b c : Fin k, b.val + 1 = c.val → x c ≤ y b then 1 else 0 := by sorry

omit [Add T] [One T] in

lemma isBounded_degreeSlab [Fintype T] (D : T → ℝ) : IsBounded (degreeSlab k D) := by sorry

omit [Add T] [One T] in

lemma isBounded_inter_degreeSlab [Fintype T] (D : T → ℝ) (Y : Set (Fin k × T → ℝ)) :
    IsBounded (Y ∩ degreeSlab k D) := by sorry

end StepMap

noncomputable def detOneSubPerm (q : ℝ) (τ : Perm (Fin k)) : ℝ :=
  (1 - q⁻¹ • funLeft ℝ ℝ τ : Module.End ℝ (Fin k → ℝ)).det

variable (P : ℝ)

lemma det_one_sub_comp_comm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (B : (κ → ℝ) →ₗ[ℝ] ι → ℝ) :
    (1 - A ∘ₗ B).det = (1 - B ∘ₗ A).det := by sorry

lemma det_permStep_ne_zero (v : Fin (m + 1) → Bool) (hP : 1 < P)
    (σ : Fin (m + 1) → Equiv.Perm (Fin k)) :
    (permStep v P σ).det ≠ 0 := by sorry

lemma exists_det_permStep_eq (v : Fin (m + 1) → Bool) (hP : 1 < P) :
    ∃ c : ℝ, ∀ σ : Fin (m + 1) → Equiv.Perm (Fin k),
      (permStep v P σ).det = c * detOneSubPerm (P ^ (m + 1)) (ofFn σ).prod := by sorry

lemma volume_positiveStepSet (v : Fin (m + 1) → Bool) (hP : 1 < P) (D : Fin (m + 1) → ℝ)
    (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
    volume (positiveStepSet v P D σ τ Y) =
      ENNReal.ofReal |(permStep v P σ).det|⁻¹ * volume (Y ∩ degreeSlab k D) := by sorry

open Classical in

lemma sum_sign_indicator_pos_eq_indicator_pieriCone (v : Fin (m + 1) → Bool) (hP : 0 ≤ P)
    {ν : Fin k × Fin (m + 1) → ℝ} {τ : Fin (m + 1) → Perm (Fin k)}
    (h_anti : ∀ j : Fin (m + 1), Antitone fun b : Fin k ↦ ν (τ j b, j)) :
    ∑ σ : Fin (m + 1) → Perm (Fin k),
        (if ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) then
          (sign (ofFn σ).prod : ℝ) else 0) =
      if (∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P 1 (ν ∘ prodCongrLeft τ) (b, j)) ∧
        ν ∘ prodCongrLeft τ ∈ pieriCone v P then 1 else 0 := by sorry

lemma sum_indicator_positiveStepSet {v : Fin (m + 1) → Bool} (hP : 0 ≤ P) (D : Fin (m + 1) → ℝ)
    {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P)
    (ν : Fin k × Fin (m + 1) → ℝ) :
    ∑ τ : Fin (m + 1) → Perm (Fin k), (positiveStepSet v P D 1 τ Ω).indicator (fun _ ↦ (1 : ℝ)) ν =
      ∑ σ : Fin (m + 1) → Perm (Fin k),
        (positiveStepSet v P D σ 1 univ).indicator (fun _ ↦ (sign (ofFn σ).prod : ℝ)) ν := by sorry

lemma sum_comp_prod_ofFn (f : Perm (Fin k) → ℝ) :
    ∑ σ : Fin (m + 1) → Perm (Fin k), f (ofFn σ).prod =
      k.factorial ^ m * ∑ τ : Perm (Fin k), f τ := by sorry

lemma volume_real_inter_degreeSlab_eq_signed_sum {v : Fin (m + 1) → Bool} (hP : 1 < P)
    (D : Fin (m + 1) → ℝ) {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    volume.real (Ω ∩ degreeSlab k D) =
      |detOneSubPerm (P ^ (m + 1)) (1 : Perm (Fin k))| / k.factorial *
        (∑ τ : Perm (Fin k), τ.sign / |detOneSubPerm (P ^ (m + 1)) τ|) *
          volume.real (degreeSlab k D) := by sorry

end SignedCount

section InterlacingCone

open Finset Matrix MeasureTheory Equiv LinearMap ENNReal

lemma volume_real_degreeSlab_one_pos (k : ℕ) : 0 < volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by sorry

lemma volume_real_pieriCone_inter_degreeSlab_one (k : ℕ) {q : ℝ} (hq : 1 < q) :
    volume.real (pieriCone ⊤ q ∩ degreeSlab k (1 : Fin 1 → ℝ)) =
      (∏ b : Fin k, (q ^ (b.val + 1) - 1) / (q - 1))⁻¹ *
        volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by sorry

theorem prod_mul_volume_real_inter_degreeSlab {k N : ℕ} [NeZero N] {v : ZMod N → Bool} {P : ℝ}
    (hP : 1 < P) (D : ZMod N → ℝ) {Ω : Set (Fin k × ZMod N → ℝ)}
    (hΩ : ∀ ν : Fin k × ZMod N → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    (∏ l : Fin k, ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1)) * volume.real (Ω ∩ degreeSlab k D) =
      volume.real (degreeSlab k D) := by sorry

end InterlacingCone

end New
