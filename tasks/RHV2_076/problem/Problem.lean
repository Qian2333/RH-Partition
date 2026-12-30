import Lib.General.Groups.BesselGroups
import Lib.General.Measure.IntegralOperators

noncomputable section

open MeasureTheory Finset Function Matrix ComplexOrder

namespace New

def dampedPower (k : ℕ) (r : ℝ) : ℝ := r ^ k * min 1 r ^ 6

def headWeight (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i,
    let δ : ℂ := ∏ a ∈ range (l + 1), (p a : ℂ)
    if ‖δ‖ ≤ R then max 1 ‖δ‖⁻¹ ^ K else 0

lemma headWeight_nonneg (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : 0 ≤ headWeight R K i p := by sorry

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U] [Fintype τ]

structure SieveSystem (u : C → U) (ι : U → C) (n : ℕ) (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (ψ : C → ℂ)
    (En : ℝ) (Λ : ℕ → (ℕ → U) → ℝ) (β : C → ℝ) : Prop where

  psi_zero : ψ 0 = 1

  integrable_and_integral_update (i : ℕ) (p q : ℕ → U) (ξ : C) :
      i ≤ n →
      let f (c : C) : ℂ := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
      Integrable f ∧
      (ξ = 0 → ∫ c : C, f c = J i p q) ∧
      (IsUnit ξ → ‖∫ c : C, f c‖ ≤ β ξ * (Λ i p * Λ i q))

  posSemidef {κ : Type} [Fintype κ] (a : κ → ℕ → U) (t : U) :
      (∀ i : κ, a i n = t) → (Matrix.of fun i j : κ ↦ J (n + 1) (a i) (a j)).PosSemidef

  continuous : Continuous (J (n + 1)).uncurry

  norm_bot_le (p q : ℕ → U) : ‖J 0 p q‖ ≤ En

  norm_le_of_isUnit_sub (i : ℕ) (p q : ℕ → U) :
      i < n →
      let ξ : C := ι (p i) - ι (q i)
      IsUnit ξ → ‖J (i + 1) p q‖ ≤ β ξ * (Λ (i + 1) p * Λ (i + 1) q)

variable {u : C → U} {ι : U → C} {n : ℕ} {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {ψ : C → ℂ} {B₀ : ℝ}
  {Λ : ℕ → (ℕ → U) → ℝ} {β : C → ℝ}

lemma norm_prod_mul_le_prod_mul {f : τ → ℂ} {g : τ → ℝ} {a : ℂ} {b : ℝ}
    (hf : ∀ v : τ, ‖f v‖ ≤ g v) (ha : ‖a‖ ≤ b) : ‖(∏ v : τ, f v) * a‖ ≤ (∏ v : τ, g v) * b := by sorry

lemma posSemidef_prod_mul {σ κ : Type} [Fintype κ] {A : σ → κ → κ → ℂ} {B : κ → κ → ℂ}
    (hA : ∀ v : σ, (Matrix.of (A v)).PosSemidef) (hB : (Matrix.of B).PosSemidef) (s : Finset σ) :
    (Matrix.of fun i j : κ ↦ (∏ v ∈ s, A v i j) * B i j).PosSemidef := by sorry

def headAt (v : τ) (p : ℕ → (τ → ℂˣ) × U) : ℕ → ℂˣ := (fun y : (τ → ℂˣ) × U ↦ y.1 v) ∘ p

lemma SieveSystem.integrable_mul_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) (ξ : C) :
    Integrable fun c : C ↦ ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c)) := by sorry

lemma SieveSystem.integrable_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) : Integrable fun c : C ↦ J (i + 1) (update p i (u c)) (update q i (u c)) := by sorry

lemma SieveSystem.integral_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) : ∫ c : C, J (i + 1) (update p i (u c)) (update q i (u c)) = J i p q := by sorry

lemma SieveSystem.norm_integral_mul_update_le (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (p q : ℕ → U) {ξ : C} (hξ : IsUnit ξ) :
    ‖∫ c : C, ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))‖ ≤
      β ξ * (Λ i p * Λ i q) := by sorry

lemma SieveSystem.pi (K : SieveSystem u ι n J ψ B₀ Λ β) [SFinite (volume : Measure C)] {ι' : ℂˣ → ℂ}
    {Λ' : ℕ → (ℕ → ℂˣ) → ℝ} {J' : τ → ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ} {B₀' : τ → ℝ} {γ : τ → ℂ → ℝ}
    (h_factor : ∀ v : τ, SieveSystem unitOrOne ι' n (J' v) wave (B₀' v) Λ' (γ v)) :
    SieveSystem (Prod.map (fun x : τ → ℂ ↦ unitOrOne ∘ x) u)
      (Prod.map (fun y : τ → ℂˣ ↦ ι' ∘ y) ι) n
      (fun (i : ℕ) (p q : ℕ → (τ → ℂˣ) × U) ↦
        (∏ v : τ, J' v i (headAt v p) (headAt v q)) * J i (Prod.snd ∘ p) (Prod.snd ∘ q))
      (fun x : (τ → ℂ) × C ↦ (∏ v : τ, wave (x.1 v)) * ψ x.2)
      ((∏ v : τ, B₀' v) * B₀)
      (fun (i : ℕ) (p : ℕ → (τ → ℂˣ) × U) ↦ (∏ v : τ, Λ' i (headAt v p)) * Λ i (Prod.snd ∘ p))
      fun x : (τ → ℂ) × C ↦ (∏ v : τ, γ v (x.1 v)) * β x.2 := by sorry

lemma SieveSystem.integrable_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) :
    Integrable fun c : C ↦
      ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c)) := by sorry

lemma SieveSystem.integral_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) :
    ∫ c : C, ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c)) =
      ∑ p : τ, ∑ q : τ, J i (a p) (a q) := by sorry

lemma SieveSystem.norm_integral_mul_sum_update_le (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (a : τ → ℕ → U) {ξ : C} (hξ : IsUnit ξ) :
    ‖∫ c : C, ψ (ξ * c) *
        ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c))‖ ≤
      β ξ * (∑ p : τ, Λ i (a p)) ^ 2 := by sorry

lemma SieveSystem.integrable_and_integral_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (heads : τ → ℕ → U) :
    let F (c : C) : ℂ :=
      ∑ p : τ, ∑ q : τ, J (i + 1) (update (heads p) i (u c)) (update (heads q) i (u c))
    Integrable F ∧
    ∫ c : C, F c = ∑ p : τ, ∑ q : τ, J i (heads p) (heads q) ∧
    ∀ ξ : C, IsUnit ξ → ‖∫ c : C, ψ (ξ * c) * F c‖ ≤ β ξ * (∑ p : τ, Λ i (heads p)) ^ 2 := by sorry

lemma SieveSystem.sum_nonneg (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) {t : U} (h_common : ∀ p : τ, a p i = t) :
    0 ≤ ∑ p : τ, ∑ q : τ, J (i + 1) (a p) (a q) := by sorry

variable [TopologicalSpace C] [FirstCountableTopology C]

lemma SieveSystem.lowerSemicontinuousAt_sum (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (b : C → τ → ℕ → U) {c : C → U} (h_common : ∀ (y : C) (p : τ), b y p i = c y)
    {x : C} (h_cont : ∀ p : τ, ContinuousAt (fun y : C ↦ b y p) x) :
    LowerSemicontinuousAt
      (fun y : C ↦ ENNReal.ofReal (RCLike.re (∑ p : τ, ∑ q : τ, J (i + 1) (b y p) (b y q)))) x := by sorry

lemma SieveSystem.sum_nonneg_and_lowerSemicontinuousAt (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (heads : C → τ → ℕ → U) {entry : C → U}
    (h_common : ∀ (x : C) (p : τ), heads x p i = entry x) :
    let F (x : C) : ℂ := ∑ p : τ, ∑ q : τ, J (i + 1) (heads x p) (heads x q)
    (∀ x : C, 0 ≤ F x) ∧
    ∀ x : C,
      (∀ p : τ, ContinuousAt (fun y : C ↦ heads y p) x) →
      LowerSemicontinuousAt (fun y : C ↦ ENNReal.ofReal (RCLike.re (F y))) x := by sorry

end New

end
