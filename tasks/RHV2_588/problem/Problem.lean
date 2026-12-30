import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.SiegelWeil.NeighbourLattices

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

lemma finMultiplier_mul_mul_of_mem_stdLevel {k k' : Gf E n} (hk : k ∈ stdLevel E n)
    (hk' : k' ∈ stdLevel E n) (g : Gf E n) : finMultiplier (k * g * k') = finMultiplier g := by sorry

lemma finMultiplier_mul_of_forall_atPlace_eq_one_or {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    finMultiplier (g * g') = finMultiplier g * finMultiplier g' := by sorry

def vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) : ℂ :=
  (b.val (detFin 1 g) * finMultiplier g ^ M)⁻¹

def cosetRep (γ : Gf E n ⧸ localLevel n A) : supportedOn n A :=
  ⟨componentOn n A γ.out, componentOn_mem_supportedOn⟩

omit [WeilData E] in
lemma mk_cosetRep (q : Gf E n ⧸ localLevel n A) :
    ((cosetRep q).val : Gf E n ⧸ localLevel n A) = q := by sorry

omit [WeilData E] in
lemma isOpen_coe_localLevel (A : Set (FinPlace E)) : IsOpen (localLevel n A : Set (Gf E n)) := by sorry

omit [WeilData E] in
lemma countable_quotient_localLevel (A : Set (FinPlace E)) :
    Countable (Gf E n ⧸ localLevel n A) := by sorry

def IsUnramifiedOn (b : AutChar E) (n : Type) [Fintype n] [DecidableEq n]
    (A : Set (FinPlace E)) : Prop :=
  ∀ k ∈ stdLevel E n ⊓ supportedOn n A, b.val (detFin 1 k) = 1

omit [WeilData E] in

lemma _root_.New.AutChar.HasWeight.isUnramifiedOn {γ : InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (hb : b.HasWeight γ ψ)
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) : IsUnramifiedOn b n A := by sorry

lemma vacuumCoeff_mul_mul_of_mem (hb : IsUnramifiedOn b n A) (M : ℕ) {k k' : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) (hk' : k' ∈ stdLevel E n ⊓ supportedOn n A)
    (g : Gf E n) :
    vacuumCoeff M b (k * g * k') = vacuumCoeff M b g := by sorry

lemma vacuumCoeff_eq_one_of_mem (hb : IsUnramifiedOn b n A) (M : ℕ) {k : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) : vacuumCoeff M b k = 1 := by sorry

lemma vacuumCoeff_mul_of_atPlace (M : ℕ) (b : AutChar E) {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    vacuumCoeff M b (g * g') = vacuumCoeff M b g * vacuumCoeff M b g' := by sorry

def rallisSeries (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ) (g : G E s) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val * y (g * (1, (cosetRep q).val))

omit [WeilData E] in

lemma mk_eq_mk_iff_of_supportedOn {u u' : Gf E n} (hu : u ∈ supportedOn n A)
    (hu' : u' ∈ supportedOn n A) :
    (u : Gf E n ⧸ localLevel n A) = u' ↔ u⁻¹ * u' ∈ stdLevel E n ⊓ supportedOn n A := by sorry

omit [WeilData E] in

lemma inv_mul_cosetRep_mem {u : Gf E n} (hu : u ∈ supportedOn n A) :
    u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val ∈ stdLevel E n ⊓ supportedOn n A := by sorry

lemma vacuumCoeff_mul_apply_cosetRep (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {u : Gf E n} (hu : u ∈ supportedOn n A)
    (g : G E s) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val *
        y (g * (1, (cosetRep (u : Gf E n ⧸ localLevel n A)).val)) =
      vacuumCoeff M b u * y (g * (1, u)) := by sorry

lemma norm_vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) :
    ‖vacuumCoeff M b g‖ = ‖finMultiplier g‖⁻¹ ^ M := by sorry

lemma finMultiplier_cosetRep_mk {u : Gf E n} (hu : u ∈ supportedOn n A) :
    finMultiplier (cosetRep (u : Gf E n ⧸ localLevel n A)).val = finMultiplier u := by sorry

lemma norm_vacuumCoeff_cosetRep_one (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) :
    ‖vacuumCoeff M b (cosetRep ((1 : Gf E n) : Gf E n ⧸ localLevel n A)).val‖ = 1 := by sorry

open scoped ENNReal in

lemma _root_.New.tsum_ite_lt_succ_le_of_walk {X Step : Type*} {f : X → ℝ≥0∞}
    {c : Step → ℝ≥0∞} {height : X → ℕ} {step : Step → X → X} {x₀ : X}
    (h_inj : ∀ σ : Step, Function.Injective (step σ))
    (h_step : ∀ x : X, x ≠ x₀ →
      ∃ σ : Step, height (step σ x) < height x ∧ f x ≤ c σ * f (step σ x))
    (N : ℕ) :
    (∑' x : X, if height x < N + 1 then f x else 0) ≤
      f x₀ + (∑' σ : Step, c σ) * ∑' x : X, if height x < N then f x else 0 := by sorry

open scoped ENNReal in

lemma _root_.New.tsum_le_of_walk {X Step : Type*} {f : X → ℝ≥0∞} {c : Step → ℝ≥0∞}
    {height : X → ℕ} {step : Step → X → X} {x₀ : X} {B : ℝ≥0∞}
    (h_inj : ∀ σ : Step, Function.Injective (step σ))
    (h_step : ∀ x : X, x ≠ x₀ →
      ∃ σ : Step, height (step σ x) < height x ∧ f x ≤ c σ * f (step σ x))
    (hB : f x₀ + (∑' σ : Step, c σ) * B ≤ B) :
    ∑' x : X, f x ≤ B := by sorry

section Union

variable {A₁ A₂ : Set (FinPlace E)}

omit [WeilData E] in

lemma supportedOn_le_trivialOn_right (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₁ ≤ trivialOn n A₂ := by sorry

omit [WeilData E] in

lemma supportedOn_le_trivialOn_left (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₂ ≤ trivialOn n A₁ := by sorry

omit [WeilData E] in

lemma mk_mul_eq_mk_iff (h_disj : Disjoint A₁.conjClosure A₂) {u₁ u₂ : Gf E n}
    (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) (g : Gf E n) :
    ((u₁ * u₂ : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) = g ↔
      (u₁ : Gf E n ⧸ localLevel n A₁) = g ∧ (u₂ : Gf E n ⧸ localLevel n A₂) = g := by sorry

omit [WeilData E] in

lemma bijective_mk_cosetRep_mul (h_disj : Disjoint A₁.conjClosure A₂) :
    Function.Bijective fun p : (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ↦
      (((cosetRep p.1).val * (cosetRep p.2).val : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) := by sorry

lemma vacuumCoeff_mul_of_disjoint (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    {u₁ u₂ : Gf E n} (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) :
    vacuumCoeff M b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂ := by sorry

seal Finset.sum in

lemma summable_norm_vacuumCoeff_union (h_disj : Disjoint A₁.conjClosure A₂) {M : ℕ}
    (h₁ : Summable fun q : Gf E n ⧸ localLevel n A₁ ↦ ‖vacuumCoeff M b (cosetRep q).val‖)
    (h₂ : Summable fun q : Gf E n ⧸ localLevel n A₂ ↦ ‖vacuumCoeff M b (cosetRep q).val‖) :
    Summable fun q : Gf E n ⧸ localLevel n (A₁ ∪ A₂) ↦ ‖vacuumCoeff M b (cosetRep q).val‖ := by sorry

end Union

omit [CMType E] [WeilData E] in

lemma _root_.New.FinPlace.four_le_q [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    (w : FinPlace E) : 4 ≤ w.q := by sorry

omit [WeilData E] in
variable (n) in

abbrev NeighbourStep (w : FinPlace E) : Type :=
  Projectivization (ResField w) (n → ResField w) × neighbourResidues w

omit [WeilData E] in
variable (n) in

def stepWeight (M : ℕ) (w : FinPlace E) : ℝ := Nat.card (NeighbourStep n w) * (√w.q)⁻¹ ^ M

omit [WeilData E] [Fintype n] [DecidableEq n] in
lemma stepWeight_nonneg (M : ℕ) (w : FinPlace E) : 0 ≤ stepWeight n M w := by sorry

omit [WeilData E] [DecidableEq n] in

lemma stepWeight_le_card_div {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ Nat.card (neighbourResidues w) / ((w.q - 1) * √w.q) := by sorry

omit [WeilData E] [DecidableEq n] in

lemma stepWeight_le_of_isSplit {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : w.IsSplit) : stepWeight n M w ≤ ((w.q - 1) * √w.q)⁻¹ := by sorry

omit [DecidableEq n] in

lemma stepWeight_le {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ (w.q - 1 : ℝ)⁻¹ := by sorry

omit [DecidableEq n] in

lemma tsum_stepWeight_conjClosure_singleton_le {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    ∑' u : ({w} : Set (FinPlace E)).conjClosure, ENNReal.ofReal (stepWeight n M u.val) ≤ 3⁻¹ := by sorry

omit [DecidableEq n] in
lemma stepWeight_le_two_mul_inv {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ 2 * (w.q : ℝ)⁻¹ := by sorry

omit [WeilData E] [DecidableEq n] in

lemma stepWeight_le_two_mul_rpow_of_isSplit {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : w.IsSplit) : stepWeight n M w ≤ 2 * (w.q : ℝ) ^ (-(3 / 2) : ℝ) := by sorry

omit [DecidableEq n] in

lemma stepWeight_le_two_mul_inv_minFac_sq {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : ¬w.IsSplit) : stepWeight n M w ≤ 2 * (w.q.minFac ^ 2 : ℝ)⁻¹ := by sorry

omit [DecidableEq n] in

lemma summable_stepWeight {M : ℕ} (h_rank : 2 * card n < M) :
    Summable fun w : FinPlace E ↦ stepWeight n M w := by sorry

lemma exists_steps_q_mul_norm_finMultiplier_le (A : Set (FinPlace E)) :
    ∃ ρ : (Σ w : A.conjClosure, NeighbourStep n w.val) → Gf E n,
      ∀ q : Gf E n ⧸ localLevel n A, q ≠ (1 : Gf E n) →
        ∃ σ : Σ w : A.conjClosure, NeighbourStep n w.val,
          (σ.fst : FinPlace E).q * ‖finMultiplier (cosetRep (ρ σ • q)).val‖ ^ 2 ≤
            ‖finMultiplier (cosetRep q).val‖ ^ 2 := by sorry

lemma norm_vacuumCoeff_le_of_mul_sq_le (M : ℕ) (b : AutChar E) {g g' : Gf E n} {r : ℝ} (hr : 0 < r)
    (h_sq_le : r * ‖finMultiplier g'‖ ^ 2 ≤ ‖finMultiplier g‖ ^ 2) :
    ‖vacuumCoeff M b g‖ ≤ (√r)⁻¹ ^ M * ‖vacuumCoeff M b g'‖ := by sorry

lemma tsum_ofReal_norm_vacuumCoeff_le (M : ℕ) (b : AutChar E)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n M w.val) ≤ 3⁻¹) :
    ∑' q : Gf E n ⧸ localLevel n A, ENNReal.ofReal ‖vacuumCoeff M b (cosetRep q).val‖ ≤
      1 + 2⁻¹ := by sorry

end New.SiegelWeil

end
