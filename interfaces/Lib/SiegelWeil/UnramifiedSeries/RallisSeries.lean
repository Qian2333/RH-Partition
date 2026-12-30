import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

omit [DecidableEq n] in

lemma induction_on_stepWeight {M : ℕ} (h_rank : 2 * card n < M) {P : Set (FinPlace E) → Prop}
    (h_small : ∀ A : Set (FinPlace E),
      ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n M w.val) ≤ 3⁻¹ → P A)
    (h_union : ∀ A₁ A₂ : Set (FinPlace E), Disjoint A₁.conjClosure A₂ → P A₁ → P A₂ → P (A₁ ∪ A₂))
    (A : Set (FinPlace E)) : P A := by sorry

theorem summable_norm_vacuumCoeff (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) :
    Summable fun q : Gf E n ⧸ localLevel n A ↦ ‖vacuumCoeff (card m) b (cosetRep q).val‖ := by sorry

lemma tendstoUniformly_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    TendstoUniformly
      (fun (Q : Finset (Gf E n ⧸ localLevel n A)) (g : G E s) ↦
        ∑ q ∈ Q, vacuumCoeff (card m) b (cosetRep q).val * y (g * (1, (cosetRep q).val)))
      (rallisSeries (card m) b A y) Filter.atTop := by sorry

lemma norm_rallisSeries_le (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) {C : ℝ} (hC : ∀ g : G E s, ‖y g‖ ≤ C) (g : G E s) :
    ‖rallisSeries (card m) b A y g‖ ≤
      (∑' q : Gf E n ⧸ localLevel n A, ‖vacuumCoeff (card m) b (cosetRep q).val‖) * C := by sorry

lemma continuous_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy_cont : Continuous y) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    Continuous (rallisSeries (card m) b A y) := by sorry

lemma rallisSeries_comp_mul_left (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ)
    (x g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (x * g')) g = rallisSeries M b A y (x * g) := by sorry

lemma rallisSeries_comp_mul_right (M : ℕ) (b : AutChar E) (y : G E s → ℂ)
    {x : G E s} (hx : x.2 ∈ trivialOn n A) (g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (g' * x)) g = rallisSeries M b A y (g * x) := by sorry

lemma rallisSeries_mul_of_mem_localLevel (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {k : Gf E n} (hk : k ∈ localLevel n A)
    (hk_fix : ∀ g : G E s, y (g * (1, k)) = y g) (g : G E s) :
    rallisSeries M b A y (g * (1, k)) = rallisSeries M b A y g := by sorry

lemma hasLevel_rallisSeries (hb : IsUnramifiedOn b n A) (M : ℕ) {J : Subgroup (Gf E n)}
    (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J) (h_le : J ≤ localLevel n A) (hy : HasLevel y J) :
    HasLevel (rallisSeries M b A y) J := by sorry

lemma hasSum_integral_mul_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℂ} (hf : Integrable f μ) {j : Z → G E s} (hj : Measurable j) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        ∫ z : Z, f z * y (j z * (1, (cosetRep q).val)) ∂μ)
      (∫ z : Z, f z * rallisSeries (card m) b A y (j z) ∂μ) := by sorry

lemma realConv_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {κ : GInf E s → ℂ} (hκ : Integrable κ) :
    realConv κ (rallisSeries (card m) b A y) = rallisSeries (card m) b A (realConv κ y) := by sorry

lemma hasSum_petersson_rallisSeries {s : n → ℤˣ} {y : G E s → ℂ} {S : Space E n s}
    (h_rank : 2 * card n < card m) (b : AutChar E) (A : Set (FinPlace E))
    (hy : IsBoundedMeasurable y) {y' : G E s → ℂ} (hy' : Integrable y' S.quotMeasure) (x : G E s) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson y' fun g : G E s ↦ y (g * x * (1, (cosetRep q).val)))
      (S.petersson y' fun g : G E s ↦ rallisSeries (card m) b A y (g * x)) := by sorry

lemma isAutomorphic_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) (hy : S.IsAutomorphic y) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsAutomorphic (rallisSeries (card m) b A y) := by sorry

lemma isForm_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) {e : GInf E s → ℂ} (hy : S.IsForm e y)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsForm e (rallisSeries (card m) b A y) := by sorry

theorem exists_form_eq_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) {J : Subgroup (Gf E n)} (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J)
    (h_le : J ≤ localLevel n A) {e : GInf E s → ℂ} {y : S.Form e} (hy : HasLevel y J) :
    ∃ z : S.Form e, HasLevel z J ∧ ⇑z = rallisSeries (card m) b A y := by sorry

lemma rallisSeries_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂))
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n (A₁ ∪ A₂))) :
    rallisSeries (card m) b (A₁ ∪ A₂) y =
      rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ y) := by sorry

lemma tsum_compl_one_norm_vacuumCoeff_le {A : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (b : AutChar E)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n (card m) w.val) ≤ 3⁻¹) :
    ∑' q : ({((1 : Gf E n) : Gf E n ⧸ localLevel n A)}ᶜ : Set (Gf E n ⧸ localLevel n A)),
      ‖vacuumCoeff (card m) b (cosetRep q.val).val‖ ≤ 2⁻¹ := by sorry

lemma eq_zero_of_rallisSeries_eq_zero_of_tsum_le (h_rank : 2 * card n < card m)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n (card m) w.val) ≤ 3⁻¹)
    (hb : IsUnramifiedOn b n A) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) (h_zero : rallisSeries (card m) b A y = 0) :
    y = 0 := by sorry

lemma hasLevel_rallisSeries_of_disjoint {A₁ A₂ : Set (FinPlace E)}
    (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A₁)) :
    HasLevel (rallisSeries M b A₂ y) (stdLevel E n ⊓ supportedOn n A₁) := by sorry

theorem eq_zero_of_rallisSeries_eq_zero (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A)
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A))
    (h_zero : rallisSeries (card m) b A y = 0) : y = 0 := by sorry

variable (n) in

def vacuumSum (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val

lemma rallisSeries_const (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (c : ℂ) :
    rallisSeries M b A (fun _ : G E s ↦ c) = fun _ : G E s ↦ vacuumSum n M b A * c := by sorry

omit [WeilData E] in
lemma IsUnramifiedOn.mono (hb : IsUnramifiedOn b n A) {A' : Set (FinPlace E)} (h_sub : A' ⊆ A) :
    IsUnramifiedOn b n A' := by sorry

lemma vacuumCoeff_cosetRep_mk (hb : IsUnramifiedOn b n A) (M : ℕ) {u : Gf E n}
    (hu : u ∈ supportedOn n A) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val = vacuumCoeff M b u := by sorry

lemma vacuumSum_eq_tsum (hb : IsUnramifiedOn b n A) (M : ℕ) {ι : Type*} {r : ι → Gf E n}
    (h_supp : ∀ γ : ι, r γ ∈ supportedOn n A)
    (h_rep : ∀ g : Gf E n, ∃! γ : ι, (r γ)⁻¹ * g ∈ localLevel n A) :
    vacuumSum n M b A = ∑' γ : ι, vacuumCoeff M b (r γ) := by sorry

lemma vacuumSum_empty (M : ℕ) (b : AutChar E) : vacuumSum n M b ∅ = 1 := by sorry

lemma vacuumSum_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂)) :
    vacuumSum n (card m) b (A₁ ∪ A₂) =
      vacuumSum n (card m) b A₁ * vacuumSum n (card m) b A₂ := by sorry

lemma tendsto_vacuumSum_inter (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A) :
    Filter.Tendsto (fun R : Finset (FinPlace E) ↦ vacuumSum n (card m) b (A ∩ R)) Filter.atTop
      (nhds (vacuumSum n (card m) b A)) := by sorry

open scoped Classical in

lemma vacuumSum_eq_of_hasProd (h_rank : 2 * card n < card m)
    (hA : ∀ w : FinPlace E, star w ∈ A ↔ w ∈ A) (hb : IsUnramifiedOn b n A)
    {loc : FinPlace E → ℂ} {L : ℂ} (h_prod : HasProd loc L)
    (h_off : ∀ w : FinPlace E, w ∉ A → loc w = 1)
    (h_pair : ∀ w : FinPlace E, w ∈ A → vacuumSum n (card m) b {w, star w} =
      ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u) :
    vacuumSum n (card m) b A = L := by sorry

end New.SiegelWeil
