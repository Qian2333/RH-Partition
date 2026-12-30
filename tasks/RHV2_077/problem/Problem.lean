import Lib.General.Algebra.MultivariatePolynomials
import New.UpperBound.ElementaryDivisors.TwistingData

noncomputable section

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finset Finsupp IsLocalRing Fintype Ideal

section DeepForms

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

theorem deepIndicator_eq_zero_or_eq_one (r : ℕ) (v : Fin k × ZMod N) :
    T.deepIndicator r v = 0 ∨ T.deepIndicator r v = 1 := by sorry

theorem sum_deepIndicator [NeZero N]
    (r : ℕ) (b : Fin k) : ∑ s : ZMod N, T.deepIndicator r (b, s) = N / 2 := by sorry

theorem exists_div_two_eq_and_isEven_sub (i : ZMod N) (b : ℕ) :
    ∃ j : ℕ, j / 2 = b ∧ T.isEven (i - j) := by sorry

theorem residue_eq_of_embedding_eq {s : ZMod N} {u v : W}
    (huv : T.embedding s u = T.embedding s v) :
    residue W u = residue W v := by sorry

variable [NeZero N]

def deepOrder (r : ℕ) (v : Fin k × ZMod N) : ℕ :=
  T.P ^ (T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1)

theorem prod_deepOrder_le {r m : ℕ} (hm : 2 * r + m = k) :
    ∏ v : Fin k × ZMod N, T.deepOrder r v ≤ T.q ^ (r * (m + 1)) := by sorry

theorem letterRep_mulVec_eq_zero_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) (g : GL (Fin k) W) {β : Exponents N k n}
    (hβ : T.depth k n r β < τ) : (T.letterRep n g *ᵥ F) β = 0 := by sorry

theorem map_polyOfCoeffs_mem_pow_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) {L : Type} [CommRing L]
    (ψ : MvPolynomial (Fin k × ZMod N) K →+* L) (𝔪 : Ideal L) (g : GL (Fin k) W)
    (h_var : ∀ v : Fin k × ZMod N, ψ (T.polyAction g⁻¹ (X v)) ∈ 𝔪 ^ T.deepIndicator r v) :
    ψ (polyOfCoeffs F) ∈ 𝔪 ^ τ := by sorry

def specializeShallow {L : Type} [CommRing L] (r : ℕ) (x : MvPolynomial (Fin k × ZMod N) K →+* L) :
    MvPolynomial (Fin k × ZMod N) K →+* MvPolynomial (Fin k × ZMod N) L :=
  eval₂Hom (C.comp (x.comp C)) fun v : Fin k × ZMod N ↦
    if T.deepIndicator r v = 0 then C (x (X v)) else X v

omit [NeZero N] in

theorem specializeShallow_injective {L : Type} [CommRing L] (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) :
    Function.Injective (T.specializeShallow r x) := by sorry

theorem specializeShallow_polyOfCoeffs_ne_zero {L : Type} [CommRing L] {n : ℕ} (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x)
    {F : Exponents N k n → K} (hF_ne : F ≠ 0) : T.specializeShallow r x (polyOfCoeffs F) ≠ 0 := by sorry

theorem exists_eq_of_mem_support_specializeShallow {L : Type} [CommRing L] {n r : ℕ}
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} {F : Exponents N k n → K}
    {α : Fin k × ZMod N →₀ ℕ} (hα : α ∈ (T.specializeShallow r x (polyOfCoeffs F)).support) :
    ∃ β : Exponents N k n, F β ≠ 0 ∧
      ∀ v : Fin k × ZMod N, α v = if T.deepIndicator r v = 0 then 0 else exponentOf β v := by sorry

lemma _root_.New.det_X_pow_ne_zero {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Nontrivial R] {v : ι → ι → σ} (hv_index : ∀ u u' b b' : ι, v u b = v u' b' → b = b')
    {e : ι → ℕ} (he_inj : Function.Injective e) (he_pos : ∀ u : ι, e u ≠ 0) :
    (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det ≠ 0 := by sorry

end DeepForms

section Points

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

def entryRow {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k := ⟨t.1, by lia⟩

def entryCol {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k :=
  ⟨if t.2 = 0 then t.1 + r else k - t.2, by lia⟩

noncomputable def entryCoeff {r m : ℕ} (hm : 2 * r + m = k) (v : Fin k × ZMod N)
    (t : Fin r × Fin (m + 1)) : MvPolynomial (Fin k × ZMod N) K :=
  (if T.rootVar (entryRow hm t) (entryCol hm t) v.2 = v then
    X (T.rootVar (entryCol hm t) (entryRow hm t) v.2) else 0) * if T.isEven v.2 then 1 else -1

noncomputable def lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (i : ZMod N) :
    Submodule L (Fin r × Fin (m + 1) → L) :=
  .span L {u : Fin r × Fin (m + 1) → L | ∃ (v : Fin k × ZMod N) (j : ℕ),
    v.2 + j = i ∧ T.P ^ j < T.deepOrder r v ∧ (x ∘ T.entryCoeff hm v) ^ T.P ^ j = u}

lemma single_mem_lowPowerForms_of_ne_zero {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) {l : Fin (m + 1)} (hl : l ≠ 0) : Pi.single (b, l) 1 ∈ T.lowPowerForms hm x i := by sorry

lemma single_zero_mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) : Pi.single (b, 0) 1 ∈ T.lowPowerForms hm x i := by sorry

lemma mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (u : Fin r × Fin (m + 1) → L) : u ∈ T.lowPowerForms hm x i := by sorry

noncomputable def entryFormValue {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (y : Fin r × Fin (m + 1) → ResidueField W)
    (v : Fin k × ZMod N) : L :=
  (fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding v.2 (y t).out))) ⬝ᵥ x ∘ T.entryCoeff hm v

lemma entryFormValue_pow {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} [CharP K T.p] [CharP L T.p]
    (y : Fin r × Fin (m + 1) → ResidueField W) (v : Fin k × ZMod N) (j : ℕ) :
    T.entryFormValue hm x y v ^ T.P ^ j =
      (x ∘ T.entryCoeff hm v) ^ T.P ^ j ⬝ᵥ
        fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding (v.2 + j) (y t).out)) := by sorry

lemma exists_specializeShallow_polyAction_X_eq_sub [NeZero N]
    {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (y : Fin r × Fin (m + 1) → ResidueField W) :
    ∃ g : GL (Fin k) W, ∀ v : Fin k × ZMod N, T.deepIndicator r v ≠ 0 →
      T.specializeShallow r x (T.polyAction g⁻¹ (X v)) = X v - C (T.entryFormValue hm x y v) := by sorry

end Points

section Weight

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

lemma _root_.New.exists_eval_eq_dotProduct_of_mem_span {σ I Y L : Type*} [Fintype I] [Field L]
    {o : σ → ℕ} {z : Y → σ → L} {a : Y → I → L} {S : Set (I → L)}
    (hS : ∀ u ∈ S, ∃ (v : σ) (e : ℕ), e < o v ∧ ∀ y : Y, u ⬝ᵥ a y = z y v ^ e) {u : I → L}
    (hu : u ∈ Submodule.span L S) :
    ∃ g : MvPolynomial σ L,
      (∀ α ∈ g.support, weight (fun v : σ ↦ (o v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Y, eval (z y) g = u ⬝ᵥ a y := by sorry

lemma exists_eval_entryFormValue_eq_dotProduct [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (i : ZMod N) (u : Fin r × Fin (m + 1) → L) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun v : Fin k × ZMod N ↦ (T.deepOrder r v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W, eval (T.entryFormValue hm x y) g =
        u ⬝ᵥ fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding i (y t).out)) := by sorry

lemma exists_eval_entryFormValue_eq_pow_deepOrder [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (v : Fin k × ZMod N) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun w : Fin k × ZMod N ↦ (T.deepOrder r w : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W,
        eval (T.entryFormValue hm x y) g = T.entryFormValue hm x y v ^ T.deepOrder r v := by sorry

lemma entryFormValue_injective [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) : Function.Injective (T.entryFormValue hm x) := by sorry

variable [NeZero N]

lemma specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow {n r m τ : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] (x : MvPolynomial (Fin k × ZMod N) K →+* L)
    {F : Exponents N k n → K} (hF : F ∈ T.deepForms k n r τ)
    (y : Fin r × Fin (m + 1) → ResidueField W) :
    T.specializeShallow r x (polyOfCoeffs F) ∈ vanishingIdeal L {T.entryFormValue hm x y} ^ τ := by sorry

theorem exists_le_weight_of_mem_deepForms [CharP K T.p] {n r τ : ℕ}
    {F : Exponents N k n → K} (hk : 2 * r ≤ k)
    (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponents N k n,
      F β ≠ 0 ∧
      τ ≤ (exponentOf β).weight fun v : Fin k × ZMod N ↦
          (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by sorry

end Weight

end New.FrobeniusCycle

section DepthCount

open Finset Module Finsupp Nat

def New.FrobeniusCycle.divisorConstant {N : ℕ} {W R : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] (T : FrobeniusCycle N W R) (k n r : ℕ) : ℝ :=
  N * n * (1 / T.P ^ (2 * r) + r ^ 2 / (k * T.P))

lemma New.FrobeniusCycle.divisorConstant_map {N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] [CommRing R'] (f : R →+* R') (T : FrobeniusCycle N W R) (k n r : ℕ) :
    (T.map f).divisorConstant k n r = T.divisorConstant k n r := by sorry

lemma New.mul_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponents N k n, (exponentOf β x : ℝ) =
      Fintype.card (Monomials (Fin k) n) ^ N * n := by sorry

lemma New.finrank_le_card_of_forall_exists_ne_zero {K ι : Type*} [Field K]
    {S : Submodule K (ι → K)} {s : Finset ι} (hS : ∀ F ∈ S, F ≠ 0 → ∃ β ∈ s, F β ≠ 0) :
    finrank K S ≤ #s := by sorry

variable {N k : ℕ} [NeZero N] {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

lemma New.FrobeniusCycle.sum_deepIndicator_div_le (T : FrobeniusCycle N W K) {r : ℕ} (hr : 0 < r)
    (hk : 2 * r ≤ k) :
    ∑ x : Fin k × ZMod N, (T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1) : ℝ) ≤
      N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by sorry

lemma New.FrobeniusCycle.sum_finrank_deepForms_le (T : FrobeniusCycle N W K) [CharP K T.p] (n : ℕ)
    {r : ℕ} (hr : 0 < r) (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N := by sorry

end DepthCount

end
