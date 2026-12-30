import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.General.NumberTheory.FrobeniusOrbits

noncomputable section

section MinkowskiFirst

open Set ENNReal Fintype Matrix MeasureTheory Metric NumberField Measure

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] (y : GL n (𝔸 E))

lemma lintegral_encard_rat_points {S : Set (n → 𝔸 E)} (hS : MeasurableSet S) :
    ENNReal.ofReal (ideleAbs y.det) * volume S =
      ∫⁻ x : n → 𝔸 E, {ξ : n → E |
        y⁻¹.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ∂(ratVectors E n).quotMeasure := by sorry

omit [DecidableEq n] in

lemma volume_pi_ball_prod_integral {r : ℝ} (hr : 0 < r) :
    volume (univ.pi fun _ : n ↦ (ball 0 r ×ˢ Ô E : Set (𝔸 E))) = ENNReal.ofReal
      (((r ^ 2 * Real.pi * (2 / rootDiscr E)) ^ Core.numInfPlaces E) ^ card n) := by sorry

open Pointwise in

lemma minkowski_first :
    ENNReal.ofReal (ideleAbs y.det) ≤
      ENNReal.ofReal (((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n) *
        {ξ : n → E | ∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard := by sorry

lemma exists_ne_zero_inv_mulVec_mem
    (h_det : ((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n < ideleAbs y.det) :
    ∃ ξ : n → E, (∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E) ∧ ξ ≠ 0 := by sorry

end New

end MinkowskiFirst

section MinkowskiSecond

open NumberField Finset Fintype Prod Complex Int Matrix Real Function Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

def twoAtInfinity (E : Type _) [Field E] [NumberField E] : (𝔸 E)ˣ :=
  Units.map ⟨⟨fun z : ℂ ↦ (fun _ ↦ z, 1), rfl⟩, by aesop⟩ (Units.mk0 2 (by simp))

variable {E}

lemma sum_norm_sq_mulVec_of_isometry {m : Type*} [Fintype m] {Q : Matrix m n ℂ} (hQ : Qᴴ * Q = 1)
    (v : n → ℂ) : ∑ i : m, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by sorry

lemma ideleAbs_det_mkAdelicGL (a : InfinitePlace E → GL n ℂ) (b : GL n (𝔸f E)) :
    ideleAbs (mkAdelicGL (a, b)).det =
      (∏ w : InfinitePlace E, ‖(a w).val.det‖ ^ 2) * finIdeleAbs b.det := by sorry

def dyadicDiag {E : Type _} [Field E] [NumberField E]
    (x : n → ℤ) : GL n (𝔸 E) := diagGL fun i : n ↦ twoAtInfinity E ^ x i

def profileBases (M : Set (GL n (𝔸 E))) (x : n → ℤ) (y : GL n (𝔸 E)) : Set (GL n E) :=
  {Y : GL n E | y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹ ∈ M}

lemma isCompact_closedBall_prod_integral (r : ℝ := 1) :
    IsCompact (closedBall 0 r ×ˢ Ô E : Set (𝔸 E)) := by sorry

lemma ideleAbs_det_dyadicDiag (x : n → ℤ) :
    ideleAbs (dyadicDiag x : GL n (𝔸 E)).det = (2 ^ (2 * numInfPlaces E)) ^ ∑ i : n, x i := by sorry

lemma ideleAbs_det_dyadicDiag_natCast (x : n → ℕ) :
    ideleAbs (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E)).det =
      ((2 ^ numInfPlaces E) ^ ∑ i : n, x i) ^ 2 := by sorry

lemma dyadicDiag_inv_mem (x : n → ℕ) :
    (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E))⁻¹.val ∈
      Set.matrix (closedBall (0 : InfinitePlace E → ℂ) 1 ×ˢ Ô E) := by sorry

lemma dyadicDiag_inv_mulVec_apply (x : n → ℤ) (v : n → 𝔸 E) (i : n) :
    ((dyadicDiag x)⁻¹.val *ᵥ v) i = (twoAtInfinity E ^ (-x i)).val * v i := by sorry

@[simp↓]
lemma ideleAbs_det_map_toAdele (Y : GL n E) : ideleAbs (Y.map toAdele).det = 1 := by sorry

lemma exists_min_of_finite_le {V : Type*} {S : Set V} (len : V → ℝ)
    (h_finite : ∀ r : ℝ, {v ∈ S | len v ≤ r}.Finite) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, len v ≤ len u := by sorry

lemma exists_successive_minima {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {L : Set V}
    (h_span : Submodule.span K L = ⊤) (len : V → ℝ)
    (h_finite : ∀ r : ℝ, {v ∈ L | len v ≤ r}.Finite) {k : ℕ} (hk : k ≤ Module.finrank K V) :
    ∃ y : Fin k → V,
      (∀ j : Fin k, y j ∈ L) ∧
      LinearIndependent K y ∧
      ∀ j : Fin k, ∀ v ∈ L, v ∉ Submodule.span K (y '' Set.Iio j) → len (y j) ≤ len v := by sorry

def frameLattice (z : GL n (𝔸 E)) : Set (n → E) :=
  {ξ : n → E | ∀ i : n, ((z⁻¹.val *ᵥ toAdele ∘ ξ) i).2 ∈ Ô E}

def frameLength (z : GL n (𝔸 E)) (ξ : n → E) : ℝ :=
  ‖WithLp.toLp 2 fun p : InfinitePlace E × n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) p.2).1 p.1‖

lemma norm_apply_le_frameLength (z : GL n (𝔸 E)) (ξ : n → E) (w : InfinitePlace E) (i : n) :
    ‖((z⁻¹.val *ᵥ toAdele ∘ ξ) i).1 w‖ ≤ frameLength z ξ := by sorry

lemma span_frameLattice (z : GL n (𝔸 E)) : Submodule.span E (frameLattice z) = ⊤ := by sorry

lemma finite_frameLattice_of_frameLength_le (z : GL n (𝔸 E)) (r : ℝ) :
    {ξ ∈ frameLattice z | frameLength z ξ ≤ r}.Finite := by sorry

lemma frameLength_pos (z : GL n (𝔸 E)) {ξ : n → E} (hξ : ξ ≠ 0) : 0 < frameLength z ξ := by sorry

lemma sum_norm_sq_mulVec_lt_of_blockTriangular [Nonempty n] {ι : Type*} [LinearOrder ι]
    {wt : n → ι} {X : Matrix n n ℂ} {b : GL n ℂ} (b_tri : b.val.BlockTriangular wt)
    (b_orth : (X * b.val)ᴴ * (X * b.val) = 1) {c : n → ℂ} {j : n}
    (h_last : ∀ k : n, c k ≠ 0 → wt k ≤ wt j) {ρ : ℝ} (hρ : 0 < ρ)
    (h_box : ∀ l : n, wt l ≤ wt j → ‖(b⁻¹.val *ᵥ c) l‖ < ρ) :
    ∑ i : n, ‖(X *ᵥ c) i‖ ^ 2 < Fintype.card n * ρ ^ 2 := by sorry

lemma frameLength_sq (z : GL n (𝔸 E)) (ξ : n → E) :
    frameLength z ξ ^ 2 = ∑ w : InfinitePlace E, ∑ i : n,
      ‖((z.map (evalInf w))⁻¹.val *ᵥ fun k : n ↦ Φ w (ξ k)) i‖ ^ 2 := by sorry

lemma frameLength_sq_lt_of_blockTriangular [Nonempty n] (g : GL n (𝔸 E)) {ι : Type*}
    [LinearOrder ι] {wt : n → ι} {b : InfinitePlace E → GL n ℂ}
    (b_tri : ∀ w : InfinitePlace E, (b w).val.BlockTriangular wt)
    (b_orth : ∀ w : InfinitePlace E,
      ((g.map (evalInf w))⁻¹.val * (b w).val)ᴴ * ((g.map (evalInf w))⁻¹.val * (b w).val) = 1)
    {c : n → E} {j : n} (h_last : ∀ k : n, c k ≠ 0 → wt k ≤ wt j) {ρ : ℝ} (hρ : 0 < ρ)
    (h_box : ∀ (w : InfinitePlace E) (l : n), wt l ≤ wt j →
      ‖((b w)⁻¹.val *ᵥ fun k : n ↦ Φ w (c k)) l‖ < ρ) :
    frameLength g c ^ 2 < numInfPlaces E * Fintype.card n * ρ ^ 2 := by sorry

lemma norm_det_eq_of_orthonormal_inv_mul {A b : GL n ℂ}
    (h_orth : (A⁻¹.val * b.val)ᴴ * (A⁻¹.val * b.val) = 1) : ‖A.val.det‖ = ‖b.val.det‖ := by sorry

lemma norm_det_sq_eq_of_orthonormal_inv_mul {A b : GL n ℂ}
    (h_orth : (A⁻¹.val * b.val)ᴴ * (A⁻¹.val * b.val) = 1) :
    ‖A.val.det‖ ^ 2 = ‖b.val.det‖ ^ 2 := by sorry

lemma ideleAbs_det_mul_prod_eq (g : GL n (𝔸 E)) {b : InfinitePlace E → GL n ℂ} (D : GL n ℂ)
    {c : ℝ} {α : n → ℝ}
    (h_orth : ∀ w : InfinitePlace E,
      ((g.map (evalInf w))⁻¹.val * (b w).val)ᴴ * ((g.map (evalInf w))⁻¹.val * (b w).val) = 1)
    (h_det : c ^ card n * ‖D.val.det‖ ^ 2 = ∏ j : n, α j ^ 2) :
    ideleAbs g.det * ∏ j : n, α j ^ (2 * numInfPlaces E) = c ^ (numInfPlaces E * card n) *
      ideleAbs (mkAdelicGL (fun w : InfinitePlace E ↦ b w * D,
        g.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)))).det := by sorry

lemma ideleAbs_det_mul_prod_le_of_le_frameLength (g : GL n (𝔸 E)) {ι : Type*} [LinearOrder ι]
    (wt : n → ι) {α : n → ℝ} (α_pos : ∀ j : n, 0 < α j)
    (α_mono : ∀ l j : n, wt l ≤ wt j → α l ≤ α j)
    (h_long : ∀ c ∈ frameLattice g, ∀ j : n, c j ≠ 0 → (∀ k : n, c k ≠ 0 → wt k ≤ wt j) →
      α j ≤ frameLength g c) :
    ideleAbs g.det * ∏ j : n, α j ^ (2 * numInfPlaces E) ≤
      (2 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
        (numInfPlaces E * Fintype.card n) := by sorry

theorem minkowski_second_theorem (z : GL n (𝔸 E)) :
    ∃ y : Fin (Fintype.card n) → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin (Fintype.card n), y j ∈ frameLattice z) ∧
      (Monotone fun j : Fin (Fintype.card n) ↦ frameLength z (y j)) ∧
      ideleAbs z.det * ∏ j : Fin (Fintype.card n), frameLength z (y j) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by sorry

theorem _root_.New.exists_basis_frameLength_le_two_zpow (y : GL n (𝔸 E)) :
    ∃ (Y : Matrix n n E) (x : n → ℤ),
      Y.det ≠ 0 ∧
      (∀ j : n, Y j ∈ frameLattice y) ∧
      (∀ j : n, frameLength y (Y j) ≤ 2 ^ x j) ∧
      ideleAbs y.det * (2 ^ (2 * numInfPlaces E)) ^ ∑ j : n, x j ≤
        (8 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by sorry

open MeasureTheory ENNReal Set

lemma tsum_prod_le_prod_tsum {α : Type*} (f : α → ℝ≥0∞) :
    ∑' x : n → α, ∏ i : n, f (x i) ≤ ∏ _ : n, tsum f := by sorry

open Pointwise in

lemma dyadicDiag_toNat_inv_mulVec_add_mem {B F : Set (n → 𝔸 E)} (x : n → ℤ) {u v : n → 𝔸 E}
    (hu : (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * u i) ∈ B) (hv : v ∈ F) :
    (dyadicDiag fun i : n ↦ ((x i).toNat : ℤ))⁻¹.val *ᵥ (u + v) ∈
      (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * B +
        (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * F := by sorry

open Pointwise in

lemma encard_le_of_dyadic_box {α : Type*} {B : Set (n → 𝔸 E)} (hB : IsCompact B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : n → ℤ) {S : Set α} (f : α → n → E),
        (h_inj : InjOn f S) →
        (h_mem : ∀ a ∈ S, (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * toAdele (f a i)) ∈ B) →
        S.encard ≤ C * ENNReal.ofReal (((2 ^ numInfPlaces E) ^ ∑ i : n, (x i).toNat) ^ 2) := by sorry

end New.Core

end MinkowskiSecond

open Pointwise in

lemma New.Core.exists_eq_zero_of_zpow_mul_mem {E : Type*} [Field E] [CMType E] {B : Set (𝔸 E)}
    (hB : IsCompact B) :
    ∃ c : ℤ, ∀ e : ℤ, e < c → ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * toAdele a ∈ B → a = 0 := by sorry

end
