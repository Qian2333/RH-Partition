import Lib.Adelic.Adeles.SemilocalProducts
import Lib.Adelic.AutomorphicForms.UnipotentRadical
import Lib.Weil.Construction.AdelicRepresentation
import Lib.Weil.Unramified.HeckeGL

namespace New

open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G

open Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)

noncomputable def cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) : ℝ :=
  8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E +
    (48 * Fintype.card n ^ 6 * Core.numInfPlaces E ^ 2 * N + 1)

lemma one_le_cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) :
    1 ≤ cuspConst E n N := by sorry

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

lemma Reduction.IsIntBounded.mono {r t : ℝ} {a : Matrix n n (𝔸 E)} (ha : IsIntBounded r a)
    (h_le : r ≤ t) : IsIntBounded t a := by sorry

namespace Space

noncomputable def adelicCoords (W : Space E n s) (X : Matrix n n E) : Matrix n n (𝔸 E) :=
  W.x⁻¹.val * X.map toAdele

noncomputable abbrev radical (W : Space E n s) (X : Matrix n n E) : Subgroup (G E s) :=
  unipotentRadical s (W.adelicCoords X)

def RadicalCovered (W : Space E n s) (X : Matrix n n E) (δ : ℝ) (J : Subgroup (Gf E n)) : Prop :=
  ∀ u ∈ W.radical X, ∃ γ ∈ W.Γ ⊓ W.radical X, dist (γ * u).1 1 ≤ δ ∧ (γ * u).2 ∈ J

structure CuspFrame (W : Space E n s) (δ : ℝ) where

  isotropicCols : Matrix n n E

  perpCols : Matrix n n E

  lengthX : ℝ

  lengthY : ℝ

  ne_zero : isotropicCols ≠ 0

  isotropic : isotropicColsᴴ * (W.J * isotropicCols) = 0

  orthogonal : isotropicColsᴴ * (W.J * perpCols) = 0

  spans : ∃ e b : Matrix n n E, perpCols * e + b * (isotropicColsᴴ * W.J) = 1

  col_isotropicCols_mem (j : n) : isotropicCols.col j ∈ W.latticeBall lengthX

  col_perpCols_mem (j : n) : perpCols.col j ∈ W.latticeBall lengthY

  lengthX_le : lengthX ≤ lengthY

  length_mul_le : lengthX * lengthY ≤ δ

variable {W : Space E n s} {X Y : Matrix n n E}

lemma adelicCoords_gram (W : Space E n s) (X Y : Matrix n n E) :
    (W.adelicCoords X)ᴴ * (stdForm E s * W.adelicCoords Y) = (Xᴴ * (W.J * Y)).map toAdele := by sorry

lemma adelicCoords_gram_eq_zero (h_gram : Xᴴ * (W.J * Y) = 0) :
    (W.adelicCoords X)ᴴ * (stdForm E s * W.adelicCoords Y) = 0 := by sorry

lemma adelicCoords_injective (W : Space E n s) : Function.Injective W.adelicCoords := by sorry

lemma adelicCoords_evalInf_ne_zero (hX : X ≠ 0) (w : InfinitePlace E) :
    (W.adelicCoords X).map (evalInf w) ≠ 0 := by sorry

lemma isIntBounded_adelicCoords {l : ℝ} (hX : ∀ j : n, X.col j ∈ W.latticeBall l) :
    IsIntBounded (Fintype.card n * Fintype.card n * l) (W.adelicCoords X) := by sorry

lemma ratEmbed_move (V : Space E n s) (g : G E s) (γ : U V.J) :
    (V.move g).ratEmbed γ = g⁻¹ * V.ratEmbed γ * g := by sorry

lemma mem_dilationGroup_of_ratEmbed_mem_radical {ν : U W.J} (hν : W.ratEmbed ν ∈ W.radical X) :
    (ν, 1) ∈ dilationGroup (m := n) X := by sorry

end Space

lemma exists_le_rev_and_mul_rev_lt {k : ℕ} {m : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h_prod : (∏ i : Fin k, m i) ^ 2 < c ^ k) :
    ∃ i : Fin k, m i ≤ m i.rev ∧ m i * m i.rev < c := by sorry

lemma rank_of_apply_min {K ι : Type*} [Field K] [Fintype ι] {k : ℕ} (e : ι ≃ Fin k)
    {y : Fin k → ι → K} (hy : LinearIndependent K y) (j : Fin k) :
    (of fun a : ι ↦ y (min (e a) j)).rank = j + 1 := by sorry

lemma Space.exists_basis_prod_norm_le (W : Space E n s) {k : ℕ} (hk : Fintype.card n = k) {κ : ℝ}
    (hκ : 1 ≤ κ) (h_discr : 8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E ≤ κ) :
    ∃ y : Fin k → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin k, y j ∈ W.baseLattice) ∧
      (Monotone fun j : Fin k ↦ ‖W.archCoords (y j)‖) ∧
      ∏ j : Fin k, ‖W.archCoords (y j)‖ ≤ κ ^ k := by sorry

lemma Space.one_le_norm_mul_of_span_eq_top (W : Space E n s) {ξ : n → E} (hξ : ξ ∈ W.baseLattice)
    (hξ_ne : ξ ≠ 0) {ι : Type*} {y : ι → n → E} (h_span : span E (Set.range y) = ⊤)
    (hy_mem : ∀ j : ι, y j ∈ W.baseLattice) {r : ℝ} (hy_le : ∀ j : ι, ‖W.archCoords (y j)‖ ≤ r) :
    1 ≤ ‖W.archCoords ξ‖ * r := by sorry

lemma Space.nonempty_cuspFrame (W : Space E n s) {θ κ : ℝ}
    (h_short : W.firstMinimum < θ ^ Fintype.card n) (hκ : 1 ≤ κ) (hθκ_nonneg : 0 ≤ θ * κ)
    (hθκ_le : θ * κ ≤ 1) (h_discr : 8 * (Core.numInfPlaces E * card n) * rootDiscr E ≤ κ) :
    Nonempty (W.CuspFrame (θ * κ)) := by sorry

lemma dist_le_and_mem_principalLevel_of_adeleMatrix_eq {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) {T : Matrix n n (𝔸 E)} (hT : IsIntBounded (δ / 6 / M) T) {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (M • T)) :
    dist x.1 1 ≤ δ ∧ x.2 ∈ principalLevel n M := by sorry

lemma exists_isIntBounded_sub_map {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ f : 𝔸 E → E, ∀ c : Matrix n n (𝔸 E), IsIntBounded
      (card n * card n * ((2 * Core.numInfPlaces E) ^ 2 * N)) (c - c.map (toAdele ∘ f)) := by sorry

lemma Space.adelicCoords_mul_add_mul_eq_one (W : Space E n s) {X Y e b : Matrix n n E} {M : ℕ}
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1) :
    W.adelicCoords Y * (e.map toAdele * W.x.val) +
      2 * W.adelicCoords b * M * (W.adelicCoords X)ᴴ * stdForm E s = 1 := by sorry

lemma Space.map_radicalElem (W : Space E n s) (P X : Matrix n n E) :
    (radicalElem W.J (P * Xᴴ)).map toAdele =
      W.x.val * radicalElem (stdForm E s) (W.adelicCoords P * (W.adelicCoords X)ᴴ) * W.x⁻¹.val := by sorry

lemma Space.mem_Gamma_of_adeleMatrix_eq_radicalElem (W : Space E n s) (P X : Matrix n n E)
    {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (W.adelicCoords P * (W.adelicCoords X)ᴴ)) :
    x ∈ W.Γ := by sorry

lemma Space.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem (W : Space E n s)
    {X Y e b : Matrix n n E} {M : ℕ}
    (hX : Xᴴ * (W.J * X) = 0) (hXY : Xᴴ * (W.J * Y) = 0)
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1)
    (r : Matrix n n (𝔸 E) → Matrix n n E) {u : G E s} (hu : u ∈ W.radical X) :
    ∃ c d : Matrix n n (𝔸 E), ∃ γ ∈ W.Γ ⊓ W.radical X,
      (γ * u).adeleMatrix = radicalElem (stdForm E s)
      (M • ((W.adelicCoords Y * (c - (r c).map toAdele) -
        W.adelicCoords X * (d - (r d).map toAdele)) * (W.adelicCoords X)ᴴ)) := by sorry

lemma exists_orthogonal_one_sub (J X : Matrix n n E) :
    ∃ b : Matrix n n E, Xᴴ * (J * (1 - 2 * b * (Xᴴ * J))) = 0 := by sorry

theorem Space.isCocompact_radical (W : Space E n s) {X : Matrix n n E} (hX : Xᴴ * (W.J * X) = 0) :
    (W.Γ.subgroupOf (W.radical X)).IsCocompact := by sorry

lemma Space.CuspFrame.radicalCovered {W : Space E n s} {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (A : W.CuspFrame (δ / (M * cuspConst E n N))) :
    W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by sorry

theorem Space.exists_cuspFrame (W : Space E n s) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (h_short : W.firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n) :
    ∃ A : W.CuspFrame δ, W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by sorry

theorem Space.norm_le_of_oscillation [Nonempty n] (he : IsCuspKernel B e) {X : Matrix n n E}
    (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) {J : Subgroup (Gf E n)} [hJ : IsLevel J] {δ : ℝ}
    {g : G E s} (h_cover : (V.move g).RadicalCovered X δ J) (h_cont : Continuous F) {T : ℝ}
    (hT : ∀ x : G E s, ‖F x‖ ≤ T) (h_fix : realConv e F = F) (h_level : HasLevel F J)
    (h_inv : ∀ ν : U V.J, (ν, 1) ∈ dilationGroup (m := n) X →
      ∀ x : G E s, F (V.ratEmbed ν * x) = F x) (y : GInf E s) {D : ℝ}
    (hD : ∀ z : GInf E s, dist z 1 ≤ δ → ‖F (g * (z * y, 1)) - F (g * (y, 1))‖ ≤ D) :
    ‖F (g * (y, 1))‖ ≤ D := by sorry

structure Space.IsCuspidal (V : Space E n s) (F : G E s → ℂ) : Prop where

  continuous : Continuous F

  rat_mul : V.Γ.FixesLeft F

  integral_eq_zero (g : G E s) (X : Matrix n n E) (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) :
    ∫ v : (V.move g).radical X, F (g * v)
      ∂((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar = 0

lemma Space.fixesLeft_move (hF : V.Γ.FixesLeft F) (g : G E s) :
    (V.move g).Γ.FixesLeft fun x : G E s ↦ F (g * x) := by sorry

theorem Space.IsForm.isCuspidal (hF : V.IsForm e F) (he : IsCuspKernel B e) : V.IsCuspidal F := by sorry

theorem Space.IsCuspidal.norm_le_of_firstMinimum_lt (hF : V.IsCuspidal F) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C := by sorry

theorem Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he : IsCuspKernel B e) {N : ℕ}
    [NeZero N] (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C := by sorry

end New

section FiniteDimension

open NumberField MeasureTheory Set Ideal Matrix Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {V : Space E n s} {e : GInf E s → ℂ} {F : G E s → ℂ} {B : ℕ}

lemma dist_conj_one_le [Nonempty n] (z x : GInf E s) :
    dist (z⁻¹ * x * z) 1 ≤ (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) ^ 2 * dist x 1 := by sorry

lemma prod_opNorm_mul_le (z v : GInf E s) :
    ∏ w : InfinitePlace E, ‖((z * v) w : Matrix n n ℂ)‖ ≤
      (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖ := by sorry

lemma exists_norm_sub_le_half (he : IsCuspKernel B e) (j : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (f : G E s → ℂ) (T C : ℝ) (g : G E s) (u : GInf E s) (_ : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_hC_nonneg : 0 ≤ C)
      (_h_growth : ∀ v : GInf E s,
        ‖f (g * (v, 1))‖ ≤ C * (∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖) ^ j)
      (_h_near : dist u 1 ≤ δ₀), ‖f (g * (u, 1)) - f g‖ ≤ C / 2 := by sorry

seal Finset.univ in

theorem exists_norm_le_of_radicalCovered (he : IsCuspKernel B e) [Nonempty n] (j : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (J : Subgroup (Gf E n)) [IsLevel J] (W : Space E n s) (g : G E s) (δ : ℝ) (X : Matrix n n E)
      (_hδ : 0 ≤ δ) (_hX_ne : X ≠ 0) (_hX_iso : Xᴴ * (W.J * X) = 0)
      (_h_cover : (W.move g).RadicalCovered X δ J) (f : G E s → ℂ) (T : ℝ) (_h_cont : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_h_level : HasLevel f J)
      (_h_inv : ∀ ν : U W.J, (ν, 1) ∈ dilationGroup (m := n) X →
        ∀ x : G E s, f (W.ratEmbed ν * x) = f x),
      ‖f g‖ ≤ (δ / δ₀) ^ j * T := by sorry

theorem exists_cuspFrame_of_height [Nonempty n] (J : OpenSubgroup (Gf E n)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Space E n s) (g : G E s), ∃ δ : ℝ, 0 < δ ∧
      δ ^ Fintype.card n * V.height g = κ ∧
      (δ ≤ 1 → ∃ A : (V.move g).CuspFrame δ, (V.move g).RadicalCovered A.isotropicCols δ J) := by sorry

theorem exists_norm_mul_height_pow_le (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) (A : ℕ) :
    ∃ R : ℝ, ∀ {F : G E s → ℂ} {c : ℝ} (_h_form : V.IsForm e F) (_h_level : HasLevel F K)
      (_h_bound : ∀ g : G E s, ‖F g‖ ≤ c) (g : G E s), ‖F g‖ * V.height g ^ A ≤ c * R := by sorry

theorem IsForm.mem_rapidFunctions (he : IsCuspKernel B e) (hF : V.IsForm e F) :
    F ∈ V.rapidFunctions := by sorry

theorem finite_levelSpace (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) :
    Module.Finite ℂ (levelSpace (V.formRep e) K.toSubgroup) := by sorry

theorem isForm_realConv (he : IsCuspKernel B e) (hF : V.IsAutomorphic F)
    (h_int : ∀ g : GInf E s × Gf E n, Integrable fun x : GInf E s ↦ e x * F (g * (x, 1))) :
    V.IsForm e (realConv e F) := by sorry

end New.Space

end FiniteDimension
