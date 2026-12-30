import Lib.Adelic.Reduction.MinkowskiTheorems
import Lib.Adelic.Unitary.WeakApproximation
import Lib.General.NumberTheory.SUnitsAndClassNumber

section CompactBases

open Matrix Set

namespace New.Core

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

lemma exists_mul_twoAtInfinity_pow_mul_eq_toAdele {a : (𝔸 E)ˣ} {N : ℕ}
    (h_lt : (2 * NumberField.rootDiscr E) ^ numInfPlaces E <
      ideleAbs a * (2 ^ (2 * numInfPlaces E)) ^ N) :
    ∃ ξ : E, ξ ≠ 0 ∧ ∃ b ∈ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)),
      a.val * (twoAtInfinity E ^ N).val * b = toAdele ξ := by sorry

open Pointwise in

lemma isCompact_setOf_le_ideleAbs_det {M : Set (Matrix n n (𝔸 E))} (hM : IsCompact M) {c : ℝ}
    (hc : 0 < c) : IsCompact {A : GL n (𝔸 E) | A.val ∈ M ∧ c ≤ ideleAbs A.det} := by sorry

lemma exists_compact_gram_entry {M : Set (GL n (𝔸 E))} {K : Set (Matrix n n (𝔸 E))}
    (hM : IsCompact M) (hK : IsCompact K) :
    ∃ B : Set (𝔸 E), IsCompact B ∧
      ∀ {J : Matrix n n E} {y : GL n (𝔸 E)} {x : n → ℤ} {Y : GL n E},
        y.valᴴ * J.map toAdele * y.val ∈ K → Y ∈ profileBases M x y → ∀ i j : n,
          (twoAtInfinity E ^ (-(x i + x j))).val * toAdele ((Y.valᴴ * J * Y.val) i j) ∈ B := by sorry

variable (E n) in

lemma exists_isCompact_profileBases :
    ∃ (M : Set (GL n (𝔸 E))) (c : ℤ), IsCompact M ∧
      ∀ y : GL n (𝔸 E), ∃ x : n → ℤ, ∃ Y ∈ profileBases M x y,
        1 ≤ ideleAbs y.det → ∑ i : n, x i ≤ c := by sorry

end New.Core

end CompactBases

section MahlerForms

open Matrix New Core Units Set

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

noncomputable abbrev finitePartGL (g : GL n (𝔸 E)) : GL n (𝔸f E) :=
  g.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))

noncomputable def formDual (J Y : GL n E) : GL n E := (star Y * J)⁻¹

variable (E) in

noncomputable def projectionOff (s : Finset n) : Matrix n n E :=
  diagonal fun i : n ↦ if i ∈ s then 0 else 1

noncomputable def formDualOff (J Y : GL n E) (s : Finset n) : Matrix n n E :=
  (formDual J Y).val * projectionOff E s

structure IsBoundedDualBasis (F : Set (Matrix n n E)) (C : Set (Matrix n n (𝔸 E)))
    (Cf : Set (GL n (𝔸f E))) (J : GL n E) (y : GL n (𝔸 E)) (Y : GL n E) (s : Finset n) :
    Prop where

  isotropic : ∀ i ∈ s, ∀ j ∈ s, (Y.valᴴ * J.val * Y.val) i j = 0

  gram_mem : (formDualOff J Y s)ᴴ * J.val * formDualOff J Y s ∈ F

  frame_mem : y⁻¹.val * (formDualOff J Y s).map toAdele ∈ C

  finitePart_mem : finitePartGL ((formDual J Y)⁻¹.map toAdele * y) ∈ Cf

lemma star_frame_mul_gram_eq_star_dyadicDiag_inv_mul (J Y : GL n E) (y : GL n (𝔸 E)) (x : n → ℤ) :
    star (y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹) * (star y * J.map toAdele * y) =
      star (dyadicDiag x : GL n (𝔸 E))⁻¹ * ((formDual J Y)⁻¹.map toAdele * y) := by sorry

lemma star_dyadicDiag_inv_mul_projectionOff (x : n → ℤ) (s : Finset n) :
    (star (dyadicDiag x : GL n (𝔸 E))⁻¹).val * (projectionOff E s).map toAdele =
      diagonal fun j : n ↦ if j ∈ s then 0 else (twoAtInfinity E ^ (-x j)).val := by sorry

lemma exists_isBoundedDualBasis {K : Set (GL n (𝔸 E))} (hK : IsCompact K) :
    ∃ (F : Set (Matrix n n E)) (C : Set (Matrix n n (𝔸 E))) (Cf : Set (GL n (𝔸f E))),
      F.Finite ∧ IsCompact C ∧ IsCompact Cf ∧
      ∀ (J : GL n E) (y : GL n (𝔸 E)), star y * J.map toAdele * y ∈ K →
        ∃ (Y : GL n E) (s : Finset n), IsBoundedDualBasis F C Cf J y Y s := by sorry

end New

end MahlerForms

section GroupMeasure

open MeasureTheory Measure NumberField

namespace New

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ}

instance instMeasurableMul₂G (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι] [IsCMField K] (t : ι → ℤˣ) : MeasurableMul₂ (G K t) := by sorry

instance instMeasurableInvG (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι] [IsCMField K] (t : ι → ℤˣ) : MeasurableInv (G K t) := by sorry

instance : (volume : Measure (G E s)).IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.Reduction.FiniteVolume.1555421502._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.FiniteVolume.1555421502._hygCtx._hyg.7", "inst._@.Lib.Adelic.Reduction.FiniteVolume.1555421502._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.FiniteVolume.1555421502._hygCtx._hyg.13", "inst._@.Lib.Adelic.Reduction.FiniteVolume.1555421502._hygCtx._hyg.16", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : SFinite (volume : Measure (G E s)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.Reduction.FiniteVolume.89828063._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.FiniteVolume.89828063._hygCtx._hyg.7", "inst._@.Lib.Adelic.Reduction.FiniteVolume.89828063._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.FiniteVolume.89828063._hygCtx._hyg.13", "inst._@.Lib.Adelic.Reduction.FiniteVolume.89828063._hygCtx._hyg.16", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable abbrev Space.quotMeasure {E : Type} [Field E] [CMType E]
    (V : Space E n s) : Measure (G E s) :=
  V.Γ.quotMeasure

end New

end GroupMeasure

namespace New

open NumberField Matrix MeasureTheory New.Core Set ENNReal Finset Fintype Function

section

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

omit [Fintype n] [DecidableEq n] in

lemma Core.eq_of_add_smul_eq_of_hermitian {θ : E} (hθ : IsUnit (θ - star θ))
    {S T S' T' : Matrix n n E} (hS : Sᴴ = S) (hT : Tᴴ = T) (hS' : S'ᴴ = S') (hT' : T'ᴴ = T')
    (h_eq : S + θ • T = S' + θ • T') : (S, T) = (S', T') := by sorry

lemma Core.encard_hermitian_le {B : Set (Matrix n n (𝔸 E))} (hB : IsCompact B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : n → ℤ,
      {T : Matrix n n E | Tᴴ = T ∧
          (of fun i j : n ↦ ↑(twoAtInfinity E ^ (-(x i + x j))) * toAdele (T i j)) ∈ B}.encard ≤
        C * ENNReal.ofReal ((2 ^ numInfPlaces E) ^ ∑ i : n, ∑ j : n, (x i + x j).toNat) := by sorry

lemma Space.ideleAbs_det_x : ideleAbs V.x.det = 1 := by sorry

variable (E n) in

def Core.unitBoxGL : Set (GL n (𝔸 E)) :=
  {A : GL n (𝔸 E) | A.val ∈ (Metric.closedBall 0 1 ×ˢ Ô E).matrix ∧ 1 ≤ ideleAbs A.det}

lemma Core.isCompact_unitBoxGL : IsCompact (unitBoxGL E n) := by sorry

open Pointwise in

lemma Core.two_pow_sq_le_encard_profileBases {M : Set (GL n (𝔸 E))} {x : n → ℤ}
    {y : GL n (𝔸 E)} {Y : GL n E} (hY : Y ∈ profileBases M x y) :
    (2 ^ (numInfPlaces E * ∑ p : n × n, (x p.1 - x p.2).toNat)) ^ 2 ≤
      ENNReal.ofReal (((2 * rootDiscr E) ^ numInfPlaces E) ^ card (n × n)) *
        (profileBases (M * unitBoxGL E n) x y).encard := by sorry

lemma Space.exists_isCompact_gram_entry_mem {M : Set (GL n (𝔸 E))} (hM : IsCompact M)
    (s : n → ℤˣ) : ∃ S : Set (𝔸 E), IsCompact S ∧
      ∀ (V : Space E n s) {x : n → ℤ} {Y : GL n E}, Y ∈ profileBases M x V.x →
        ∀ i j : n, (twoAtInfinity E ^ (-(x i + x j))).val * (Y.valᴴ * V.J * Y) i j ∈ S := by sorry

lemma Space.exists_perm_natAbs_add_le {M : Set (GL n (𝔸 E))} (hM : IsCompact M) (c : ℤ) :
    ∃ B : ℕ, ∀ (V : Space E n s) (x : n → ℤ) (Y : GL n E), Y ∈ profileBases M x V.x →
      ∑ i : n, x i ≤ c → ∃ σ : Equiv.Perm n, ∀ i : n, (x (σ i) + x i).natAbs ≤ B := by sorry

omit [DecidableEq n] in

lemma Core.sum_toNat_neg_add_le {m B : ℕ} (h_rank : Nonempty n → 2 * m < card n) {x : n → ℤ}
    {σ : Equiv.Perm n} (h_pair : ∀ i : n, (x (σ i) + x i).natAbs ≤ B) :
    4 * (m * ∑ i : n, (-x i).toNat) + 2 * ∑ i : n, ∑ j : n, (x i + x j).toNat +
      ∑ i : n, (x i).natAbs ≤
      4 * ∑ i : n, ∑ j : n, (x i - x j).toNat + 6 * ((card n + 1) ^ 2 * B) := by sorry

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

open Pointwise in

lemma Space.encard_profileBases_mul_le_lintegral {N : Set (GL n (𝔸 E))} {x : n → ℤ}
    {𝒯 : Set (Matrix n n E)} {A : Matrix n n E → G E s} {r : Matrix n n E → GL n E}
    {B : Set (G E s)} (hB : G.adeleMatrix ⁻¹' (Units.val '' (N * N⁻¹)) ⊆ B)
    (h_gram : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x, Z.valᴴ * V.J * Z.val ∈ 𝒯)
    (h_basis : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x,
      r (Z.valᴴ * V.J * Z.val) ∈ profileBases N x (V.move (A (Z.valᴴ * V.J * Z.val))).x)
    (h_gram_basis : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x,
      (r (Z.valᴴ * V.J * Z.val)).valᴴ * V.J * (r (Z.valᴴ * V.J * Z.val)).val =
        Z.valᴴ * V.J * Z.val)
    (w : ℝ≥0∞) (g : G E s) :
    (profileBases N x (V.move g).x).encard * w ≤
      ∫⁻ γ : V.Γ, ∑' T : 𝒯,
        ((fun h : G E s ↦ (A T)⁻¹ * h) ⁻¹' B).indicator (fun _ ↦ w) (γ • g) ∂.count := by sorry

open Pointwise in

lemma Space.lintegral_ne_top_of_le_encard_profileBases {N : Set (GL n (𝔸 E))} (hN : IsCompact N)
    {ω : (n → ℤ) → ℝ≥0∞}
    (hω : ∑' x : n → ℤ, 2 ^ (numInfPlaces E * ∑ i : n, ∑ j : n, (x i + x j).toNat) * ω x ≠ ∞)
    {f : G E s → ℝ≥0∞}
    (hf : ∀ g : G E s, ∃ x : n → ℤ, f g ≤ (profileBases N x (V.move g).x).encard * ω x) :
    ∫⁻ g : G E s, f g ∂V.quotMeasure ≠ ∞ := by sorry

lemma Space.exists_encard_le_of_mem_profileBases {t : Type*} [Fintype t] {M : Set (GL n (𝔸 E))}
    (hM : IsCompact M) {Ω : Set (Matrix n t (𝔸 E))} (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {g : G E s} {x : n → ℤ} {Y : GL n E}, Y ∈ profileBases M x (V.move g).x →
      {ξ : Matrix n t E | (V.toRatCoords g).val⁻¹.val * ξ.map toAdele ∈ Ω}.encard ≤
        C * (2 ^ (numInfPlaces E * ∑ p : t × n, (-x p.2).toNat)) ^ 2 := by sorry

open Pointwise in

lemma Space.lintegral_encard_ne_top {t : Type*} [Fintype t] {Ω : Set (Matrix n t (𝔸 E))}
    (hΩ : IsCompact Ω) (h_rank : Nonempty n → 2 * card t < card n) :
    ∫⁻ g : G E s, {ξ : Matrix n t E | (V.toRatCoords g).val⁻¹.val * ξ.map toAdele ∈ Ω}.encard
      ∂V.quotMeasure ≠ ⊤ := by sorry

instance Space.isFiniteMeasure_quotMeasure : IsFiniteMeasure V.quotMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.Reduction.FiniteVolume.3230465225._hygCtx._hyg.4", "inst._@.Lib.Adelic.Reduction.FiniteVolume.3230465225._hygCtx._hyg.7", "inst._@.Lib.Adelic.Reduction.FiniteVolume.3230465225._hygCtx._hyg.10", "inst._@.Lib.Adelic.Reduction.FiniteVolume.3230465225._hygCtx._hyg.13", "s", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New
