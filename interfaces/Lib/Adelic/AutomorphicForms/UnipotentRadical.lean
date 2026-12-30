import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.DiscreteSeries.CuspKernel

section Cuspidal

open Subgroup MeasureTheory Matrix Real Set Norms.L2Operator Metric NumberField

namespace New

theorem mk_one_mem_dilationGroup_iff {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {J : Matrix n n R} {A : Matrix n m R} {x : U J} :
    (x, 1) ∈ dilationGroup A ↔ (x : Matrix n n R) * A = A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (x * v)) = wᴴ * (J * v) := by sorry

noncomputable def unipotentRadical {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (s : n → ℤˣ) (a : Matrix n n (𝔸 E)) : Subgroup (G E s) :=
  (dilationGroup (m := n) a).comap (G.toUnitary.toMonoidHom.prod 1)

section Radical

theorem conjTranspose_map_evalInf_mul_signMatrix_mul {E n : Type*} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (w : InfinitePlace E) (x y : Matrix n n (𝔸 E)) :
    (x.map (evalInf w))ᴴ * (signMatrix s * y.map (evalInf w)) =
      (xᴴ * (stdForm E s * y)).map (evalInf w) := by sorry

variable {E n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {a : Matrix n n (𝔸 E)}

theorem mem_unipotentRadical_iff {g : G E s} :
    g ∈ unipotentRadical s a ↔ g.adeleMatrix * a = a ∧
      ∀ v u : Matrix n n (𝔸 E), aᴴ * (stdForm E s * v) = 0 → aᴴ * (stdForm E s * u) = 0 →
        uᴴ * (stdForm E s * (g.adeleMatrix * v)) = uᴴ * (stdForm E s * v) := by sorry

instance isClosed_unipotentRadical (a : Matrix n n (𝔸 E)) :
    IsClosed (unipotentRadical s a : Set (G E s)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "s", "inst._@.Lib.Adelic.AutomorphicForms.UnipotentRadical.940695245._hygCtx._hyg.12", "inst._@.Lib.Adelic.AutomorphicForms.UnipotentRadical.940695245._hygCtx._hyg.15", "inst._@.Lib.Adelic.AutomorphicForms.UnipotentRadical.940695245._hygCtx._hyg.18", "inst._@.Lib.Adelic.AutomorphicForms.UnipotentRadical.940695245._hygCtx._hyg.21", "a"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem mk_one_mem_unipotentRadical {r : GInf E s}
    (hr : ∀ w : InfinitePlace E, (r w, 1) ∈ dilationGroup (m := n) (a.map (evalInf w))) :
    ((r, 1) : G E s) ∈ unipotentRadical s a := by sorry

end Radical

section Height

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {A : Matrix n n ℂ}

theorem coe_uSign_mul_ne_zero (hA : A ≠ 0) (z : USign s) : (z : Matrix n n ℂ) * A ≠ 0 := by sorry

theorem abs_log_norm_inv_mul_sub_le (hA : A ≠ 0) (x y : USign s) :
    |log ‖(((x * y)⁻¹ : USign s) : Matrix n n ℂ) * A‖ -
      log ‖((x⁻¹ : USign s) : Matrix n n ℂ) * A‖| ≤ ‖(y : Matrix n n ℂ)‖ := by sorry

theorem log_norm_inv_mul_of_mem_dilationGroup (hA : A ≠ 0) {r : USign s} {c : ℂˣ}
    (hr : (r, c) ∈ dilationGroup (m := n) A) (x : USign s) :
    log ‖(((r * x)⁻¹ : USign s) : Matrix n n ℂ) * A‖ =
      -log ‖(c : ℂ)‖ + log ‖((x⁻¹ : USign s) : Matrix n n ℂ) * A‖ := by sorry

end Height

theorem IsCuspKernel.integral_mul_eq_zero {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {B : ℕ} {e : GInf E s → ℂ} (he : IsCuspKernel B e)
    {A : InfinitePlace E → Matrix n n ℂ}
    (hA_iso : ∀ w : InfinitePlace E, (A w)ᴴ * (signMatrix s * A w) = 0)
    (hA_ne : ∀ w : InfinitePlace E, A w ≠ 0) (Ψ : BoundedContinuousFunction (GInf E s) ℂ)
    (hΨ : ∀ r : GInf E s, (∀ w : InfinitePlace E, (r w, 1) ∈ dilationGroup (m := n) (A w)) →
      ∀ x : GInf E s, Ψ (r * x) = Ψ x)
    (y : GInf E s) : ∫ x : GInf E s, e x * Ψ (y * x) = 0 := by sorry

namespace Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  (W : Space E n s) {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ} {a : Matrix n n (𝔸 E)} {g : G E s}
  {C : ℝ}

theorem integral_unipotentRadical_eq_zero (he : IsCuspKernel B e)
    (ha_iso : aᴴ * (stdForm E s * a) = 0) (ha_ne : ∀ w : InfinitePlace E, a.map (evalInf w) ≠ 0)
    (h_fin : IsFiniteMeasure ((W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar))
    (h_cont : Continuous F) (hC : ∀ x : G E s, ‖F x‖ ≤ C) (h_fix : realConv e F = F)
    (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft fun x : G E s ↦ F (g * x)) (y : GInf E s) :
    ∫ v : unipotentRadical s a, F (g * ((v : G E s) * (y, 1)))
      ∂(W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar = 0 := by sorry

omit [Nonempty n] in

theorem isFiniteMeasure_quotMeasure_of_isCompact {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K) :
    IsFiniteMeasure ((W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar) := by sorry

omit [Nonempty n] in

theorem norm_le_of_integral_eq_zero {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K)
    {f : G E s → ℂ} (h_cont : Continuous f) (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft f)
    (h_zero : ∫ v : unipotentRadical s a, f v
      ∂(W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar = 0)
    {c : ℂ} {D : ℝ} (hD : ∀ x ∈ K, dist (f x) c ≤ D) : ‖c‖ ≤ D := by sorry

theorem norm_le_of_dist_le (he : IsCuspKernel B e) (ha_iso : aᴴ * (stdForm E s * a) = 0)
    (ha_ne : ∀ w : InfinitePlace E, a.map (evalInf w) ≠ 0) {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K)
    (h_cont : Continuous F) (hC : ∀ x : G E s, ‖F x‖ ≤ C) (h_fix : realConv e F = F)
    (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft fun x : G E s ↦ F (g * x)) (y : GInf E s)
    {D : ℝ} (hD : ∀ x ∈ K, dist (F (g * (x * (y, 1)))) (F (g * (y, 1))) ≤ D) :
    ‖F (g * (y, 1))‖ ≤ D := by sorry

end Space

end New

end Cuspidal

section UnipotentReduction

open RightActions RingHom Matrix Norms.L2Operator Subgroup

namespace New.Reduction

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
  {J a y e : Matrix n n R}

noncomputable def radicalElem (J T : Matrix n n R) : Matrix n n R :=
  1 + 2 * ((T - Tᴴ - Tᴴ * J * T) * J)

attribute [scoped simp] radicalElem

lemma form_mul_eq_zero (hJ : Jᴴ = J) {w : Matrix n n R} (hw : aᴴ * (J * w) = 0)
    (z : Matrix n n R) : aᴴ * (J * (w * z)) = 0 ∧ wᴴ * (J * (a * z)) = 0 := by sorry

lemma gram_radicalElem (hJ : Jᴴ = J) (ha : aᴴ * (J * a) = 0) {w : Matrix n n R}
    (hw : aᴴ * (J * w) = 0) : (radicalElem J (w * aᴴ))ᴴ * J * radicalElem J (w * aᴴ) = J := by sorry

lemma mem_dilationGroup_of_eq_radicalElem (hJ : Jᴴ = J) (ha : aᴴ * (J * a) = 0)
    {w : Matrix n n R} (hw : aᴴ * (J * w) = 0) {x : U J}
    (hx : (x : Matrix n n R) = radicalElem J (w * aᴴ)) : (x, 1) ∈ dilationGroup a := by sorry

lemma radicalElem_mul (hJ : Jᴴ = J) (ha : aᴴ * (J * a) = 0) {w z : Matrix n n R}
    (hw : aᴴ * (J * w) = 0) (hz : aᴴ * (J * z) = 0) :
    radicalElem J (w * aᴴ) * radicalElem J (z * aᴴ) =
      radicalElem J ((w + z - a * (wᴴ * J * z)) * aᴴ) := by sorry

lemma eq_radicalElem_of_mem_dilationGroup {u : U J} (hu : (u, 1) ∈ dilationGroup a)
    (hJ : Jᴴ = J) (hJ_unit : IsUnit J) {b : Matrix n n R} (ha : aᴴ * (J * a) = 0)
    (hy : aᴴ * (J * y) = 0) (h_split : y * e + 2 * b * aᴴ * J = 1) :
    (u : Matrix n n R) = radicalElem J (y * (e * (u - 1 - a * bᴴ * J * u) * b) * aᴴ) := by sorry

lemma exists_radicalElem_mul_eq {u : U J} (hu : (u, 1) ∈ dilationGroup a) (hJ : Jᴴ = J)
    (hJ_unit : IsUnit J) (b s : Matrix n n R) (r : Matrix n n R → Matrix n n R)
    (ha : aᴴ * (J * a) = 0) (hy : aᴴ * (J * y) = 0) (h_split : y * e + 2 * b * s * aᴴ * J = 1) :
    ∃ (c d : Matrix n n R) (x : U J),
      (x : Matrix n n R) = radicalElem J ((a * r d - y * r c) * s * aᴴ) ∧
      (x, 1) ∈ dilationGroup a ∧
      (x : Matrix n n R) * (u : Matrix n n R) =
        radicalElem J ((y * (c - r c) - a * (d - r d)) * s * aᴴ) := by sorry

variable {E : Type*} [Field E] [CMType E]

def IsIntBounded (r : ℝ) (a : Matrix n n (𝔸 E)) : Prop :=
  (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).mapMatrix a ∈ (Ô E).matrix ∧
    ∀ w : NumberField.InfinitePlace E, ‖(evalInf w).mapMatrix a‖ ≤ r

variable {r : ℝ} {a b : Matrix n n (𝔸 E)} {t : ℝ}

lemma IsIntBounded.star (ha : IsIntBounded r a) : IsIntBounded r aᴴ := by sorry

lemma IsIntBounded.nsmul (ha : IsIntBounded r a) (M : ℕ) : IsIntBounded (M * r) (M • a) := by sorry

lemma IsIntBounded.mul (ha : IsIntBounded r a) (hb : IsIntBounded t b) :
    IsIntBounded (r * t) (a * b) := by sorry

lemma IsIntBounded.sub (ha : IsIntBounded r a) (hb : IsIntBounded t b) :
    IsIntBounded (r + t) (a - b) := by sorry

end New.Reduction

end UnipotentReduction
