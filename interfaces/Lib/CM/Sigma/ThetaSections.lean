import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.NumberTheory.SUnitsAndClassNumber

section CurveTheta

open Complex PeriodPair ComplexConjugate Set

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {z : ℂ}

instance isAppellHumbert_multiplier : IsAppellHumbert C.hermitianForm C.multiplier := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "C"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma theta_mem : C.θ ∈ C.sections 1 := by sorry

@[fun_prop]
lemma differentiable_theta : Differentiable ℂ C.θ := by sorry

@[simp]
lemma theta_zero : C.θ 0 = 1 := by sorry

@[simp]
lemma theta_eq_zero_iff : C.θ z = 0 ↔ z + C.t ∈ C.Λ := by sorry

lemma deriv_θ_ne_zero (hz : z + C.t ∈ C.Λ) : deriv C.θ z ≠ 0 := by sorry

lemma twistedTranslate_theta_of_mem {l : ℂ} (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 l C.θ = C.multiplier l • C.θ := by sorry

lemma mem_sections_iff_twistedTranslate {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔
      Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, C.twistedTranslate n l F = C.multiplier l ^ n • F := by sorry

lemma multiplier_eq_neg_sigmaSign (hz : z ∈ C.Λ) :
    C.multiplier z = -sigmaSign C.periodPair (C.t + C.t + z) := by sorry

lemma twistedTranslate_theta_eq_neg_iff {l : ℂ} (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 l C.θ = -C.θ ↔ l / 2 - C.t ∈ C.Λ := by sorry

lemma sigma_add_two_t (z : ℂ) :
    C.σ (z + (C.t + C.t)) =
      -cexp (2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t) * C.σ z := by sorry

@[simp]
lemma theta_neg (z : ℂ) : C.θ (-z) = C.θ z := by sorry

lemma theta_sq (hz : z ∉ C.Λ) : C.θ z ^ 2 = (℘[C.periodPair] z - ℘[C.periodPair] C.t) * C.σ z ^
  2 := by sorry

lemma g₃_eq : C.g₃ = 4 * ℘[C.periodPair] C.t ^ 3 - C.g₂ * ℘[C.periodPair] C.t := by sorry

lemma disc_eq : C.g₂ ^ 3 - 27 * C.g₃ ^ 2 = C.a₁ ^ 4 - 64 := by sorry

lemma translatedX_add_of_mem (z : ℂ) {l : ℂ} (hl : l ∈ C.Λ) :
    C.translatedX (z + l) = C.translatedX z := by sorry

lemma translatedX_neg (z : ℂ) : C.translatedX (-z) = C.translatedX z := by sorry

@[simp]
lemma deriv_translatedX (z : ℂ) :
    deriv C.translatedX z = 2 * C.translatedY z + C.a₁ * C.translatedX z := by sorry

lemma deriv_translatedY_eq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedY z = 1 + 3 * C.translatedX z ^ 2 - C.a₁ * C.translatedY z := by sorry

lemma deriv_translatedX_sq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedX z ^ 2 =
      C.translatedX z * (4 * C.translatedX z ^ 2 + C.a₁ ^ 2 * C.translatedX z + 4) := by sorry

lemma weierstrass_equation (hz : z + C.t ∉ C.Λ) :
    C.translatedY z ^ 2 + C.a₁ * C.translatedX z * C.translatedY z =
      C.translatedX z ^ 3 + C.translatedX z := by sorry

lemma theta_add_mul_theta_sub (hz : z + C.t ∉ C.Λ) (w : ℂ) :
    C.θ (z + w) * C.θ (z - w) = C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2) := by sorry

@[fun_prop]
lemma analyticAt_translatedX_zero : AnalyticAt ℂ C.translatedX 0 := by sorry

@[fun_prop]
lemma analyticAt_translatedY_zero : AnalyticAt ℂ C.translatedY 0 := by sorry

@[simp]
lemma deriv_translatedY_zero : deriv C.translatedY 0 = 1 := by sorry

lemma exists_mul_sigma_sq_eq_translatedX_mul_theta_sq :
    ∃ K : ℂ, ∀ z : ℂ, z + C.t ∉ C.Λ → K * C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by sorry

lemma isOpen_setOf_add_t_notMem : IsOpen {w : ℂ | w + C.t ∉ C.Λ} := by sorry

lemma mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq {K : ℂ}
    (hK : ∀ w : ℂ, w + C.t ∉ C.Λ → K * C.σ w ^ 2 = C.translatedX w * C.θ w ^ 2)
    {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    K * (2 * C.σ z * deriv C.σ z) =
      (2 * C.translatedY z + C.a₁ * C.translatedX z) * C.θ z ^ 2 +
        C.translatedX z * (2 * C.θ z * deriv C.θ z) := by sorry

lemma sigma_sq_eq_translatedX_mul_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by sorry

lemma translatedX_mul_translatedX_add_t {z : ℂ} (hz : z ∉ C.Λ) (hzt : z + C.t ∉ C.Λ) :
    C.translatedX z * C.translatedX (z + C.t) = 1 := by sorry

lemma translatedYThetaCube_eq_translatedY_mul_theta_cube {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 := by sorry

lemma sigma_sq_eq_and_translatedYThetaCube_eq (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 ∧
      C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 := by sorry

lemma translatedYThetaCube_sq_add (z : ℂ) :
    C.translatedYThetaCube z ^ 2 + C.a₁ * C.σ z ^ 2 * C.θ z * C.translatedYThetaCube z =
      C.σ z ^ 6 + C.σ z ^ 2 * C.θ z ^ 4 := by sorry

lemma hermitianForm_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (u v : ℂ) :
    C'.hermitianForm (a * u) (a * v) = N * C.hermitianForm u v := by sorry

lemma twistedTranslate_comp_isogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.twistedTranslate (n * N) u (fun z : ℂ ↦ G (a * z)) =
      fun z : ℂ ↦ C'.twistedTranslate n (a * u) G (a * z) := by sorry

variable [PrimeSevenModEight d]

lemma multiplier_quadGen_mul {a : ℂ} (ha : a = quadGen d ∨ a = conj (quadGen d)) (hz : z ∈ C.Λ) :
    C.multiplier (a * z) = 1 := by sorry

lemma mul_mem_or_mul_sub_t_mem (hz_quadGen : z = quadGen d ∨ z = conj (quadGen d)) (x : ℂ)
    (hx : x + x ∈ C.Λ) : z * x ∈ C.Λ ∨ z * (x - C.t) ∈ C.Λ := by sorry

lemma multiplier_eq_canonicalMultiplier (hz : z ∈ C.Λ) :
    C.multiplier z = ThetaTori.canonicalMultiplier C.hermitianForm (conj (quadGen d) • 1) z := by sorry

theorem exists_int_twistedTranslate_theta_eq_neg_one_zpow {l : ℂ} (hl : l ∈ C.Λ) :
    ∃ n : ℤ, (n : ℝ) = ‖l‖ ^ 2 * √(d : ℝ) / (2 * C.area) ∧
      C.twistedTranslate 1 l C.θ = (-1 : ℂ) ^ n • C.θ := by sorry

lemma multiplier_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {l : ℂ} (hl : l ∈ C.Λ) :
    C'.multiplier (a * l) = C.multiplier l ^ N := by sorry

lemma comp_mul_mem_sections {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {k : ℕ} {g : ℂ → ℂ} (hg : g ∈ C'.sections k) :
    (fun z : ℂ ↦ g (a * z)) ∈ C.sections (k * N) := by sorry

end New.CMLattice

end CurveTheta

namespace New.CMLattice

open Submodule Complex ComplexConjugate Function IsAppellHumbert

variable {d : ℕ} (C : CMLattice d)

lemma mem_sections_iff {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔ Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, ∀ z : ℂ, F (z + l) =
        (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * F z := by sorry

lemma deriv_add_of_mem_sections {n : ℕ} {F : ℂ → ℂ} (hF : F ∈ C.sections n) {l z : ℂ}
    (hl : l ∈ C.Λ) (hz : F z = 0) :
    deriv F (z + l) =
      (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * deriv F z := by sorry

@[simp]
abbrev monomialDeg (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 * 2 + x.2.2 * 3

@[local simp]
noncomputable def monomialSection (x : ℕ × ℕ × ℕ) : ℂ → ℂ :=
  C.θ ^ x.1 * ((C.σ ^ 2) ^ x.2.1 * C.translatedYThetaCube ^ x.2.2)

@[fun_prop]
lemma differentiable_monomialSection (e : ℕ × ℕ × ℕ) : Differentiable ℂ (C.monomialSection e) := by sorry

lemma monomialSection_eq (e : ℕ × ℕ × ℕ) (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.monomialSection e z =
      C.θ z ^ monomialDeg e * (C.translatedX z ^ e.2.1 * C.translatedY z ^ e.2.2) := by sorry

lemma monomialSection_mem (e : ℕ × ℕ × ℕ) : C.monomialSection e ∈ C.sections (monomialDeg e) := by sorry

lemma sections_zero_le_const : C.sections 0 ≤ 1 := by sorry

lemma deriv_twistedTranslate_theta_comp_mul_ne_zero (u : ℂ) {a z : ℂ} (ha : a ≠ 0)
    (hz : C.twistedTranslate 1 u C.θ (a * z) = 0) :
    deriv (fun w : ℂ ↦ C.twistedTranslate 1 u C.θ (a * w)) z ≠ 0 := by sorry

lemma differentiable_ite_deriv_div_deriv {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h_simple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0)
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) :
    Differentiable ℂ fun z : ℂ ↦ if g z = 0 then deriv f z / deriv g z else f z / g z := by sorry

lemma exists_mul_eq_of_mem_sections {e : ℕ} (D : CMLattice e) (u : ℂ) {m k : ℕ}
    {S : Submodule ℂ (ℂ → ℂ)} {f g : ℂ → ℂ} {a : ℂ} (hS : C.sections k ≤ S) (hg : g ∈ C.sections m)
    (hf : f ∈ C.sections (m + k)) (ha : a ≠ 0)
    (hg_eq : g = fun z : ℂ ↦ D.twistedTranslate 1 u D.θ (a * z))
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) : ∃ c ∈ S, c * g = f := by sorry

lemma monomialSection_neg_t_ne_zero (b c : ℕ) : C.monomialSection (0, b, c) (-C.t) ≠ 0 := by sorry

def spanningExponents (m : ℕ) : Set (ℕ × ℕ × ℕ) := {e : ℕ × ℕ × ℕ | e.2.2 ≤ 1 ∧ monomialDeg e = m}

@[simp]
lemma mk_mem_spanningExponents {a b c m : ℕ} :
    (a, b, c) ∈ spanningExponents m ↔ c ≤ 1 ∧ monomialDeg (a, b, c) = m := by sorry

lemma mul_theta_mem_span_monomialSection {m : ℕ} {q : ℂ → ℂ}
    (hq : q ∈ span ℂ (C.monomialSection '' spanningExponents m)) :
    q * C.θ ∈ span ℂ (C.monomialSection '' spanningExponents (m + 1)) := by sorry

lemma sections_le_span_monomialSection (m : ℕ) :
    C.sections m ≤ span ℂ (C.monomialSection '' spanningExponents m) := by sorry

lemma twistedTranslate_comp_mem [PrimeSevenModEight d] {δ u : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C.periodPair (conj δ) N) (hu : δ * u ∈ C.Λ) :
    (fun z : ℂ ↦ C.twistedTranslate 1 u C.θ (conj δ * z)) ∈ C.sections N := by sorry

end New.CMLattice

section FormalCurve

open PowerSeries

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K)

@[simp ↓]
lemma constantCoeff_taylorVia (f : ℂ → ℂ) : constantCoeff (taylorVia ι f) = ι (f 0) := by sorry

lemma derivative_taylorVia [CharZero K]
    (f : ℂ → ℂ) : d⁄dX (taylorVia ι f) = taylorVia ι (deriv f) := by sorry

lemma taylorAtZero_congr {f g : ℂ → ℂ} (hfg : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = g z) :
    taylorAtZero f = taylorAtZero g := by sorry

lemma taylorAtZero_monomialSection_eq (e : ℕ × ℕ × ℕ) :
    taylorAtZero (C.monomialSection e) = taylorAtZero C.θ ^ monomialDeg e *
      (taylorAtZero C.translatedX ^ e.2.1 * taylorAtZero C.translatedY ^ e.2.2) := by sorry

lemma taylorVia_curve_eq :
    taylorVia ι C.translatedY ^ 2 +
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX * taylorVia ι C.translatedY =
      taylorVia ι C.translatedX ^ 3 + taylorVia ι C.translatedX := by sorry

variable [CharZero K]

@[simp]
lemma derivative_taylorVia_translatedX :
    d⁄dX (taylorVia ι C.translatedX) =
      2 * taylorVia ι C.translatedY + PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX := by sorry

@[simp]
lemma derivative_taylorVia_translatedY :
    d⁄dX (taylorVia ι C.translatedY) =
      1 + 3 * taylorVia ι C.translatedX ^ 2 -
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedY := by sorry

end New.CMLattice

end FormalCurve
