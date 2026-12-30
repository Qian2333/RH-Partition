import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.Shimura.ComplexTheta.DimensionFormula

noncomputable section

section SigmaFunction

open Complex ComplexConjugate Module Basis PeriodPair Submodule New AddSubgroup Set IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

lemma PeriodPair.eq_of_eq_off_lattice (t : ℂ) (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + t ∉ L.lattice → f z = g z) :
    ∀ z : ℂ, f z = g z := by sorry

def PeriodPair.area : ℝ := |(conj L.ω₁ * L.ω₂).im|

def PeriodPair.hermitianForm : ThetaTori.LatticeForm L.lattice :=
  (Real.pi / L.area) • (ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ ∘L conjCLE

@[simp] def PeriodPair.IsIsogeny (M : PeriodPair) (a : ℂ) (N : ℕ) : Prop :=
  (∀ x ∈ L.lattice, a * x ∈ M.lattice) ∧ a * conj a * L.area = N * M.area

namespace New

@[simp]
lemma area_pos : 0 < L.area := by sorry

open scoped Classical in

def sigmaSign (w : ℂ) : ℂ := if w / 2 ∈ L.lattice then 1 else -1

lemma sigmaSign_neg (w : ℂ) : sigmaSign L (-w) = sigmaSign L w := by sorry

@[simp] lemma hermitianForm_apply (l z : ℂ) :
    L.hermitianForm l z = Real.pi / L.area * (z * conj l) := by sorry

lemma two_nsmul_hermitianForm_apply (l z : ℂ) :
    (2 • L.hermitianForm) l z = 2 * L.hermitianForm l z := by sorry

lemma riemannForm_hermitianForm (u v : ℂ) :
    L.hermitianForm.riemannForm u v = (conj u * v).im / L.area := by sorry

lemma exists_riemannForm_periods_eq_sign :
    ∃ k ∈ ([1, -1] : List ℤ), L.hermitianForm.riemannForm L.ω₁ L.ω₂ = k := by sorry

lemma half_mem_lattice_iff_even (m n : ℤ) :
    (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧ Even n := by sorry

variable {L}

open scoped Classical in

instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["L"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_isIsogeny_of_mul_mem_lattice {M : PeriodPair} {a : ℂ}
    (ha : ∀ x ∈ L.lattice, a * x ∈ M.lattice) : ∃ N : ℕ, L.IsIsogeny M a N := by sorry

instance : IsPosRiemann L.hermitianForm := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["L"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma riemannForm_periods_mul_eq_sub (L : PeriodPair) (w : ℂ) :
    (L.hermitianForm.riemannForm L.ω₁ L.ω₂ : ℂ) * w =
      L.hermitianForm.riemannForm w L.ω₂ * L.ω₁ - L.hermitianForm.riemannForm w L.ω₁ * L.ω₂ := by sorry

lemma addSubgroupOf_dualLattice_nsmul_eq_range (L : PeriodPair) (m : ℕ) [NeZero m] :
    L.lattice.toAddSubgroup.addSubgroupOf (m • L.hermitianForm).dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom m :
        (m • L.hermitianForm).dualLattice →+ (m • L.hermitianForm).dualLattice).range := by sorry

lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
    finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m := by sorry

open scoped Classical in

def _root_.PeriodPair.weierstrassPMulSq (L : PeriodPair) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then deriv f z ^ 2 else ℘[L] z * f z ^ 2

lemma _root_.PeriodPair.weierstrassPMulSq_of_mem {z : ℂ} (hz : z ∈ L.lattice) :
    L.weierstrassPMulSq f z = deriv f z ^ 2 := by sorry

lemma _root_.PeriodPair.weierstrassPMulSq_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassPMulSq f z = ℘[L] z * f z ^ 2 := by sorry

lemma differentiable_weierstrassPMulSq (f_diff : Differentiable ℂ f)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    Differentiable ℂ (L.weierstrassPMulSq f) := by sorry

lemma theta_eq_zero_of_mem_lattice (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0)
    {l : ℂ} (hl : l ∈ L.lattice) : f l = 0 := by sorry

lemma weierstrassPMulSq_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0) :
    L.weierstrassPMulSq f ∈ (2 • L.hermitianForm).thetaSpace (χ ^ 2) := by sorry

lemma linearIndependent_sq_weierstrassPMulSq (f_diff : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    LinearIndependent ℂ ![f ^ 2, L.weierstrassPMulSq f] := by sorry

lemma IsAppellHumbert.thetaSpace_two_eq_span_pair [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} := by sorry

lemma IsAppellHumbert.weierstrassPMulSq_ne_zero [h : IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : f z = 0) : L.weierstrassPMulSq f z ≠ 0 := by sorry

lemma IsAppellHumbert.theta_eq_zero_iff_mem_lattice [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ} :
    f z = 0 ↔ z ∈ L.lattice := by sorry

lemma IsAppellHumbert.deriv_theta_ne_zero [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : z ∈ L.lattice) : deriv f z ≠ 0 := by sorry

lemma IsAppellHumbert.thetaSpace_two_eq_span [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (∀ z : ℂ, f z = 0 ↔ z ∈ L.lattice) ∧
    (∀ z ∈ L.lattice, deriv f z ≠ 0) ∧
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} := by sorry

lemma comp_neg_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) :
    (fun z : ℂ ↦ f (-z)) ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by sorry

lemma theta_half_period_eq_neg (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) (m : ℤ) :
    f ((m * L.ω₁ + L.ω₂) / 2) = -f (-((m * L.ω₁ + L.ω₂) / 2)) := by sorry

lemma not_even_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) : ¬ Function.Even f := by sorry

lemma sub_comp_neg_ne_zero_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) :
    (f - fun z : ℂ ↦ f (-z)) ≠ 0 := by sorry

lemma exists_odd_mem_thetaSpace_deriv_eq_one :
    ∃ f ∈ L.hermitianForm.thetaSpace (sigmaSign L), Function.Odd f ∧ deriv f 0 = 1 := by sorry

def _root_.PeriodPair.σ (L : PeriodPair) : ℂ → ℂ :=
  (exists_odd_mem_thetaSpace_deriv_eq_one (L := L)).choose

lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by sorry

lemma sigma_add_of_mem_lattice {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.σ (z + l) = sigmaSign L l * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * L.σ z := by sorry

@[fun_prop]
lemma differentiable_sigma : Differentiable ℂ L.σ := by sorry

@[simp]
lemma sigma_neg (z : ℂ) : L.σ (-z) = -L.σ z := by sorry

@[simp] lemma sigma_apply_zero : L.σ 0 = 0 := by sorry

@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1 := by sorry

lemma _root_.PeriodPair.sigma_ne_zero : L.σ ≠ 0 := by sorry

@[simp] lemma sigma_eq_zero_iff {z : ℂ} : L.σ z = 0 ↔ z ∈ L.lattice := by sorry

lemma deriv_sigma_ne_zero {z : ℂ} (hz : z ∈ L.lattice) : deriv L.σ z ≠ 0 := by sorry

lemma thetaSpace_two_eq_span_sigma :
    (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) =
      span ℂ {L.weierstrassPMulSq L.σ, L.σ ^ 2} := by sorry

lemma sigma_add_mul_sigma_sub_mem_thetaSpace (v : ℂ) :
    (fun z : ℂ ↦ L.σ (z + v) * L.σ (z - v)) ∈
      (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) := by sorry

lemma sigma_add_mul_sigma_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.σ (u + v) * L.σ (u - v) = (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by sorry

end New

end SigmaFunction

section WeierstrassP

open PeriodPair Set Submodule New IsAppellHumbert

lemma PeriodPair.exists_weierstrassP_eq_of_cubic (L : PeriodPair) (x y : ℂ)
    (h_cubic : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by sorry

@[fun_prop]
lemma New.analyticAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] z := by sorry

@[fun_prop]
lemma New.analyticAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] z := by sorry

lemma New.sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by sorry

lemma New.derivWeierstrassP_eq_zero_iff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ z + z ∈ L.lattice := by sorry

lemma New.deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by sorry

end WeierstrassP

section CMLatticeDefs

open Complex PeriodPair ComplexConjugate NumberField

namespace New

def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

abbrev taylorVia {K : Type*} [Semiring K] (ι : ℂ →+* K) (f : ℂ → ℂ) : PowerSeries K :=
  (taylorAtZero f).map ι

def linearSeries {ι R : Type*} [Fintype ι] [CommSemiring R] (c : ι → R) : MvPowerSeries ι R :=
  ∑ i : ι, c i • MvPowerSeries.X i

def quadGen (d : ℕ) : ℂ := (1 + I * √d) / 2

def quadInt (d : ℕ) : Subring ℂ :=
  ((algebraMap (QuadField d) ℂ).comp (algebraMap (𝓞 (QuadField d)) (QuadField d))).range

structure CMLattice (d : ℕ) extends periodPair : PeriodPair where

  t : ℂ

  a₁ : ℂ

  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4

  mul_mem_of_quadInt [NeZero d] {a : ℂ} :
      a ∈ quadInt d → ∀ ⦃x : ℂ⦄, x ∈ periodPair.lattice → a * x ∈ periodPair.lattice

  two_t_mem : t + t ∈ periodPair.lattice

  t_notMem : t ∉ periodPair.lattice

  quadGen_mul_t_notMem [NeZero d] :
      quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice

  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

abbrev Λ : Submodule ℤ ℂ := C.lattice

abbrev twistedTranslate (y : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := (m • C.hermitianForm).thetaShift y f

def multiplier (l : ℂ) : ℂ := sigmaSign C.periodPair l * C.hermitianForm.riemannPhase l C.t

abbrev sections : Submodule ℂ (ℂ → ℂ) := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

def θ (z : ℂ) : ℂ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

def translatedX (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t

def translatedY (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2

def translatedYThetaCube : ℂ → ℂ := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

@[simp]
lemma translatedY_zero : C.translatedY 0 = 0 := by sorry

end CMLattice

end New

end CMLatticeDefs

section LatticeInvariants

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PeriodPair Real Complex
open scoped MatrixGroups

namespace New

lemma area_eq_norm_sq_mul_abs_im (L : PeriodPair) :
    L.area = ‖L.ω₂‖ ^ 2 * |(L.ω₁ * L.ω₂⁻¹).im| := by sorry

lemma riemannZeta_six_eq : riemannZeta 6 = π ^ 6 / 945 := by sorry

lemma exists_lattice_eq_mul_tau (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im := by sorry

lemma G_eq_riemannZeta_mul_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = 2 * riemannZeta k * E hk τ / a ^ k := by sorry

lemma g₂_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ = (2 * π / a) ^ 4 * E₄ τ / 12 := by sorry

lemma g₃_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₃ = (2 * π / a) ^ 6 * E₆ τ / 216 := by sorry

lemma g₂_pow_three_sub_g₃_sq_eq_discriminant {L : PeriodPair} {a : ℂ} {τ : ℍ}
    {e : ℤ × ℤ ≃ L.lattice} (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ := by sorry

lemma weierstrass_disc_ne_zero (L : PeriodPair) : g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0 := by sorry

lemma exists_g₂_g₃_eq_pow_mul_eisenstein (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    ∃ L : PeriodPair, g₂ L = w ^ 4 * E₄ τ / 12 ∧ g₃ L = w ^ 6 * E₆ τ / 216 := by sorry

lemma exists_lattice_of_E₄_cube_mul_eq {a b : ℂ} {τ : ℍ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (h_disc : E₄ τ ^ 3 * (a ^ 3 - 27 * b ^ 2) = (12 * a) ^ 3 * discriminant τ) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by sorry

lemma exists_eq_zero_of_weight_twelve_of_tendsto_one (g : ModularForm 𝒮ℒ 12)
    (h_lim : Filter.Tendsto g atImInfty (nhds 1)) : ∃ τ : ℍ, g τ = 0 := by sorry

lemma tendsto_E₄_atImInfty : Filter.Tendsto E₄ atImInfty (nhds 1) := by sorry

lemma exists_lattice_of_g₂_g₃ {a b : ℂ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by sorry

end New

end LatticeInvariants

end
