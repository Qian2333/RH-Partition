import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.DiscreteSeries.CuspKernel
import Lib.Weil.DualPair.WeilAction

noncomputable section

namespace New.ThetaKernel

open Matrix Space G Norms.L2Operator Prod
open NumberField (InfinitePlace)
open DiscreteSeries (exists_conj_mem_dilationGroup)

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {V : Space E n' t} (Θ : ThetaKernel X S V)

lemma exists_norm_le_of_isCompact {K : Set (G E s × G E t)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ k ∈ K, ‖Θ.ω k‖ ≤ C := by sorry

theorem _root_.New.Space.exists_height_mul_inv_le_max (V : Space E n' t) (g : G E t) :
    ∃ y : GInf E t, (∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2) ∧
      V.height (g * (y, 1)⁻¹) ≤ max (V.height g / 2) 2 := by sorry

theorem _root_.New.Space.exists_reduction_norm_le_height (V : Space E n' t) :
    ∃ Ω : Set (G E t), IsCompact Ω ∧ ∀ g : G E t, ∃ γ ∈ V.Γ, ∃ l : List (GInf E t),
      γ * g * (l.prod, 1)⁻¹ ∈ Ω ∧
      (∀ τ : InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ V.height g) ∧
      2 ^ l.length ≤ V.height g ∧
      ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by sorry

theorem eventually_exists_norm_omega_le_mul_height_pow (g₀ : G E s) :
    ∀ᶠ a : ℕ in Filter.atTop, ∀ g : G E t, ∃ γ ∈ V.Γ,
      ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * V.height g ^ a := by sorry

omit [CMType E] in

theorem _root_.New.norm_realPairWeil_le [NumberField E] (γ γ' : InfinitePlace E → ℤ)
    (y : GInf E s) (y' : GInf E t) :
    ‖realPairWeil γ γ' (y, y')‖ ≤ ‖(Fock.vacVector : PairFock E s t)‖ *
      ((∏ τ : InfinitePlace E, ‖((y τ : GL n ℂ) : Matrix n n ℂ)‖) *
        ∏ τ : InfinitePlace E, ‖((y' τ : GL n' ℂ) : Matrix n' n' ℂ)‖) ^
          (Fintype.card n * Fintype.card n') := by sorry

theorem _root_.New.exists_norm_pairWeil_mul_real_le [WeilData E] (S : Space E n s)
    (T : Space E n' t) (a b : AutChar E) {Ξ : Set (G E s × G E t)} (hΞ : IsCompact Ξ) :
    ∃ C : ℝ, ∀ z ∈ Ξ, ∀ (y : GInf E s) (y' : GInf E t),
      ‖pairWeil S T a b (z * ((y, 1), (y', 1)))‖ ≤ C *
        ((∏ τ : InfinitePlace E, ‖((y τ : GL n ℂ) : Matrix n n ℂ)‖) *
          ∏ τ : InfinitePlace E, ‖((y' τ : GL n' ℂ) : Matrix n' n' ℂ)‖) ^
            (Fintype.card n * Fintype.card n') := by sorry

end New.ThetaKernel

namespace New

section Lift

open MeasureTheory Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

def Space.lift (φ : X) (y : G E s → ℂ) (h : G E t) : ℂ :=
  ∫ g : G E s, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure

variable (S T) in

structure Space.ModerateWeight where

  weightFn : C(G E s, ℂ)

  comparisonMap : C(G E s, G E t)

  isModerate : S.IsModerate weightFn

  height_le : ∃ C : ℝ, ∀ g : G E s, T.height (comparisonMap g) ≤ S.height g * C

omit [CompleteSpace X] in

lemma lift_mul_right (h k : G E t) : lift K φ y (h * k) = lift K (K.ω (1, k) φ) y h := by sorry

namespace ThetaKernel

@[simps]
abbrev swap : ThetaKernel X T S where
  ω := K.ω.comp MulEquiv.prodComm.toMonoidHom
  θ := K.θ
  continuous := by
    simp
    fun_prop
  rat_mul := by simp_all [K.rat_mul]

omit [CompleteSpace X] in

lemma theta_rat_mul {h : G E t} :
    ∀ γ ∈ S.Γ, ∀ g : G E s, K.θ (K.ω (γ * g, h) φ) = K.θ (K.ω (g, h) φ) := by sorry

omit [CompleteSpace X] in

lemma isAutomorphic (L : OpenSubgroup (Gf E n)) (hL_fix : ∀ k ∈ L, K.ω ((1, k), 1) φ = φ)
    (h : G E t) : S.IsAutomorphic fun g : G E s ↦ K.θ (K.ω (g, h) φ) := by sorry

lemma moderate_growth :
    ∃ (C : ℝ) (A : ℕ), ∀ (g : G E s) (h : G E t) (φ : X),
      ‖K.θ (K.ω (g, h) φ)‖ ≤ C * ‖φ‖ * (S.height g * T.height h) ^ A := by sorry

lemma isModerate (φ : X) (h : G E t) : S.IsModerate fun g : G E s ↦ K.θ (K.ω (g, h) φ) := by sorry

section

omit [CompleteSpace X]

lemma fixesLeft_lift : T.Γ.FixesLeft (lift K φ y) := by sorry

lemma lift_equivariant (hy : S.IsAutomorphic y) (φ : X) (k : G E s) (l h : G E t) :
    lift K φ y (h * l) = lift K (K.ω (k, l) φ) (fun g : G E s ↦ y (g * k)) h := by sorry

lemma lift_omega_left (hy : S.IsAutomorphic y) (k : G E s) :
    lift K (K.ω (k, 1) φ) y = lift K φ fun g : G E s ↦ y (g * k⁻¹) := by sorry

end

lemma exists_norm_theta_mul_le (hy : y ∈ S.rapidFunctions) :
    ∃ (C : ℝ) (A : ℕ), ∀ (φ : X) (g : G E s) (h : G E t),
      ‖K.θ (K.ω (g, h) φ) * y g‖ ≤ T.height h ^ A * |C| * ‖φ‖ := by sorry

lemma integrable_theta_mul (hy : y ∈ S.rapidFunctions) (φ : X) (h : G E t) :
    Integrable (fun g : G E s ↦ K.θ (K.ω (g, h) φ) * y g) S.quotMeasure := by sorry

variable (hr : y ∈ S.rapidFunctions) in
include hr in

def liftBilin : X →ₗ[ℂ] S.rapidFunctions.1 →ₗ[ℂ] G E t → ℂ :=
  LinearMap.mk₂ ℂ (fun φ y ↦ lift K φ y)
    (by simp [add_mul, funext_iff, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, lift, ← integral_const_mul, ← mul_assoc])
    (by simp [funext_iff, mul_add, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, mul_left_comm, lift, ← integral_const_mul])

lemma exists_clm_lift (hy : y ∈ S.rapidFunctions) :
    ∃ L : G E t → X →L[ℂ] ℂ, ∀ (φ : X) (h : G E t), lift K φ y h = L h φ := by sorry

lemma continuous_lift (hy : y ∈ S.rapidFunctions) : Continuous (lift K φ y) := by sorry

lemma isModerate_lift (hy : y ∈ S.rapidFunctions) : T.IsModerate (lift K φ y) := by sorry

lemma isLinearMap_petersson_lift (hy : y ∈ S.rapidFunctions) (hy' : y' ∈ T.rapidFunctions) :
    IsLinearMap ℂ fun φ : X ↦ T.petersson y' (lift K φ y) := by sorry

lemma integrable_prod_weightFn (hy : y ∈ S.rapidFunctions) {m : Type} [Fintype m] [DecidableEq m]
    {u : m → ℤˣ} {F : G E u → ℂ} {U : Space E m u} (w : U.ModerateWeight T)
    (hF : F ∈ U.rapidFunctions) (φ : X) :
    Integrable (fun p : G E u × G E s ↦ (⇑w.weightFn * F) p.1 *
      (K.θ (K.ω (p.2, w.comparisonMap p.1) φ) * y p.2)) (U.quotMeasure.prod S.quotMeasure) := by sorry

lemma integral_mul_lift_eq_integral_mul_lift_swap (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    ∫ h : G E t, y' h * lift K φ y h ∂T.quotMeasure =
      ∫ g : G E s, y g * lift K.swap φ y' g ∂S.quotMeasure := by sorry

lemma petersson_lift_eq_petersson_descent (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    T.petersson y' (lift K φ y) = S.petersson (star (lift K.swap φ (star y'))) y := by sorry

end ThetaKernel

end Lift

end New

end
