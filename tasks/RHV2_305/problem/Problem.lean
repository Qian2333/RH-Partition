import Lib.Adelic.Adeles.LocalFactors

namespace New.TameLocalChar

open SemilocalField

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

lemma invOnUnits_uniformizer_mul_add {s : F} (hs : s ∈ O) (x : F) :
    invOnUnits χ ((ϖ : Fˣ) * s + x) = invOnUnits χ x := by sorry

lemma norm_eq_one {t : F} (ht : IsIntegralUnit t) : ‖χ t‖ = 1 := by sorry

lemma isLocallyConstant_invOnUnits : IsLocallyConstant (invOnUnits χ) := by sorry

end New.TameLocalChar

namespace New.Exchange

open Matrix MeasureTheory SemilocalField Fintype

attribute [local instance low] Fintype.ofFinite

structure IntegralFrame (F : Type*) [SemilocalField F] (m n p : Type) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] where

  K : Matrix m p F

  L : Matrix m p F

  I : Matrix m n F

  dualK : Matrix p m F

  dualL : Matrix p m F

  dualI : Matrix n m F

  isIntMatrix_and_mul_eq_one :
      let P : Matrix m (p ⊕ n ⊕ p) F := fromCols K (fromCols I L)
      let Q : Matrix (p ⊕ n ⊕ p) m F := fromRows dualK (fromRows dualI dualL)
      IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1

variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p]

omit [DecidableEq n] [Fintype p] [DecidableEq p] in

@[simp] lemma submatrix_id_mul {c : Type*} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id := by sorry

open scoped Classical in

lemma div_invOnUnits (χ : MulChar F ℂ) (γ : ℂ) (x : F) :
    γ / invOnUnits χ x = if IsIntegralUnit x then γ * χ x else 0 := by sorry

open scoped Classical in

lemma exists_local_gauss_sum {χ : MulChar F ℂ} (hχ : TameLocalChar χ) {ψ : AddChar F ℂ}
    (hψ : HasIntegralConductor ψ) :
    ∃ γ : ℂ,

      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧

      ∀ t : F,
        ∫ x : F in (O : Subring F), invOnUnits χ x * ψ (t * x) =
          if IsIntegralUnit ((ϖ : Fˣ) * t) then γ * χ ((ϖ : Fˣ) * t) else 0 := by sorry

structure IntegralFrame.BlockRelations (A : IntegralFrame F m n p) : Prop where

  isIntMatrix_dualL : IsIntMatrix O A.dualL

  isIntMatrix_dualI : IsIntMatrix O A.dualI

  isIntMatrix_K : IsIntMatrix O A.K

  isIntMatrix_L : IsIntMatrix O A.L

  isIntMatrix_dualK : IsIntMatrix O A.dualK

  isIntMatrix_I : IsIntMatrix O A.I

  dualK_mul_K : A.dualK * A.K = 1

  dualI_mul_K : A.dualI * A.K = 0

  dualL_mul_K : A.dualL * A.K = 0

  dualK_mul_I : A.dualK * A.I = 0

  dualI_mul_I : A.dualI * A.I = 1

  dualL_mul_I : A.dualL * A.I = 0

  dualK_mul_L : A.dualK * A.L = 0

  dualI_mul_L : A.dualI * A.L = 0

  dualL_mul_L : A.dualL * A.L = 1

lemma IntegralFrame.blockRelations (A : IntegralFrame F m n p) : A.BlockRelations := by sorry

open scoped Classical in

noncomputable def IntegralFrame.stdDatum (A : IntegralFrame F m n p) (G : Matrix a (p ⊕ n) F → ℂ)
    (x : Matrix a m F) : ℂ :=
  if IsIntMatrix O x then G (x * A.K.fromCols A.I) else 0

end New.Exchange

lemma New.invOnUnits_mul {F : Type} [V : SemilocalField F] {χ : MulChar F ℂ} {x y : F}
    (hx : x ∈ V.O) (hy : y ∈ V.O) :
    invOnUnits χ (x * y) = invOnUnits χ x * invOnUnits χ y := by sorry

