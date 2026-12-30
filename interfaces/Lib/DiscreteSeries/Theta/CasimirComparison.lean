import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Lib.DiscreteSeries.Theta.FockDualPair

namespace New

open Finset Fock
open Fintype (card)

section SumsOfSquares

theorem three_mul_sum_range_two_mul_sub_sq (c : ℤ) (d : ℕ) :
    3 * ∑ k ∈ range d, (2 * (k : ℤ) - c) ^ 2 =
      2 * d * (d - 1) * (2 * d - 1) - 6 * c * d * (d - 1) + 3 * d * c ^ 2 := by sorry

theorem three_mul_sum_sq_of_injOn {α : Type*} (s : Finset α) (f : α → ℤ) (h_inj : Set.InjOn f s)
    (h_parity : ∀ i ∈ s, Even (f i + #s - 1)) (h_bound : ∀ i ∈ s, |f i| < #s) :
    3 * ∑ i ∈ s, f i ^ 2 = #s * (#s ^ 2 - 1) := by sorry

variable {n : Type} [Fintype n]

theorem three_mul_sum_twoRho_sq {l : n → ℤ} (hl : l.Injective) :
    3 * ∑ i : n, twoRho l ⊤ i ^ 2 = card n * (card n ^ 2 - 1) := by sorry

theorem sum_twoRho_eq_zero (l : n → ℤ) (r : n → n → Prop) [DecidableRel r]
    (hr : ∀ i j : n, r i j → r j i) : ∑ i : n, twoRho l r i = 0 := by sorry

theorem HCParam.HasGap.two_mul_sum_lowestKType {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}
    (hg : l.HasGap h) : 2 * ∑ i : n, l.lowestKType i = ∑ i : n, l i := by sorry

theorem HCParam.HasGap.casimirValue_sub_centre {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}
    (hg : l.HasGap h) (w : ℂ) :
    l.casimirValue - 2 * w * ∑ a : n, (l.lowestKType a : ℂ) + card n * w ^ 2 =
      ∑ a : n, (l a / 2 - w) ^ 2 - (card n * (card n ^ 2 - 1) / 12 : ℂ) := by sorry

end SumsOfSquares

section Casimir

variable {R C ι : Type} [Fintype R] [DecidableEq R] [Fintype C] {ε : R → ℤˣ} {ε' : C → ℤˣ}

omit [Fintype R] [DecidableEq R] in

theorem FockDualPair.centredParam_injective (T : FockDualPair ε ε' ι) {l : HCParam ε}
    (hl : Function.Injective l) : Function.Injective (T.centredParam l) := by sorry

theorem IsMatch.three_mul_sum_sq_sub_of_le {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') (h_le : card C ≤ card R) :
    3 * (∑ r : R, T.centredParam l r ^ 2 - ∑ c : C, T.swap.centredParam l' c ^ 2) =
      (card R - card C) * ((card R - card C) ^ 2 - 1) := by sorry

theorem IsMatch.three_mul_sum_sq_sub [DecidableEq C] {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') :
    3 * (∑ r : R, T.centredParam l r ^ 2 - ∑ c : C, T.swap.centredParam l' c ^ 2) =
      (card R - card C) * ((card R - card C) ^ 2 - 1) := by sorry

variable [DecidableEq C] {A : Type*} [Ring A] [Algebra ℂ A]

theorem sum_add_scalar_mul_add_scalar (F : R → R → A) (t : ℂ) :
    ∑ a : R, ∑ b : R, (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
      ∑ a : R, ∑ b : R, F a b * F b a + (2 * t) • ∑ a : R, F a a + (card R * t ^ 2) • (1 : A) := by sorry

theorem sum_mul_eq_normal_order (x d : R → C → A)
    (h_comm : ∀ (r : R) (c c' : C), d r c * x r c' = x r c' * d r c + if c = c' then 1 else 0) :
    ∑ a : R, ∑ b : R, (∑ c : C, x a c * d b c + if a = b then (card C / 2 : ℂ) • 1 else 0) *
        (∑ c : C, x b c * d a c + if b = a then (card C / 2 : ℂ) • 1 else 0) =
      ∑ a : R, ∑ b : R, ∑ c : C, ∑ c' : C, x a c * x b c' * d b c * d a c' +
        (card R + card C : ℂ) • ∑ r : R, ∑ c : C, x r c * d r c +
          (card R * card C ^ 2 / 4 : ℂ) • (1 : A) := by sorry

noncomputable def GlModule.centredCasimir {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : GlModule R M) (w : ℂ) : Module.End ℂ M :=
  ∑ a : R, ∑ b : R, (ρ.E a b - if a = b then w • 1 else 0) * (ρ.E b a - if b = a then w • 1 else 0)

theorem GlModule.centredCasimir_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : GlModule R M) (w : ℂ) {ν : R → ℤ} {v : M} (hv : ∀ a : R, ρ.E a a v = (ν a : ℂ) • v) :
    ρ.centredCasimir w v =
      ρ.casimirK 1 v - (2 * w * ∑ a : R, (ν a : ℂ)) • v + (card R * w ^ 2) • v := by sorry

namespace FockDualPair

variable (T : FockDualPair ε ε' ι)

noncomputable def centre : ℂ := T.rowShift - card C / 2

noncomputable abbrev raise (r : R) (c : C) : Module.End ℂ (MvPolynomial ι ℂ) :=
  raiseOp T.indexSign (T.varEquiv (r, c))

noncomputable abbrev lower (r : R) (c : C) : Module.End ℂ (MvPolynomial ι ℂ) :=
  lowerOp T.indexSign (T.varEquiv (r, c))

noncomputable def quarticOp : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ a : R, ∑ b : R, ∑ c : C, ∑ c' : C, T.raise a c * T.raise b c' * T.lower b c * T.lower a c'

noncomputable def quadraticOp : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ r : R, ∑ c : C, T.raise r c * T.lower r c

omit [Fintype R] [Fintype C] in

theorem lower_mul_raise (r r' : R) (c c' : C) : T.lower r c * T.raise r' c' =
    T.raise r' c' * T.lower r c + if r = r' ∧ c = c' then 1 else 0 := by sorry

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem lower_mul_lower (r r' : R) (c c' : C) :
    T.lower r c * T.lower r' c' = T.lower r' c' * T.lower r c := by sorry

omit [DecidableEq R] [DecidableEq C] in

theorem sum_columns_eq_quarticOp :
    ∑ c : C, ∑ c' : C, ∑ a : R, ∑ b : R,
      T.raise a c * T.raise b c' * T.lower a c' * T.lower b c = T.quarticOp := by sorry

theorem sign_mul_sign {n : Type*} (δ : n → ℤˣ) (s : ℤˣ) (a b : n) :
    (if δ a = δ b then 1 else s : ℂ) * (if δ b = δ a then 1 else s : ℂ) = 1 := by sorry

theorem oscRows_E_sub_centre (a b : R) :
    (T.oscRows.E a b - if a = b then T.centre • 1 else 0) =
      (if ε a = ε b then 1 else T.globalSign : ℂ) •
      (∑ c : C, T.raise a c * T.lower b c + if a = b then (card C / 2 : ℂ) • 1 else 0) := by sorry

theorem swap_oscRows_E_sub_centre (a b : C) :
    (T.swap.oscRows.E a b - if a = b then T.swap.centre • 1 else 0) =
      -(if ε' a = ε' b then 1 else T.globalSign : ℂ) •
        (∑ r : R, T.raise r b * T.lower r a + if b = a then (card R / 2 : ℂ) • 1 else 0) := by sorry

theorem centredCasimir_oscRows : T.oscRows.centredCasimir T.centre =
    T.quarticOp + (card R + card C : ℂ) • T.quadraticOp +
      (card R * card C ^ 2 / 4 : ℂ) • 1 := by sorry

theorem centredCasimir_swap_oscRows : T.swap.oscRows.centredCasimir T.swap.centre =
    T.quarticOp + (card R + card C : ℂ) • T.quadraticOp +
      (card R ^ 2 * card C / 4 : ℂ) • 1 := by sorry

theorem centredCasimir_swap_oscRows_eq_add : T.swap.oscRows.centredCasimir T.swap.centre =
    T.oscRows.centredCasimir T.centre + (card R * card C * (card R - card C) / 4 : ℂ) • 1 := by sorry

omit [DecidableEq R] [DecidableEq C] in

theorem sum_centredParam_sq (l : HCParam ε) :
    ∑ r : R, (T.centredParam l r : ℂ) ^ 2 = 4 * ∑ r : R, (l r / 2 - T.centre) ^ 2 := by sorry

end FockDualPair

theorem IsMatch.centred_casimirValue_eq {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') :
    (∑ r : R, (l r / 2 - T.centre) ^ 2 - card R * (card R ^ 2 - 1) / 12 +
        card R * card C * (card R - card C) / 4 : ℂ) =
      (∑ c : C, (l' c / 2 - T.swap.centre) ^ 2 - card C * (card C ^ 2 - 1) / 12 : ℂ) := by sorry

end Casimir

end New
