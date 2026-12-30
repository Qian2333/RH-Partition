import Lib.SiegelWeil.Tower.FunctionalEquation
import New.Determinant.Exchange.ConeImage
import New.Determinant.Exchange.RemovingPlanes

noncomputable section

namespace New.Exchange

open MeasureTheory Fintype Space Set
open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ}
  {t' : r' → ℤˣ} {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}

variable (𝔠) in

def ThetaLargeVanishes (W : Space E n s) (V : Space E r t) (σ : b ⊕ r ≃ n) : Prop :=
  ∀ v : PairFock E s t, IsSchwartzVector v →
    ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O y →
      ∀ g : G E s, thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g = 0

omit [Fintype b] [DecidableEq b] in

lemma ThetaLargeVanishes.congr_spaces {W : Space E n s} {V : Space E r t} {σ : b ⊕ r ≃ n}
    (h_zero : ThetaLargeVanishes 𝔠 W V σ) (W₁ : Space E n s) (V₁ : Space E r t) :
    ThetaLargeVanishes 𝔠 W₁ V₁ σ := by sorry

lemma negCount_sumElim_hyperbolicSigns_unit {m : Type} [Fintype m] (ε : m → ℤˣ) :
    negCount (Sum.elim (hyperbolicSigns Unit) ε) = negCount ε + 1 := by sorry

theorem ThetaLargeVanishes.of_add_plane {k : ℕ} {W : Space E n s} {W' : Space E n' s'}
    {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n)
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) (h_range : -(k : ℤ) ≤ card r - card n / 2)
    (h_zero : ThetaLargeVanishes 𝔠 W' V' σ') : ThetaLargeVanishes 𝔠 W V σ := by sorry

theorem ThetaLargeVanishes.of_add_planes {k : ℕ} {W' : Space E n' s'} {V' : Space E r' t'}
    {σ' : b ⊕ r' ≃ n'} (h_zero : ThetaLargeVanishes 𝔠 W' V' σ')
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) {j : ℕ} (hj : 1 ≤ j) (W : Space E n s)
    (V : Space E r t) (σ : b ⊕ r ≃ n) (hn_even : 2 ∣ card n)
    (h_range : -(k : ℤ) ≤ card r - card n / 2) (h_rank : card n' = card n + 2 * j)
    (h_negCount_W : negCount s' = j + negCount s) (h_negCount_V : negCount t' = j + negCount t) :
    ThetaLargeVanishes 𝔠 W V σ := by sorry

end New.Exchange
