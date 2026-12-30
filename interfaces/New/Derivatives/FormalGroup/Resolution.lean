import Lib.CM.Integrality.LogTheta
import Lib.Weil.Construction.ThetaJets

section Resolution

open NumberField ComplexConjugate IsDedekindDomain

namespace New
variable {E n J : Type} [DecidableEq n] [Field E] [CMType E] [Fintype J]

def dagger (y : n → E) (x : InfinitePlace E × n) : ℂ := conj (Φ x.1 (y x.2))

def IsResolution (u : J → n → E) (m : J → ℕ) : Prop :=
  ∀ x y : InfinitePlace E × n,
    ∑ j : J, m j * (Φ x.1 (u j x.2) * dagger (u j) y) = if x = y then 1 else 0

lemma IsResolution.sum_conj_mul [Fintype n] {u : J → n → E} {m : J → ℕ}
    (hu : IsResolution u m) (z z' : InfinitePlace E × n → ℂ) :
    ∑ j : J, m j * (conj (∑ x : InfinitePlace E × n, dagger (u j) x * z' x) *
        ∑ y : InfinitePlace E × n, dagger (u j) y * z y) =
      ∑ x : InfinitePlace E × n, conj (z' x) * z x := by sorry

def IsIntegralAbove (p : ℕ) (y : E) : Prop :=
  ∀ w : FinPlace E, ↑p ∈ w.asIdeal → w.valuation E y ≤ 1

variable {p : ℕ} [Fact p.Prime]

lemma IsIntegralAbove.exists_mul_eq {p : ℕ} [Fact p.Prime] {y : E} (hy : IsIntegralAbove p y) :
    ∃ (N : ℕ) (α : 𝓞 E), p.Coprime N ∧ (N : E) * y = (α : E) := by sorry

lemma IsIntegralAbove.norm_le_one {y : E} (hy : IsIntegralAbove p y) (σ : E →+* ℂ_[p]) :
    ‖σ y‖ ≤ 1 := by sorry

lemma IsIntegralAbove.norm_conj_le_one [PadicPlace p] {y : E} (hy : IsIntegralAbove p y)
    (τ : E →+* ℂ) : ‖ιₚ (conj (τ y))‖ ≤ 1 := by sorry

noncomputable def daggerForms [PadicPlace p] (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    ℂ_[p] :=
  ιₚ (dagger (u j) x)

lemma IsResolution.sum_smul_linearSeries [PadicPlace p] [Fintype n] {u : J → n → E} {m : J → ℕ}
    (hu : IsResolution u m) (x : InfinitePlace E × n) {ν : J → valRingCp p}
    {μ : J → InfinitePlace E × n → valRingCp p}
    (hν : ∀ j : J, (ν j : ℂ_[p]) = ιₚ (Φ x.1 (u j x.2)))
    (hμ : ∀ (j : J) (y : InfinitePlace E × n), (μ j y : ℂ_[p]) = daggerForms u j y) :
    ∑ j : J, (m j * ν j) • linearSeries (μ j) = MvPowerSeries.X x := by sorry

noncomputable def CMLattice.thetaProd [PadicPlace p] {d : ℕ} (C : CMLattice d) {X : Type}
    [Fintype X] (μ : J → X → ℂ_[p]) (m : J → ℕ) : MvPowerSeries X ℂ_[p] :=
  ∏ j : J, (taylorVia ιₚ C.θ).subst (linearSeries (μ j)) ^ m j

end New

end Resolution

section ThetaRing

open MvPowerSeries

namespace New

section LinearForms
variable {R X : Type} [CommRing R]

lemma rescale_subst_linearSeries_eq_subst_smul [Fintype X] (a : R) (c : X → R) (g : PowerSeries R) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = g.subst (linearSeries (a • c)) := by sorry

lemma map_rescale {S : Type} [CommRing S] (φ : R →+* S) (a : R) (F : MvPowerSeries X R) :
    map φ (rescale (fun _ : X ↦ a) F) = rescale (fun _ : X ↦ φ a) (map φ F) := by sorry

end LinearForms

lemma Space.jetSeries_mul_eq_rescale {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) (a b : ℂ) (f : 𝒮 V) :
    V.jetSeries (a * b) f =
      rescale (fun _ : NumberField.InfinitePlace E × n ↦ a) (V.jetSeries b f) := by sorry

namespace CMLattice

lemma rescale_thetaProd {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I X : Type} [Fintype I] [Fintype X] (a : ℂ_[p]) (μ : I → X → ℂ_[p]) (m : I → ℕ) :
    rescale (fun _ : X ↦ a) (C.thetaProd μ m) = C.thetaProd (a • μ) m := by sorry

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X]

lemma rescale_mem_multiSeriesRing {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]} (a : ℂ_[p])
    (hH : H ∈ C.multiSeriesRing μ) :
    rescale (fun _ : X ↦ a) H ∈ C.multiSeriesRing (a • μ) := by sorry

lemma pderiv_mem_multiSeriesRing [PrimeSevenModEight d]
    {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}
    (hμ : ∀ (i : I) (x : X), ‖μ i x‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) (x : X) :
    pderiv x H ∈ C.multiSeriesRing μ := by sorry

end CMLattice

end New

end ThetaRing
