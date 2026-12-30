import Lib.General.Analysis.HolomorphicIntegrals
import Lib.Shimura.ComplexTheta.AppellHumbertData

noncomputable section

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

lemma IsAppellHumbert.summable_and_analyticAt_tsum {P : Type*} {b : P} [FinComplexSpace P]
    {T : P → V →L[ℝ] V} (hT : ∀ᶠ c : P in nhds b, ∀ x : V, AnalyticAt ℂ (fun c' : P ↦ T c' x) c)
    (hpos : ∀ x ≠ (0 : V), 0 < (B x (T b x)).re) (p : StrongDual ℂ V × V × V) :
    let exponent : P × StrongDual ℂ V × V × V → V → ℂ :=
      fun (c, ξ, u, z) (l : V) ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
    let term (q : P × StrongDual ℂ V × V × V) (l : L) : ℂ := (exponent q l).exp / χ l
    Summable (term (b, p)) ∧ AnalyticAt ℂ (fun q : P × StrongDual ℂ V × V × V ↦ tsum (term q))
      (b, p) := by sorry

lemma IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    (h_pos : ∀ x ≠ (0 : V), 0 < (B x x).re) :

    (∀ x y : V, Summable (hB.poincareTerm x y)) ∧

    Continuous ↿hB.poincareSeries ∧

    (∀ x : V, hB.poincareSeries x ∈ B.thetaSpace χ) ∧

    quotMean L.toAddSubgroup (fun x : V ↦ hB.poincareSeries x x) = (χ 0)⁻¹ ∧

    ∃ w : V, hB.poincareSeries w w ≠ 0 := by sorry

omit [IsFullRankLattice L] in

lemma IsAppellHumbert.linearPart_symm (u v : V) :
    B (I • u) v + I * B u v = B (I • v) u + I * B v u := by sorry

include hp

lemma IsAppellHumbert.exists_mem_thetaSpace_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := by sorry

lemma IsAppellHumbert.finite_dualLattice_quotient :
    Finite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) := by sorry

private def linearPartForm (C : RealComplexForm V) : RealComplexForm V :=
  (I / 2) • (C ∘L .lsmul ℝ ℂ I + I • C)

omit [IsFullRankLattice L] hB hp in

private lemma continuous_uncurry_thetaShift (f : B.thetaSpace χ) :
    Continuous ↿(fun u : V ↦ B.thetaShift u f) := by sorry

private def pairingIntegrand {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) : V → ℂ :=
  fun x : V ↦
    (linearPartForm B b b / 2).exp *
      ∑ i : Fin n, conj (B.thetaShift x (s i) 0) * B.thetaShift x (t i) b

omit [IsFullRankLattice L] hp in

private lemma isContPeriodic_pairingIntegrand {n : ℕ}
    (s t : Fin n → B.thetaSpace χ) (b : V) :
    IsContPeriodic L.toAddSubgroup (pairingIntegrand s t b) := by sorry

private def pairingMean {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) : ℂ :=
  quotMean L.toAddSubgroup (pairingIntegrand s t b)

omit hp in

private lemma differentiable_pairingMean {n : ℕ} (s t : Fin n → B.thetaSpace χ) :
    Differentiable ℂ (pairingMean s t) := by sorry

omit hp in

private lemma pairingMean_neg {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) :
    pairingMean t s (-b) = conj (pairingMean s t b) := by sorry

omit hp in

private lemma pairingMean_eq_zero_of_eq_zero {n : ℕ}
    {s t : Fin n → B.thetaSpace χ} (h_zero : pairingMean s t 0 = 0) (b : V) :
    pairingMean t s b = 0 := by sorry

lemma IsAppellHumbert.exists_injective_to_dual_quotient {n : ℕ} {s : Fin n → B.thetaSpace χ}
    (hs : LinearIndependent ℂ s) :
    ∃ ψ : (Fin n → B.thetaSpace χ) →ₗ[ℂ]
        (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup → ℂ),
      Function.Injective ψ := by sorry

lemma IsAppellHumbert.finite_thetaSpace : Module.Finite ℂ (B.thetaSpace χ) := by sorry

lemma IsAppellHumbert.finrank_thetaSpace_pos : 0 < finrank ℂ (B.thetaSpace χ) := by sorry

lemma IsAppellHumbert.linearIndependent_thetaShiftEnd_out :
    LinearIndependent ℂ fun q : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup ↦
      hB.thetaShiftEnd q.out := by sorry

lemma IsAppellHumbert.relIndex_dualLattice_eq_finrank_end :
    L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      finrank ℂ (End ℂ (B.thetaSpace χ)) := by sorry

lemma IsAppellHumbert.span_range_thetaShiftEnd_eq_top :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ := by sorry

lemma IsAppellHumbert.finrank_thetaSpace_sq :
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup := by sorry

lemma IsAppellHumbert.finrank_sq_eq_relIndex :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧
    0 < finrank ℂ (B.thetaSpace χ) := by sorry

lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h_ne : f ≠ 0)
    (S : Submodule ℂ (V → ℂ)) (hS : ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) :
    B.thetaSpace χ ≤ S := by sorry

lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)}
    (h_comm : ∀ a : B.dualLattice, Commute (hB.thetaShiftEnd a) Q) :
    ∃ c : ℂ, Q = c • 1 := by sorry

lemma IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice :
    ∃ N ≠ (0 : ℕ), ∀ a ∈ B.dualLattice, N • a ∈ L := by sorry

end New

section BasePointFree

open New ThetaTori thetaSpace Complex

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L]
  {B : LatticeForm L} {χ : V → ℂ}

lemma New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero {f g : V → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : f * g = 0) (hf_ne : f ≠ 0) :
    g = 0 := by sorry

lemma New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero (hB : IsAppellHumbert B χ)
    [IsPosRiemann B] (z : V) (n : ℕ) (hn : n > 1) : ∃ f ∈ (n • B).thetaSpace (χ ^ n), f z ≠ 0 := by sorry

end BasePointFree

namespace New

open Complex Finset ThetaTori

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

def ThetaTori.canonicalMultiplier (x : V) : ℂ := Complex.exp (Real.pi * I * B.riemannForm (b x) x)

def ThetaTori.normalizedShift (x : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (canonicalMultiplier B b x)⁻¹ • B.thetaShift x

lemma thetaShift_prod [Fintype ι] {B : ι → RealComplexForm V} {A : ι → V' →L[ℂ] V} {f : ι → V → ℂ}
    (u : V') :
    thetaShift (∑ i : ι, pullForm (A i) (B i)) u (∏ i : ι, f i ∘ A i) =
      ∏ i : ι, thetaShift (B i) (A i u) (f i) ∘ A i := by sorry

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

lemma ThetaTori.mem_thetaSpace_iff_normalizedShift :
    f ∈ B.thetaSpace (canonicalMultiplier B b) ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, normalizedShift B b l f = f := by sorry

lemma ThetaTori.isAppellHumbert_canonicalMultiplier
    (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
    (re_symm : ∀ u w : V, (B u w).re = (B w u).re)
    (h_int : ∀ l ∈ L, ∀ m ∈ L, ∃ n : ℤ, B.riemannForm (b l) m = n) :
    IsAppellHumbert B (canonicalMultiplier B b) := by sorry

lemma IsAppellHumbert.normalizedShift_normalizedShift
    (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
    {χ : V → ℂ} (h : IsAppellHumbert B χ) :
    normalizedShift B b x (normalizedShift B b y f) =
      B.riemannPhase (b x) y • normalizedShift B b (x + y) f := by sorry

end New

end
