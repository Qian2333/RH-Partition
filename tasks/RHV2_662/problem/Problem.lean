import Lib.Adelic.Witt.SmoothWitt
import Lib.SiegelWeil.Tower.LargeSideConstantTerm
import Lib.Weil.MixedModel.TargetZeroTerm

noncomputable section

namespace New.Exchange

open Matrix NumberField MeasureTheory Measure Fintype Fock Space Splitting WeilData ContDiff
  Norms.Elementwise
variable {E : Type} [Field E] [CMType E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

lemma lineVector_ne_zero (w : InfinitePlace E) : lineVector X w ≠ 0 := by sorry

lemma sum_norm_sq_lineVector_pos (w : InfinitePlace E) : 0 < ∑ i : r', ‖lineVector X w i‖ ^ 2 := by sorry

lemma lineVector_isotropic (w : InfinitePlace E) :
    star (lineVector X w) ⬝ᵥ signMatrix t' *ᵥ lineVector X w = 0 := by sorry

variable [WeilData E]

abbrev maxCompactInf (κ : maxCompact E t') : GInf E t' := (κ : G E t').1

def conePoint (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : InfinitePlace E × r' × Unit → ℂ :=
  fun q ↦ ((↑(maxCompactInf p.1 q.1)⁻¹ : Matrix r' r' ℂ) *ᵥ p.2.val q.1 • lineVector X q.1) q.2.1

omit [WeilData E] in

lemma conePoint_apply (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ) (w : InfinitePlace E)
    (i : r') : conePoint X (κ, a) (w, i, ()) =
      ((↑(maxCompactInf κ w)⁻¹ : Matrix r' r' ℂ) *ᵥ a.val w • lineVector X w) i := by sorry

omit [WeilData E] in
lemma continuous_conePoint : Continuous (conePoint X) := by sorry

omit [WeilData E] in

lemma maxCompact_fst_mem_maxCompactU (κ : maxCompact E t') (w : InfinitePlace E) :
    maxCompactInf κ w ∈ maxCompactU t' := by sorry

omit [WeilData E] in

lemma sum_norm_sq_conePoint (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ)
    (w : InfinitePlace E) : ∑ i : r', ‖conePoint X (κ, a) (w, i, ())‖ ^ 2 =
      ‖a.val w‖ ^ 2 * ∑ i : r', ‖lineVector X w i‖ ^ 2 := by sorry

lemma realSlice_eq_slice_conePoint [IsBaseAdapted A] (κ : maxCompact E t')
    (a : (InfinitePlace E → ℂ)ˣ) :
    realSlice A V'
        (G.adeleMatrix ((maxCompactInf κ, 1) : G E t')⁻¹ * (((a.val, 0) : 𝔸 E) • X.kAdelic)) =
      (isAdapted_homSource A V').mixedModel.slice (conePoint X (κ, a)) := by sorry

omit [WeilData E] in

lemma hasCompactSupport_of_norm_sq_mem_Icc {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : ∀ (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), ρ (κ, a) ≠ 0 →
      ∀ w : InfinitePlace E, ‖a.val w‖ ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 2) :
    HasCompactSupport ρ := by sorry

structure HasPosMellinTransform (ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ) : Prop where

  integrable (z : ℝ) : Integrable (fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦
    ρ p * ideleAbs (realIdele p.2) ^ z) (haar.prod haar)

  integral_pos (z : ℝ) : 0 < ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
    ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar

omit [WeilData E] in

lemma HasPosMellinTransform.mul_sqrt_pow {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : HasPosMellinTransform ρ) (m : ℕ) :
    HasPosMellinTransform fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦
      ρ p * √(ideleAbs (realIdele p.2)) ^ m := by sorry

omit [WeilData E] in

lemma hasPosMellinTransform_comp_conePoint {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : Continuous β) (hβ_nonneg : ∀ x : InfinitePlace E × r' × Unit → ℂ, 0 ≤ β x)
    (hβ_ne_zero : β (conePoint X 1) ≠ 0)
    (hβ_shell : ∀ x : InfinitePlace E × r' × Unit → ℂ, β x ≠ 0 → ∀ w : InfinitePlace E,
      ∑ i : r', ‖x (w, i, ())‖ ^ 2 ∈ Set.Icc (2⁻¹ * ∑ i : r', ‖lineVector X w i‖ ^ 2)
        (2 * ∑ i : r', ‖lineVector X w i‖ ^ 2)) :
    HasPosMellinTransform (β ∘ conePoint X) := by sorry

omit [WeilData E] in

lemma exists_hasPosMellinTransform_mulVec_eq_smul :
    ∃ (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
      (k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'),
      ContDiff ℝ ∞ β ∧
      HasCompactSupport β ∧
      (∀ w : InfinitePlace E,
        ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ)) ∧
      HasPosMellinTransform (β ∘ conePoint X) ∧
      ∀ (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), β (conePoint X (κ, a)) ≠ 0 →
        ∀ w : InfinitePlace E,
          (↑(maxCompactInf κ w * k (conePoint X (κ, a)) w) : Matrix r' r' ℂ) *ᵥ lineVector X w =
            a.val w • lineVector X w := by sorry

lemma exists_slice_eq_smul_realPairWeil [IsBaseAdapted A] (γ : InfinitePlace E → ℤ)
    {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ_supp : HasCompactSupport β) {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧ ∀ x : InfinitePlace E × r' × Unit → ℂ,
      (isAdapted_homSource A V').mixedModel.slice x v' = β x • realPairWeil γ 0 (1, k x) v := by sorry

theorem exists_coneIntegrand_eq_smul [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)
    (hn : 2 ∣ card n) :
    ∃ ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ,
      HasPosMellinTransform ρ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ (z : ℝ) (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), ∃ h : GInf E t,
          coneIntegrand A X μ true z v' (κ, a) =
            (ρ (κ, a) * ideleAbs (realIdele a) ^ z) •
              realPairWeil (targetWeight n μ) 0 (1, h) v := by sorry

lemma thetaLarge_realPairWeil (μ : InfinitePlace E → ℤ) (𝔠 : SplitTameChar E μ) (h : GInf E t)
    (v : PairFock E s t) (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) :
    thetaLarge W V 𝔠 (realPairWeil (targetWeight n μ) 0 (1, h) v) Φ g = thetaLarge W V 𝔠 v Φ g := by sorry

theorem exists_thetaLarge_cone_eq_mul [IsBaseAdapted A] [IsBaseAdapted X]
    (μ : InfinitePlace E → ℤ) {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) :
    ∃ B : ℝ → ℝ, (∀ z : ℝ, 0 < B z) ∧ AnalyticOnNhd ℝ (fun z : ℝ ↦ (B z : ℂ)) Set.univ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ z > (0 : ℝ), ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
          (g : G E s),
          thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
            B z * thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

theorem exists_thetaLarge_cone_eq [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)
    {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s t} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
      ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s),
        thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
          thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by sorry

end New.Exchange

end
