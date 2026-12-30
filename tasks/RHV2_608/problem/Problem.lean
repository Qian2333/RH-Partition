import Lib.SiegelWeil.SingularForms.UnimodularCoefficients
import Lib.SiegelWeil.Tower.PrincipalIdeles
import Lib.Weil.MixedModel.Slices

noncomputable section

namespace New.Exchange

open Matrix NumberField MeasureTheory Measure Fock Fintype Finset Real ENNReal Space
variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)

abbrev realIdele (a : (InfinitePlace E → ℂ)ˣ) : (𝔸 E)ˣ :=
  a.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))

omit [WeilData E] in

lemma ideleAbs_realIdele_eq_prod (a : (InfinitePlace E → ℂ)ˣ) :
    ideleAbs (realIdele a) = ∏ w : InfinitePlace E, ‖a.val w‖ ^ 2 := by sorry

omit [WeilData E] in
lemma continuous_ideleAbs_realIdele :
    Continuous fun a : (InfinitePlace E → ℂ)ˣ ↦ ideleAbs (realIdele a) := by sorry

def coneIntegrand (β : Bool) (z : ℝ) (v : PairFock E s' t')
    (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : fockSpace (realSigns E (homSigns s t)) :=
  ((∏ w : InfinitePlace E, (p.2.val w / ‖p.2.val w‖) ^ (2 * μ w)) *
      (ideleAbs (realIdele p.2) ^ z : ℝ)) •
    lineTermReal A X β p.2 (realPairWeil (targetWeight n' μ) 0 (1, (p.1 : G E t').1) v)

def cone (z : ℝ) (v : PairFock E s' t') : PairFock E s t :=
  ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ, coneIntegrand A X μ true z v p ∂haar.prod haar

def dualCone (z : ℝ) (v : PairFock E s' t') : PairFock E s t :=
  ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ, coneIntegrand A X μ false z v p ∂haar.prod haar

lemma exists_sq_rpow_mul_one_add_log_sq_le {z : ℝ} (hz : 0 < z) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
      (y ^ 2) ^ z * (1 + Real.log y ^ 2) ≤ C * (1 + y) ^ M := by sorry

omit [WeilData E] in

lemma exists_prod_norm_sq_rpow_le {z : ℝ} (hz : 0 < z) :
    ∃ (c : ℝ) (M : ℕ), 0 ≤ c ∧ ∀ a : (InfinitePlace E → ℂ)ˣ,
      (∏ w : InfinitePlace E, ‖a.val w‖ ^ 2) ^ z ≤
        (1 + ‖a.val‖) ^ M * (c * ∏ w : InfinitePlace E, (1 + Real.log ‖a.val w‖ ^ 2)⁻¹) := by sorry

lemma exists_fockMoment_lineTermReal_le (β : Bool) (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : InfinitePlace E → ℂ) (v : PairFock E s' t'),
      (1 + ‖a‖ₑ) ^ M * fockMoment N (lineTermReal A X β a v) ≤ C * fockMoment (N + M) v := by sorry

lemma fockMoment_coneIntegrand (β : Bool) (z : ℝ) (v : PairFock E s' t') (N : ℕ)
    (k : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ) :
    fockMoment N (coneIntegrand A X μ β z v (k, a)) =
      ‖(∏ w : InfinitePlace E, ‖a.val w‖ ^ 2) ^ z‖ₑ * fockMoment N
        (lineTermReal A X β a (realWeil (pairHomInf ((1 : GInf E s'), (k : G E t').1)) v)) := by sorry

lemma exists_integrable_fockMoment_coneIntegrand_le (β : Bool) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (N : ℕ) :
    ∃ φ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ, Integrable φ (haar.prod haar) ∧
      ∀ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        fockMoment N (coneIntegrand A X μ β z v p) ≤ ‖φ p‖ₑ := by sorry

lemma continuous_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) (v : PairFock E s' t') :
    Continuous (coneIntegrand A X μ β z v) := by sorry

lemma integrable_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    Integrable (coneIntegrand A X μ β z v) (haar.prod haar) ∧
      IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z v p ∂haar.prod haar) := by sorry

lemma isSchwartzVector_integral_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneIntegrand A X μ β z v p ∂haar.prod haar) := by sorry

end New.Exchange

end
