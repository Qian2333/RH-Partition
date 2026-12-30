import Lib.General.Algebra.SeriesBounds
import Lib.General.Algebra.SeriesCongruences
import Lib.General.NumberTheory.PadicLimitsValuation

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

noncomputable def coupling (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)

noncomputable def couplingSum (S : Set ℕ) (pr : ℕ → Φ → Φ) (l : ℕ → ℕ → valRingCp p) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : S × ℕ, l x.1 x.2 • coupling pr x.1 ^ p ^ x.2

def HasNormalForm (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p)
    (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum S pr l))

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

lemma subst_expSubst {σ τ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    {Z : σ → MvPowerSeries τ ℂ_[p]} (hZ : HasSubst Z) :
    (expSubst g).subst Z = expSubst (g.subst Z) := by sorry

lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (e : ℕ) : (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x : Φ × c, Z x ^ p ^ e * Z (pr e x.1, x.2) := by sorry

lemma rescale_coupling (α : valRingCp p) (e : ℕ) :
    rescale (fun _ : Φ × c ↦ α) (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)) =
      α ^ (p ^ e + 1) • coupling pr e := by sorry

lemma le_order_coupling (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).order := by sorry

lemma hasSum_couplingSum :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • coupling pr x.1 ^ p ^ x.2)
      (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) := by sorry

lemma constantCoeff_couplingSum :
    constantCoeff (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by sorry

lemma hasSum_subst_couplingSum {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (coupling (p := p) pr x.1).subst Z ^ p ^ x.2)
      ((couplingSum S pr l).subst Z) := by sorry

lemma rescale_couplingSum (α : valRingCp p) :
    rescale (fun _ : Φ × c ↦ α) (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      couplingSum S pr fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j := by sorry

lemma norm_coeff_expSubst_smul_le_one {τ : Type} {a : ℂ_[p]} {π : valRingCp p}
    (hπ : ‖a * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {G : MvPowerSeries τ (valRingCp p)}
    (hG : constantCoeff G = 0) {B : ℕ} (h_dvd : ∀ d : τ →₀ ℕ, d.degree ≤ B → π ∣ coeff d G)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) : ‖coeff m (expSubst (a • seriesToCp G))‖ ≤ 1 := by sorry

lemma HasNormalForm.of_dvd_sub {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - couplingSum S pr l)
    (hF : F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ)) :
    HasNormalForm S pr ϖ l F := by sorry

lemma HasNormalForm.exists_subst_eq_mul_expSubst (hF : HasNormalForm S pr ϖ l F) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖ • seriesToCp (Z x)) =
        seriesToCp W *
          expSubst ((ϖ ^ (p + 1) / p) • seriesToCp ((couplingSum S pr l).subst Z)) := by sorry

lemma HasNormalForm.rescale (hF : HasNormalForm S pr ϖ l F) (α : valRingCp p) :
    HasNormalForm S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ (α : ℂ_[p])) := by sorry

lemma HasNormalForm.exists_of_norm_eq (hF : HasNormalForm S pr ϖ l F) (hϖ : ϖ ≠ 0) {ϖ' : ℂ_[p]}
    (h_norm : ‖ϖ'‖ = ‖ϖ‖) : ∃ l' : ℕ → ℕ → valRingCp p, HasNormalForm S pr ϖ' l' F := by sorry

lemma le_order_subst_coupling_pow {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (e j : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ ((coupling (p := p) pr e).subst Z ^ p ^ j).order := by sorry

lemma dvd_coeff_subst_couplingSum {π : valRingCp p} {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) : π ∣ coeff d ((couplingSum S pr l).subst Z) := by sorry

lemma HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm S pr ϖ l F) {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x))‖ ≤ 1 := by sorry

variable [DecidableEq Φ] [DecidableEq c]

open Classical in

noncomputable def partnerPowerSum (pr : ℕ → Φ → Φ) (e : ℕ) (y : Φ × c) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c with (pr e x.1, x.2) = y, X x ^ p ^ e

lemma dvd_pderiv_pow_pow {σ : Type} (G : MvPowerSeries σ (valRingCp p)) {e : ℕ} (he : e ≠ 0)
    (y : σ) : C (p : valRingCp p) ∣ pderiv y (G ^ p ^ e) := by sorry

lemma dvd_pderiv_coupling_sub {e : ℕ} (he : e ≠ 0) (y : Φ × c) :
    C (p : valRingCp p) ∣ pderiv y (coupling pr e) - partnerPowerSum pr e y := by sorry

lemma coeff_partnerPowerSum_self (e : ℕ) (x : Φ × c) :
    coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e (pr e x.1, x.2)) = 1 := by sorry

lemma exists_single_of_coeff_partnerPowerSum_ne_zero {e : ℕ} {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : coeff d (partnerPowerSum (p := p) pr e y) ≠ 0) :
    ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by sorry

lemma le_order_partnerPowerSum (e : ℕ) (y : Φ × c) :
    ((p ^ e : ℕ) : ℕ∞) ≤ (partnerPowerSum (p := p) pr e y).order := by sorry

lemma summable_smul_partnerPowerSum (y : Φ × c) :
    Summable fun e : S ↦ l e 0 • partnerPowerSum (p := p) pr e y := by sorry

lemma dvd_pderiv_couplingSum_sub (hS : 0 ∉ S) (y : Φ × c) :
    C (p : valRingCp p) ∣
      pderiv y (couplingSum S pr l) - ∑' e : S, l e 0 • partnerPowerSum pr e y := by sorry

lemma residue_coeff_pderiv_couplingSum_eq (hS : 0 ∉ S) (y : Φ × c) (d : Φ × c →₀ ℕ) :
    residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) =
      residue (valRingCp p) (∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y)) := by sorry

lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by sorry

lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by sorry

end New
