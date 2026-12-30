import Lib.CM.Sigma.Basic
import Lib.GLn.SchurModule.Basic
import Lib.General.Algebra.AdicCompletion

section PadicSeriesDefs

variable {p : ℕ} [Fact p.Prime] {σ : Type}

noncomputable abbrev New.seriesToCp : MvPowerSeries σ (valRingCp p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (σ := σ) (valRingCp p).subtype

@[simp]
lemma New.seriesToCp_smul (k : valRingCp p) (f : MvPowerSeries σ (valRingCp p)) :
    seriesToCp (p := p) (σ := σ) (k • f) = (k : ℂ_[p]) • seriesToCp f := by sorry

end PadicSeriesDefs

section IntegralSeries

open MvPowerSeries PowerSeries

namespace New

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by sorry

lemma map_pderiv (Ψ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map Ψ (pderiv i f) = pderiv i (MvPowerSeries.map Ψ f) := by sorry

@[simp]
lemma isUnit_integer_iff_norm_eq_one {c : valRingCp p} : IsUnit c ↔ ‖(c : ℂ_[p])‖ = 1 := by sorry

@[simp]
lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
    MvPowerSeries.constantCoeff (linearSeries c) = 0 := by sorry

end New

end IntegralSeries

section JetChainRule

open MvPowerSeries Finset WithPiTopology

lemma New.continuous_pderiv_of_continuousMul {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [ContinuousMul R] (i : σ) : Continuous (pderiv (R := R) i) := by sorry

variable {ι : Type _} {κ : Type _} {R : Type _} [CommRing R] [Fintype ι] in

@[simp]
lemma New.pderiv_subst {a : ι → MvPowerSeries κ R} (ha : HasSubst a) (k : κ)
    (F : MvPowerSeries ι R) :
    pderiv k (subst a F) = ∑ i : ι, (pderiv i F).subst a * pderiv k (a i) := by sorry

lemma New.jet_subst_linearSeries {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (P : MvPolynomial κ R) :
    ∀ F : MvPowerSeries ι R,
      jet R P (subst (fun i : ι ↦ linearSeries (M i)) F) = jet R (linSubst M P) F := by sorry

end JetChainRule

section PadicExp

open PowerSeries Nat List

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

noncomputable abbrev expSubst (a : MvPowerSeries σ ℂ_[p]) : MvPowerSeries σ ℂ_[p] :=
  (exp ℂ_[p]).subst a

@[simp]
lemma constantCoeff_subst_of_constantCoeff_eq_zero (a : MvPowerSeries σ ℂ_[p])
    (ha : a.constantCoeff = 0) (f : ℂ_[p]⟦X⟧) :
    (subst a f).constantCoeff = constantCoeff f := by sorry

lemma expSubst_add (a : MvPowerSeries σ ℂ_[p]) {b : MvPowerSeries σ ℂ_[p]}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    expSubst (a + b) = expSubst a * expSubst b := by sorry

lemma expSubst_sum {I : Type*} {t : Finset I} {a : I → MvPowerSeries σ ℂ_[p]}
    (h_const : ∀ i : I, (a i).constantCoeff = 0) :
    expSubst (t.sum a) = ∏ i ∈ t, expSubst (a i) := by sorry

lemma norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by sorry

lemma padicValNat_factorial_mem_Icc {n K : ℕ} (hn : n < p ^ K) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := by sorry

lemma rpow_le_norm_factorial {n : ℕ} : p ^ (-(n / (p - 1)) : ℝ) ≤ ‖(n ! : ℂ_[p])‖ := by sorry

@[simp]
lemma subst_rescale_eq_subst_smul {c : ℂ_[p]} (a : MvPowerSeries σ ℂ_[p]) (ha : HasSubst a)
    (f : ℂ_[p]⟦X⟧) :
    (rescale c f).subst a = f.subst (c • a) := by sorry

end New

end PadicExp

section JetRename

open MvPolynomial Finsupp

lemma New.jet_rename {σ τ R : Type} (e : σ ↪ τ) [CommRing R] {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (h : rename e P = Q) (F : MvPowerSeries σ R) :
    jet R Q (F.rename e) = jet R P F := by sorry

end JetRename
