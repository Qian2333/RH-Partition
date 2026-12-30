import New.Derivatives.Sharpness.LeastValuation

namespace New

section families

variable {Φ : Type}

structure IsCouplingFamily (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e : Φ → ℕ) : Prop where

  odd : ∀ τ ∈ Φ₀, Odd (e τ)

  eq_of_partner_eq : ∀ τ ∈ Φ₀, ∀ τ₁ ∈ Φ₀, ∀ e' ≤ e τ, Odd e' →
    pr e' τ₁ = pr (e τ) τ → τ₁ = τ ∧ e' = e τ

noncomputable def powerDegree (p : ℕ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) : Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (τ, ()) (p ^ e τ * j τ)

noncomputable def partnerDegree (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) :
    Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (pr (e τ) τ, ()) (j τ)

lemma powerDegree_apply_of_mem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∈ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = p ^ e τ * j τ := by sorry

lemma powerDegree_apply_of_notMem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∉ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = 0 := by sorry

lemma partnerDegree_apply {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} [DecidableEq Φ] (t : Φ) :
    partnerDegree pr Φ₀ e j (t, ()) = ∑ τ ∈ Φ₀ with pr (e τ) τ = t, j τ := by sorry

lemma degree_powerDegree {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (powerDegree p Φ₀ e j).degree = ∑ τ ∈ Φ₀, p ^ e τ * j τ := by sorry

lemma degree_partnerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (partnerDegree pr Φ₀ e j).degree = ∑ τ ∈ Φ₀, j τ := by sorry

end families

end New

open MvPowerSeries Finset Nat

namespace New

section steps
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

lemma exists_pderiv_mul_expSubst {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W)
    (hΞ : Ξ.constantCoeff = 0) (κ : ℂ_[p]) (x : X) : ∃ B : MvPowerSeries X (valRingCp p),
    pderiv x (seriesToCp W * expSubst (κ • seriesToCp Ξ)) =
      (κ • seriesToCp (pderiv x Ξ) + seriesToCp B) *
        (seriesToCp W * expSubst (κ • seriesToCp Ξ)) := by sorry

lemma exists_pderiv_mul_eq_smul {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]}
    {A B : MvPowerSeries Y (valRingCp p)} {y : Y}
    (hG : pderiv y G = (κ • seriesToCp A + seriesToCp B) * G)
    (g : MvPowerSeries Y (valRingCp p)) : ∃ g' : MvPowerSeries Y (valRingCp p),
    pderiv y (seriesToCp g * G) = κ • (seriesToCp g' * G) ∧
      g'.map (residue (valRingCp p)) =
        g.map (residue (valRingCp p)) * A.map (residue (valRingCp p)) := by sorry

lemma exists_jet_mul_prod_X {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]} {ι : Type}
    {t : ι → Y} {A : ι → MvPowerSeries Y (valRingCp p)}
    (hG : ∀ i : ι, ∃ B : MvPowerSeries Y (valRingCp p),
      pderiv (t i) G = (κ • seriesToCp (A i) + seriesToCp B) * G)
    (T : Finset ι) :
    ∃ g : MvPowerSeries Y (valRingCp p),
      g.map (residue (valRingCp p)) = ∏ i ∈ T, (A i).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial Y ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by sorry

noncomputable def pairExponent (ν' ν'' : X →₀ ℕ) : X × Fin 2 →₀ ℕ :=
  ν'.mapDomain (fun x : X ↦ (x, 0)) + ν''.mapDomain fun x : X ↦ (x, 1)

lemma mapDomain_fst_pairExponent (ν' ν'' : X →₀ ℕ) :
    (pairExponent ν' ν'').mapDomain Prod.fst = ν' + ν'' := by sorry

lemma prod_factorial_pairExponent [Fintype X] (ν' ν'' : X →₀ ℕ) :
    ((pairExponent ν' ν'').prod fun (_ : X × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      (∏ x : X, ((ν' x)! : ℂ_[p])) * ∏ x : X, ((ν'' x)! : ℂ_[p]) := by sorry

end steps

section couplings
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ]

open Classical in

lemma IsCouplingFamily.isLowestTerm_pderiv_couplingSum {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ}
    {e : Φ → ℕ} {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e) {τ : Φ} (hτ : τ ∈ Φ₀) :
    IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
          (residue (valRingCp p))))
      (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (l (e τ) 0)) := by sorry

lemma isLowestTerm_zero_one {X R : Type} [Fintype X] [CommRing R] {f : MvPowerSeries X R}
    (hf : f.constantCoeff = 1) : IsLowestTerm 1 f 0 1 := by sorry

lemma IsCouplingFamily.norm_coeff_powerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {j : Φ → ℕ}
    {g U : MvPowerSeries (Φ × Unit) (valRingCp p)}
    (hg : g.map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
        (residue (valRingCp p)) ^ j τ)
    (hU : U.constantCoeff = 1) :
    ‖coeff (powerDegree p Φ₀ e j) (seriesToCp (g * U))‖ = 1 := by sorry

noncomputable def couplingSubst {R : Type} [CommRing R] {n : ℕ} (δ : Fin (n + 1) → R)
    (c : Fin (n + 1)) : Fin 2 → R :=
  ![δ c, if c = 0 then 1 else 0]

lemma norm_couplingSubst_le_one {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]}
    (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1) (c : Fin (n + 1)) (k : Fin 2) :
    ‖couplingSubst δ c k‖ ≤ 1 := by sorry

lemma pderiv_prod_copySubst_couplingSubst {X R : Type} [Fintype X] [CommRing R] {n : ℕ}
    {δ : Fin (n + 1) → R} (hδ : δ 0 = 1) {F L : MvPowerSeries X R} {x : X}
    (hF : pderiv x F = L * F) :
    pderiv (x, 1) (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) =
      copySubst 1 L * ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F := by sorry

lemma coeff_prod_copySubst_rescale {X K I R : Type} [Fintype X] [Fintype K] [Fintype I]
    [CommRing R] (A : I → K → R) (F : MvPowerSeries X R) (ϖ : R) (γ : X × K →₀ ℕ) :
    coeff γ (∏ c : I, copySubst (A c) (F.rescale fun _ : X ↦ ϖ)) =
      ϖ ^ γ.degree * coeff γ (∏ c : I, copySubst (A c) F) := by sorry

omit [Fintype Φ] in

lemma monomial_mul_prod_X_partner {R : Type} [CommRing R] (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ)
    (e j : Φ → ℕ) (ν' : Φ × Unit →₀ ℕ) :
    MvPolynomial.monomial (ν'.mapDomain fun x : Φ × Unit ↦ (x, 0)) (1 : R) *
        ∏ i ∈ Φ₀.sigma fun τ : Φ ↦ range (j τ), .X ((pr (e i.1) i.1, ()), (1 : Fin 2)) =
      .monomial (pairExponent ν' (partnerDegree pr Φ₀ e j)) 1 := by sorry

lemma exists_jet_prod_copySubst_couplingSubst {X ι : Type} [Fintype X] {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W) (hΞ : Ξ.constantCoeff = 0)
    {F : MvPowerSeries X ℂ_[p]} (hF : F = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1) {G : MvPowerSeries (X × Fin 2) ℂ_[p]}
    (hG : G = ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) (t : ι → X) (T : Finset ι) :
    ∃ g : MvPowerSeries (X × Fin 2) (valRingCp p),
      (killCompl (Function.Embedding.sectL X 0) g).map (residue (valRingCp p)) =
        ∏ i ∈ T, (pderiv (t i) Ξ).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial (X × Fin 2) ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i, 1)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by sorry

lemma IsCouplingFamily.norm_coeff_pairExponent {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W * expSubst (κ • seriesToCp (couplingSum {a : ℕ | Odd a} pr l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ := by sorry

end couplings

namespace CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

lemma varpiValuation_mul_add_one_of_inert (h_inert : chiK d p = -1) :
    varpiValuation d p * (p + 1) = 1 / (p - 1) := by sorry

lemma norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) :
    ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) := by sorry

lemma one_lt_norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hp : 2 < p) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) : 1 < ‖ϖ ^ (p + 1) / p‖ := by sorry

omit [PrimeSevenModEight d] in

lemma isUnit_of_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J] [Fintype X]
    {μ : J → X → ℂ_[p]} {m : J → ℕ} {ϖ κ : ℂ_[p]} {W Ξ : MvPowerSeries X (valRingCp p)}
    (hΞ : Ξ.constantCoeff = 0)
    (hW : (C.thetaProd μ m).rescale (fun _ : X ↦ ϖ) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    IsUnit W := by sorry

lemma exists_prod_rescale_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J]
    [Fintype X] {μ : J → X → ℂ_[p]} (m : J → ℕ) {ϖ : ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries X (valRingCp p)),
      δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
      ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ : X ↦ ϖ).rescale (fun _ : X ↦ δ c) =
        seriesToCp U := by sorry

lemma leastValLE_partnerDegree_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      ((∑ τ ∈ Φ₀, (j τ : ℝ)) / (p - 1) - ∑ τ ∈ Φ₀, (j τ : ℝ) -
        varpiValuation d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma leastValLE_six_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (-∑ τ ∈ Φ₀, (j τ : ℝ)) ∧
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      (gammaPrime d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by sorry

end CMLattice

end New
