import Lib.PadicHodge.Kisin.PeriodMatrixBasis

namespace New.Lift.Chart

open Period BPlus Matrix Algebra PowerSeries WittVector Ideal Function NeZero RingHom Finset Nat

variable {p : ℕ} [ThePrime p] {c : Chart} {d : Type} [Fintype d] [DecidableEq d] {t : Gp p}

private lemma exists_E_dvd_xi_sub_p_mul : ∃ b : Ainf, c.E.val ∣ xi - p * b := by sorry

private lemma sub_padicValNat_factorial_add_two_eq (n : ℕ) :
    n - padicValNat p n ! + 2 = n + 1 - padicValNat p (n + 1)! + padicValNat p (n + 1) + 1 := by sorry

private lemma coe_z_eq_seriesMap_X : (c.z : Ainf) = c.seriesMap X := by sorry

lemma tau_dvd_of_dvd_E_pow_mul {h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus tau ∣ ainfToBPlus (c.E ^ h * a)) : tau ∣ a := by sorry

lemma tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul {m n h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau ^ m * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) :
    tau ^ m * c.z ^ n ∣ a := by sorry

lemma tau_mul_z_pow_dvd_of_dvd_E_pow_mul {n h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) : tau * c.z ^ n ∣ a := by sorry

lemma tau_pow_dvd_of_dvd_E_pow_mul {m h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau ^ m) ∣ ainfToBPlus (c.E ^ h * a)) : tau ^ m ∣ a := by sorry

lemma mem_S_of_E_pow_mul_mem_bicommutant {h : ℕ} {a : Ainf}
    (h_mem : ainfToBPlus (c.E ^ h * a) ∈ c.bicommutant) : a ∈ c.S := by sorry

theorem exists_E_pow_mul_eq_tau_pow_mul_iff {m : ℕ} {a : Ainf} :
    (∃ h : ℕ, ∃ y ∈ c.bicommutant, ainfToBPlus (c.E ^ h * a) = ainfToBPlus (tau ^ m) * y) ↔
      ∃ s : c.S, a = tau ^ m * s := by sorry

lemma frobEnd_pow_ainfToBPlus (l : ℕ) (s : c.S) :
    (frobEnd ^ l) (ainfToBPlus s.val) = ainfToBPlus ((c.φ ^ l) s).val := by sorry

@[simp]
lemma frobEnd_pow_ainfToBPlus_z (l : ℕ) :
    (frobEnd ^ l) (ainfToBPlus c.z) = ainfToBPlus c.z ^ p ^ l := by sorry

lemma tau_mul_z_dvd_smul_sub (ht_fixes : c.FixesThetaZ t) {y : BPlus} (hy : y ∈ c.bicommutant) :
    ainfToBPlus (tau * c.z) ∣ t • y - y := by sorry

lemma exists_z_pow_eq {n N : ℕ} (h_le : c.e * n ≤ N) :
    ∃ y : Amax, ainfToBPlus c.z ^ N = p ^ n * algebraMap Amax BPlus y := by sorry

lemma exists_p_pow_mul_ev_eq_add_z_pow_mul {N : ℕ} {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (D : ℕ) (G : c.S⟦X⟧) :
    ∃ s : c.S, ∃ G' : c.S⟦X⟧,
      p ^ (2 * D) * ev G = ainfToBPlus s + ainfToBPlus c.z ^ (N * D) * ev G' := by sorry

lemma extendedCoord_oneIndex_ev {N : ℕ} (hN : 0 < N) {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (G : c.S⟦X⟧) :
    c.extendedCoord c.oneIndex (ev G) = ev G := by sorry

def natCongruentSet (c : Chart) (M : Matrix d d BPlus) (A : ℕ) : Set (d → c.S) :=
  {y : d → c.S |
    ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i}

omit [DecidableEq d] in
lemma mem_natCongruentSet {M : Matrix d d BPlus} {A : ℕ} {y : d → c.S} :
    y ∈ natCongruentSet c M A ↔
      ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i := by sorry

lemma pow_smul_mem_span_of_unit {N : ℕ} (hN : 0 < N) {ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax}
    {ev : c.S⟦X⟧ →ₐ[c.S] BPlus} (h_ev : ∀ G : c.S⟦X⟧, ev G = algebraMap Amax BPlus (ev₀ G))
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (V : (Matrix d d c.S⟦X⟧)ˣ) {A δ : ℕ}
    (h_le : c.e * A ≤ N * δ) (x : d → c.S) :
    p ^ (4 * δ) • x ∈ Submodule.span c.S (natCongruentSet c (V.val.map ev) A) := by sorry

lemma exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val)
    {G : Matrix d d Ainf} {Y : Matrix d d BPlus} (hY : t • Y = Y * G.map ainfToBPlus)
    (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j) {i : d} {n q : ℕ} {A : d → Ainf} {W : d → BPlus}
    (hW : ∀ j : d, W j ∈ c.bicommutant)
    (hA : ∀ j : d, ainfToBPlus (A j) = q • Y i j - ainfToBPlus c.z ^ (n + 1) * W j) (j : d) :
    ∃ s : c.S, ∃ W' ∈ c.bicommutant,
      ainfToBPlus s = p ^ (padicValNat p (n + 1) + 1) * W j - ainfToBPlus c.z * W' := by sorry

lemma exists_ev_eq_frobEnd_pow (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val) {l : ℕ}
    {ev : c.S⟦X⟧ →ₐ[c.S] BPlus} (hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X)
    (hz : ainfToBPlus c.z ∣ ev X) {G : Matrix d d Ainf} {Y W : Matrix d d BPlus}
    (hY : t • Y = Y * G.map ainfToBPlus) (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j)
    (hW : ∀ i j : d, W i j ∈ c.bicommutant) (hYW : Y = 1 + ainfToBPlus c.z • W) (i j : d) :
    ∃ f : c.S⟦X⟧, ev f = p ^ 2 * (frobEnd ^ l) (W i j) := by sorry

private lemma exists_algHom_z_pow_eq_p_pow_two_mul {l : ℕ} (hl : 3 * c.e ≤ p ^ l) :
    ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax,
      ainfToBPlus c.z ^ p ^ l = p ^ 2 * algebraMap Amax BPlus (ev₀ X) := by sorry

private lemma exists_mul_eq_one_add_z_smul {Z Z' : Matrix d d BPlus} {h : ℕ}
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hZ' : Z' * Z = c.E ^ h • 1) :
    ∃ B W : Matrix d d BPlus,
      (∀ g : Gp p, FixesLambda c.f g → ∀ i j : d, g • B i j = B i j) ∧
      (∀ i j : d, W i j ∈ c.bicommutant) ∧
      B * Z = 1 + ainfToBPlus c.z • W := by sorry

structure IsRadiusFactorization (c : Chart) (Z : Matrix d d BPlus) (l b : ℕ)
    (V : (Matrix d d Amax)ˣ) (C : Matrix d d BPlus) : Prop where

  smul_C_eq : ∀ g : Gp p, FixesLambda c.f g → g • C = C

  map_frobEnd_eq :
    Z.map frobEnd^[l] = (c.frobE l).val ^ b • (C * V.val.map (algebraMap Amax BPlus))

  pow_smul_mem_span (A δ : ℕ) (h_le : c.e * A ≤ p ^ l * δ) (x : d → c.S) :
    p ^ (4 * δ) • x ∈
      Submodule.span c.S (natCongruentSet c (V.val.map (algebraMap Amax BPlus)) A)

lemma radius_lemma (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val) {Z Z' : Matrix d d BPlus}
    {h : ℕ} (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hZ' : Z' * Z = c.E ^ h • 1)
    {G : Matrix d d Ainf} (hG : t • Z = Z * G.map ainfToBPlus) {l : ℕ} (hl : 3 * c.e ≤ p ^ l)
    (b : ℕ) :
    ∃ (V : (Matrix d d Amax)ˣ) (C : Matrix d d BPlus), IsRadiusFactorization c Z l b V C := by sorry

end New.Lift.Chart
