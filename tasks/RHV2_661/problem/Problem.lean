import New.Derivatives.Field.ChosenPlaces

open Polynomial Finset ComplexConjugate NumberField

namespace New

section Families

variable {E I J : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [Fintype J]

lemma finiteImage_add_mem {x y : E} (hx : finiteImage id x ∈ Ô E) (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (x + y) ∈ Ô E := by sorry

lemma finiteImage_mul_mem (a : 𝓞 E) {y : E} (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (a * y) ∈ Ô E := by sorry

omit [Fintype I] in

lemma sum_mul_conj_eq_ofReal_iff (t : Finset I) (z : I → ℂ) (r : ℝ) :
    ∑ i ∈ t, z i * conj (z i) = r ↔ r = ∑ i ∈ t, ‖z i‖ ^ 2 := by sorry

lemma IsTightFrame.sumElim {w : I → E} {w' : J → E} {m : I → ℕ} {m' : J → ℕ} {M M' : ℕ}
    (hw : IsTightFrame w m M) (hw' : IsTightFrame w' m' M') :
    IsTightFrame (Sum.elim w w') (Sum.elim m m') (M + M') := by sorry

lemma IsTightFrame.join_family {v : I → J → E} {L : I → ℕ}
    (hv : ∀ i : I, IsTightFrame (v i) 1 (L i)) :
    IsTightFrame (fun x : I × J ↦ v x.1 x.2) 1 (∑ i : I, L i) := by sorry

lemma IsTightFrame.replace_pairs {w : I → E} {M : ℕ} [DecidableEq I] (hw : IsTightFrame w 1 M)
    (pair : J ⊕ J ↪ I) {t : ℤ}
    (h_cross : ∀ σ τ : InfinitePlace E,
      ∑ j : J, Φ σ (w (pair (.inl j))) * conj (Φ τ (w (pair (.inr j)))) +
        ∑ j : J, Φ σ (w (pair (.inr j))) * conj (Φ τ (w (pair (.inl j)))) =
          if σ = τ then (t : ℂ) else 0) :
    ∃ L : ℕ, (L : ℤ) = M + t ∧
      IsTightFrame (Sum.elim (fun i : ↥(univ.map pair)ᶜ ↦ w i)
        fun j : J ↦ w (pair (.inl j)) + w (pair (.inr j))) 1 L := by sorry

end Families

lemma QuadField.exists_algebraMap_eq_of_star_eq {d : ℕ} [PrimeSevenModEight d] {a : QuadField d}
    (ha : star a = a) : ∃ q : ℚ, algebraMap ℚ (QuadField d) q = a := by sorry

lemma exists_eq_intCast_of_mem_quadInt_of_conj_eq {d : ℕ} [PrimeSevenModEight d] {z : ℂ}
    (hz : z ∈ quadInt d) (h_real : conj z = z) : ∃ n : ℤ, z = n := by sorry

namespace Parameters

variable {P : Parameters} {s : ℕ}

open scoped Classical in

lemma finiteImage_mem_iff {y : P.E s} :
    finiteImage id y ∈ Ô (P.E s) ↔
      ∀ w : FinPlace (P.E s), w.valuation (P.E s)
        ((if P.betaKInE s ∈ w.asIdeal then (P.relDifferentGen s : P.E s) else 1) * y) ≤ 1 := by sorry

lemma valuation_galOfPlace (τ : P.Φ s) (w : FinPlace (P.E s)) (y : P.E s) :
    w.valuation (P.E s) (P.galOfPlace s τ y) = (τ • w).valuation (P.E s) y := by sorry

lemma finiteImage_galOfPlace_mem (τ : P.Φ s) {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) :
    finiteImage id (P.galOfPlace s τ y) ∈ Ô (P.E s) := by sorry

lemma phi_betaKInE (τ : P.Φ s) : Φ τ (P.betaKInE s : P.E s) = quadGen P.d := by sorry

lemma exists_natCast_eq_sum_norm_sq {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∃ ν : ℕ, (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by sorry

noncomputable def orbit (y : P.E s) (x : Fin (P.q₁ s) × P.Φ s) : P.E s :=
  P.ζ s ^ x.1.val * P.galOfPlace s x.2 y

lemma isTightFrame_orbit {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) {ν : ℕ}
    (hν : (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2) :
    IsTightFrame (orbit y) 1 (P.q₁ s * ν) := by sorry

abbrev ceilLogQ₁ (P : Parameters) (s : ℕ) : ℕ := Nat.clog 2 (P.q₁ s)

noncomputable def cyclotomicQuotient (P : Parameters) (s : ℕ) : (𝓞 (P.E s))[X] :=
  cyclotomic (P.q₁ s) (𝓞 (P.E s)) /ₘ (X - C (P.zetaInt s))

noncomputable def dualVector (P : Parameters) (s i : ℕ) : P.E s :=
  star (P.betaKInE s : P.E s) ^ P.ceilLogQ₁ s * (P.cyclotomicQuotient s).coeff i /
    P.relDifferentGen s

lemma X_sub_C_mul_cyclotomicQuotient :
    (X - C (P.zetaInt s)) * P.cyclotomicQuotient s = cyclotomic (P.q₁ s) (𝓞 (P.E s)) := by sorry

lemma natDegree_cyclotomicQuotient :
    (P.cyclotomicQuotient s).natDegree = (P.q₁ s).totient - 1 := by sorry

lemma monic_cyclotomicQuotient : (P.cyclotomicQuotient s).Monic := by sorry

lemma trace_coeff_cyclotomicQuotient_div_mul_pow (i k : Fin (P.q₁ s).totient) :
    Algebra.trace P.K (P.E s)
        ((P.cyclotomicQuotient s).coeff i / P.relDifferentGen s * P.ζ s ^ k.val) =
      if k = i then 1 else 0 := by sorry

lemma sum_dualVector_mul_conj (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ (P.dualVector s i) * conj (Φ τ ((P.ζ s)⁻¹ ^ i.val)) =
      if σ = τ then conj (quadGen P.d) ^ P.ceilLogQ₁ s else 0 := by sorry

lemma sum_mul_conj_dualVector (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ ((P.ζ s)⁻¹ ^ i.val) * conj (Φ τ (P.dualVector s i)) =
      if σ = τ then quadGen P.d ^ P.ceilLogQ₁ s else 0 := by sorry

lemma q₁_dvd_pow_ceilLogQ₁ : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.ceilLogQ₁ s := by sorry

lemma finiteImage_dualVector_mem (i : ℕ) : finiteImage id (P.dualVector s i) ∈ Ô (P.E s) := by sorry

lemma isCoprime_of_pow_add_conj_pow_eq {t : ℤ} {j : ℕ} (hj : j ≠ 0)
    (ht : quadGen P.d ^ j + conj (quadGen P.d) ^ j = t) : IsCoprime t (P.q₁ s) := by sorry

lemma exists_pow_add_conj_pow_eq_intCast (j : ℕ) :
    ∃ t : ℤ, quadGen P.d ^ j + conj (quadGen P.d) ^ j = t := by sorry

lemma one_lt_q₁ : 1 < P.q₁ s := by sorry

noncomputable def dualResolutionFactor (P : Parameters) (s : ℕ) : ℂ :=
  P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 : ℝ) +
    (quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s)

lemma isTightFrame_sumElim_inv_pow_orbit {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2) :
    IsTightFrame
      (Sum.elim (fun i : Fin (P.q₁ s) ↦ (P.ζ s)⁻¹ ^ i.val)
        fun x : Fin (P.q₁ s).totient × Fin (P.q₁ s) × P.Φ s ↦ orbit (P.dualVector s x.1) x.2)
      1 (P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i)) := by sorry

lemma exists_isTightFrame_factor_eq_add {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2)
    {t : ℤ} (ht : quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s = t) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℤ) = P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i : ℕ) + t ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by sorry

lemma exists_isTightFrame_coprime (P : Parameters) (s : ℕ) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℂ) = P.dualResolutionFactor s ∧
      h.Coprime (P.q₁ s) ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by sorry

lemma norm_map_zeta_mul_dualVector {p : ℕ} [Fact p.Prime] {φ : P.E s →+* ℂ_[p]}
    (hβ : P.betaKInE s ∈ (placeOfEmb φ).asIdeal) :
    ‖φ (P.ζ s * P.dualVector s ((P.q₁ s).totient - 1))‖ = 1 / ‖φ (P.relDifferentGen s)‖ := by sorry

def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

lemma exists_hasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ y : P.E s, (y = 1 ∨ y = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1)) ∧
      P.HasUnitLinearForm s p y := by sorry

lemma exists_isTightFrame_of_coprime {h : ℕ} {I : Type} [Fintype I] {v : I → P.E s}
    (hv : IsTightFrame v 1 h) (h_coprime : h.Coprime (P.q₁ s)) {m R : ℕ}
    (h_large : P.q₁ s * h + R * (P.q₁ s + h) ≤ m) :
    ∃ c : Fin (P.q₁ s) ⊕ I → ℕ,
      IsTightFrame (Sum.elim (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) v) c m ∧
      ∀ j : Fin (P.q₁ s) ⊕ I, R ≤ c j := by sorry

lemma norm_coeff_cyclotomic_le (j : ℕ) : ‖(cyclotomic (P.q₁ s) ℂ).coeff j‖ ≤ 2 ^ P.q₀ := by sorry

lemma norm_phi_coeff_cyclotomicQuotient_le (τ : P.Φ s) (i : ℕ) :
    ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ ≤ P.q₁ s * 2 ^ P.q₀ := by sorry

lemma norm_quadGen_le : ‖quadGen P.d‖ ≤ P.d := by sorry

lemma norm_phi_dualVector_le {τ : P.Φ s} (h_different : 1 ≤ ‖Φ τ (P.relDifferentGen s : P.E s)‖)
    (i : ℕ) : ‖Φ τ (P.dualVector s i)‖ ≤ P.d ^ P.ceilLogQ₁ s * (P.q₁ s * 2 ^ P.q₀) := by sorry

lemma ceilLogQ₁_le : P.ceilLogQ₁ s ≤ P.q₀ + 3 * s + 10 := by sorry

end Parameters

namespace Data

open Parameters Real

variable {P : Parameters} (D : Data P)

lemma one_le_norm_phi_relDifferentGen (τ : D.Φ) :
    1 ≤ ‖Φ τ (P.relDifferentGen D.towerExp : D.E)‖ := by sorry

lemma hasLogUpper_pow_ceilLogQ₁ :
    D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by sorry

lemma le_b_of_eq_dualResolutionFactor {h : ℕ}
    (h_length : (h : ℂ) = P.dualResolutionFactor D.towerExp) : (h : ℝ) ≤ D.b := by sorry

theorem exists_short_isTightFrame_coprime :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → D.E),
      h.Coprime D.q₁ ∧
      1 ≤ h ∧
      (h : ℝ) ≤ D.b ∧
      IsTightFrame v 1 h ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ y : D.E,
        ((∃ i : Fin D.q₁, P.ζ D.towerExp ^ i.val = y) ∨ ∃ i : I, v i = y) ∧
        P.HasUnitLinearForm D.towerExp p y := by sorry

theorem exists_isTightFrame :
    ∃ (I : Type) (_ : Fintype I) (v : I → D.E) (c : I → ℕ),
      IsTightFrame v c D.M ∧
      (∀ i : I, 6 * D.f * D.b ≤ c i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : I, P.HasUnitLinearForm D.towerExp p (v i) := by sorry

end Data

end New
