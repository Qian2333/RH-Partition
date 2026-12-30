import New.Derivatives.Vacuum.JetIntegrality
import New.Derivatives.Vacuum.ShortVectors

open NumberField ComplexConjugate

namespace New

section Frames
variable {E I n : Type} [DecidableEq n] [Field E] [CMType E]

noncomputable def resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) : n → E :=
  Pi.single j.2 (w j.1 / ν)

lemma dagger_resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) (x : InfinitePlace E × n) :
    dagger (resolutionVectors w ν j) x = if x.2 = j.2 then conj (Φ x.1 (w j.1)) / ν else 0 := by sorry

lemma IsTightFrame.isResolution [WeilData E] [Fintype I] [Fintype n] {w : I → E} {b k : ℕ}
    (hw : IsTightFrame w 1 (b * b)) (hb : b ≠ 0) (hk : k ≠ 0) :
    IsResolution (resolutionVectors (n := n) w (b * k)) fun _ : I × n ↦ k * k := by sorry

end Frames

lemma Parameters.isResolution_resolutionVectors_zeta_pow (P : Parameters) (s : ℕ) (n : Type)
    [Fintype n] [DecidableEq n] :
    IsResolution (resolutionVectors (n := n)
      (fun x : (Σ _ : Fin (P.q₁ s), Fin (P.q₁ s)) ↦ P.ζ s ^ (x.fst : ℕ)) (P.q₁ s)) fun _ ↦ 1 := by sorry

lemma CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p])
    {δ : ℂ} {N : ℕ} (hδ : δ ∈ quadInt d) (hδ_ne : δ ≠ 0) (hN : δ * conj δ = N) {y : I → ℂ}
    (hy : ∀ i : I, δ * y i ∈ C.Λ) :
    ∃ H ∈ C.multiSeriesRing μ,
      ∏ i : I, (taylorVia ιₚ (C.twistedTranslate 1 (y i) C.θ)).subst
        (linearSeries (ιₚ (conj δ) • μ i)) = C.thetaProd μ (fun _ : I ↦ N) * H := by sorry

namespace Parameters
open Space Fintype QuadField CMLattice

section RationalTranslates
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

lemma ne_zero_of_prime_coprime {k : ℕ} (hk : p.Coprime k) : k ≠ 0 := by sorry

omit [Fact p.Prime] in

lemma mem_integralAfter_of_nsmul_mem {δ : 𝓞 P.K} {ν : ℕ} (hν : p.Coprime ν) {y : n → 𝔸f (P.E s)}
    (hy : ν • y ∈ stdLattice (P.E s) n) :
    y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by sorry

lemma finiteImage_resolutionVectors_mem [DecidableEq n] {I : Type} {w : I → P.E s}
    (hw : ∀ i : I, finiteImage w i ∈ Ô (P.E s)) {ν : ℕ} (hν : p.Coprime ν) (j : I × n) :
    finiteImage (resolutionVectors w ν j) ∈
      integralAfter (1 : 𝓞 P.K) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by sorry

variable [Fintype n]

lemma exists_coprime_mul_mem_of_mem_integralAfter {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 P.K) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ m : ℕ, p.Coprime m ∧ ∀ c : n, m * x c ∈ Ô (P.E s) := by sorry

lemma exists_rho_finiteImage_eq_and_coprime_mul_mem [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {F : 𝒮 V} (hF : F ∈ V.finitePart) {δ : 𝓞 P.K}
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ (γ : n → P.E s) (m : ℕ),
      V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧
      p.Coprime m ∧
      ∀ c : n, finiteImage id (m * (algebraMap P.K (P.E s) δ * γ c)) ∈ Ô (P.E s) := by sorry

end RationalTranslates

lemma exists_coprime_isTightFrame_sq (P : Parameters) (s p : ℕ) [Fact p.Prime] :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → P.E s), IsTightFrame w 1 (b * b) := by sorry

lemma mul_neg_sum_mul_conj_mem_cmCurve_lattice {P : Parameters} {s : ℕ} {δ : 𝓞 P.K} {m b k : ℕ}
    {γ w : P.E s} (hγ : finiteImage id (m * (algebraMap P.K (P.E s) δ * γ)) ∈ Ô (P.E s))
    (hw : finiteImage id w ∈ Ô (P.E s)) (hb : b ≠ 0) (h_dvd : m * b ∣ k) :
    (k * δ : ℂ) * -(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ γ * conj (Φ τ w)) ∈
      P.cmCurve.Λ := by sorry

section VacuumExpansion
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ}

lemma intVacuum_eq_sum_smul_vacElem {V : Space (E P s) n ε} {Y : Type} [Fintype Y]
    {c : Y → ℂ} {x : Y → n → 𝔸f (P.E s)} {M : ℂ} (hM : M ≠ 0)
    (h_sum : ∑ i : Y, c i * V.vacElem (finVec (x i)) = M) :
    intVacuum V = ∑ i : Y, (M⁻¹ * intVacuum V (finVec (x i))) • c i • V.vacElem := by sorry

variable {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

omit [V.IsStd] in

lemma exists_finHeisenbergOp_rho_eq_smul (x y : n → 𝔸f (P.E s)) (F : 𝒮 V) :
    ∃ c : embValRing, V.finHeisenbergOp x (V.ϱ (finVec y) F) = c • V.ϱ (finVec (x + y)) F := by sorry

variable (V p) in

structure IsVacuumExpansion (b : ℕ) {I : Type} [Fintype I] (w : I → P.E s) (F : 𝒮 V)
    {J : Type} [Fintype J] (y : J → n → 𝔸f (P.E s)) (a : J → embValRing) : Prop where

  coprime : p.Coprime b

  isTightFrame : IsTightFrame w 1 (b * b)

  mem_finitePart : F ∈ V.finitePart

  nsmul_mem_stdLattice (j : J) : b • y j ∈ stdLattice (P.E s) n

  intVacuum_eq_sum : intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F

  jetSeries_eq_prod (γ : n → P.E s) (c : ℂ) :
    V.jetSeries (c * (P.areaScale / P.cmPeriod)) (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1
        (-(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))))
        P.cmCurve.θ)).subst (linearSeries (c • dagger (resolutionVectors w b i)))

open scoped Pointwise in

lemma exists_intVacuum_eq_sum_of_isThetaFunction {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V}
    (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
      intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F := by sorry

end VacuumExpansion

open scoped Pointwise in

lemma exists_isVacuumExpansion {P : Parameters} {s : ℕ} {n : Type} (p : ℕ) [Fact p.Prime]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [V.IsStd] [PadicPlace p] :
    ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V)
      (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      IsVacuumExpansion p V b w F y a := by sorry

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

variable (V) in

def thetaMultiples {J : Type} [Fintype J] (μ : J → InfinitePlace (P.E s) × n → ℂ_[p]) (c : ℂ)
    (Θ : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p]) : Submodule embValRing (𝒮 V) where
  carrier := {g : 𝒮 V | ∃ H ∈ P.cmCurve.multiSeriesRing μ, (V.jetSeries c g).map ιₚ = Θ * H}
  zero_mem' := ⟨0, zero_mem (P.cmCurve.multiSeriesRing μ), by simp⟩
  add_mem' := by
    rintro g g' ⟨H, hH, hg⟩ ⟨H', hH', hg'⟩
    exact ⟨H + H', add_mem hH hH', by rw [map_add, map_add, hg, hg', mul_add]⟩
  smul_mem' := by
    rintro a g ⟨H, hH, hg⟩
    refine ⟨ιₚ a • H, P.cmCurve.smul_mem_multiSeriesRing a.2 hH, ?_⟩
    rw [mul_smul_comm, ← hg]
    change MvPowerSeries.map ιₚ (V.jetSeries c ((a : ℂ) • g)) =
      ιₚ a • MvPowerSeries.map ιₚ (V.jetSeries c g)
    simp [MvPowerSeries.smul_eq_C_mul]

lemma map_linearSeries_smul_dagger_resolutionVectors {I : Type} (w : I → P.E s) (b : ℕ) {k : ℕ}
    (hk : k ≠ 0) (c : ℂ) (i : I × n) :
    (linearSeries (conj c • dagger (resolutionVectors w b i))).map ιₚ =
      linearSeries (ιₚ (conj (k * c)) • daggerForms (resolutionVectors w (b * k)) i) := by sorry

omit [V.IsStd] in

lemma mem_thetaMultiples_of_jetSeries_eq_prod {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {I : Type} [Fintype I] {w : I → P.E s} {b k : ℕ} (hk : k ≠ 0)
    {t : I × n → ℂ} (ht : ∀ i : I × n, (k * δ : ℂ) * t i ∈ P.cmCurve.Λ) {c : ℂ} {g : 𝒮 V}
    (hg : V.jetSeries c g =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (conj (δ : ℂ) • dagger (resolutionVectors w b i)))) :
    g ∈ thetaMultiples V (daggerForms (resolutionVectors w (b * k))) c
      (P.cmCurve.thetaProd (daggerForms (resolutionVectors w (b * k))) (fun _ : I × n ↦ k * k) ^
        N) := by sorry

lemma exists_jetSeries_map_eq_thetaProd_pow_mul {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
        (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) f).map ιₚ =
          P.cmCurve.thetaProd (daggerForms u) m ^ N * H := by sorry

end Parameters

end New
