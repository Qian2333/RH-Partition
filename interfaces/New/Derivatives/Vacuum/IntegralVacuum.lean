import Lib.CM.FiniteLattices
import Lib.Weil.Construction.CanonicalTheta
import New.Derivatives.Vacuum.TightFrames

noncomputable section

namespace New.Parameters

section RankOne

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

lemma exists_norm_gal_torsion_value_le (P : Parameters) : ∃ M : ℝ, ∀ (σ : Gal(ℂ/K P)) (x : K P),
    ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M := by sorry

lemma exists_smul_vac_eq_sum {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hθ : V.θ F = 1) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by sorry

noncomputable def zetaCoord (P : Parameters) (s : ℕ) (k : Fin (P.q₁ s)) (y : P.E s) : K P :=
  -Algebra.trace P.K (P.E s) (y * star (P.ζ s ^ k.val)) / P.q₁ s

lemma zetaCoord_smul {P : Parameters} {s : ℕ} (k : Fin (P.q₁ s)) (a : K P) (y : P.E s) :
    P.zetaCoord s k (a • y) = a * P.zetaCoord s k y := by sorry

section ThetaProduct

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ}

def zetaCoordThetaTranslate (C : CMLattice P.d) (Ω : ℂˣ) (k : Fin (P.q₁ s)) (y : P.E s) : ℂ → ℂ :=
  C.twistedTranslate 1 (P.zetaCoord s k y * Ω) C.θ

def zetaLinearSeries [DecidableEq n] (Ω : ℂˣ) (c : ℂ) (k : Fin (P.q₁ s)) (j : n) :
    MvPowerSeries (NumberField.InfinitePlace (P.E s) × n) ℂ :=
  linearSeries fun y : NumberField.InfinitePlace (P.E s) × n ↦ if y.2 = j then
    Ω.val / P.q₁ s / P.areaScale * c * starRingEnd ℂ (Φ y.1 (P.ζ s ^ k.val)) else 0

structure IsThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) (C : CMLattice P.d) (Ω : ℂˣ)
    (e : ℕ+) (F : 𝒮 V) : Prop where

  mem_finitePart : F ∈ V.finitePart

  theta_translate (γ : n → P.E s) : V.θ (V.ϱ (finVec (finiteImage γ)) F) =
    ∏ k : Fin (P.q₁ s), ∏ j : n, zetaCoordThetaTranslate C Ω k (γ j) 0 ^ P.q₁ s

  jetSeries_translate (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) = ∏ k : Fin (P.q₁ s), ∏ j : n,
      (taylorAtZero (zetaCoordThetaTranslate C Ω k (γ j))).subst (zetaLinearSeries Ω c k j) ^ P.q₁ s

  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec x))‖ ≤ 1

  isThetaFunction :
    IsThetaFunction (star (P.q₁ s * e : P.E s) • idealLattice (P.E s) n) (entireTheta F)

lemma IsThetaProduct.theta_eq_one [DecidableEq n] {V : Space (P.E s) n ε} {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {F : 𝒮 V} (hF : IsThetaProduct V C Ω e F) : V.θ F = 1 := by sorry

lemma exists_isThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ∃ F : 𝒮 V, IsThetaProduct V C Ω e F := by sorry

lemma exists_isThetaProduct_cmCurve [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F := by sorry

lemma IsThetaProduct.exists_smul_vacElem_eq_sum [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {F : 𝒮 V} (hF : IsThetaProduct V C Ω 1 F) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
      card Γ = (P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by sorry

end ThetaProduct

lemma sq_q₁_pow_card_infinitePlace_le (P : Parameters) (s : ℕ) :
    (((P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) ≤
      rexp (P.q₁ s) ^ (2 * P.q₁ s) := by sorry

lemma exists_mul_vacElem_integral_bounded (P : Parameters) : ∃ C : ℕ, ∀ s : ℕ, ∃ c ≠ (0 : ℂ),

    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧

    ∀ (σ : Gal(ℂ/K P)) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C * P.q₁ s ^ 2) := by sorry

def vacuumBoundConst (P : Parameters) : ℕ := P.exists_mul_vacElem_integral_bounded.choose

end RankOne

section StandardDataDefs

open NumberField Valued Submodule Fintype

structure IsVacuumScale (P : Parameters) (s : ℕ) (c : ℂ) : Prop where

  ne_zero : c ≠ 0

  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1

  norm_gal_le (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2)

def vacuumScale (P : Parameters) (s : ℕ) : ℂ :=
  (P.exists_mul_vacElem_integral_bounded.choose_spec s).choose

theorem isVacuumScale_vacuumScale (P : Parameters) (s : ℕ) :
    P.IsVacuumScale s (P.vacuumScale s) := by sorry

variable {P : Parameters} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε)

def intVacuum : 𝒮 V := P.vacuumScale s ^ card n • V.vacElem

def integralAfter (δ : 𝓞 P.K) (S : FinPlace (P.E s) → Prop) : AddSubgroup (n → 𝔸f (P.E s)) where
  carrier := {x : n → 𝔸f (P.E s) | ∀ (i : n) (w : FinPlace (P.E s)), S w →
    v (evalAt w (algebraMap P.K (P.E s) δ * x i)) ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  neg_mem' hx i w hw := by simpa using hx i w hw

def standardData {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.K) : Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (intVacuum V) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

end StandardDataDefs

section IntegralVacuum

open Fintype Space

@[simp] lemma vacuumScale_ne_zero (P : Parameters) (s : ℕ) : vacuumScale P s ≠ 0 := by sorry

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space (P.E s) n ε} [V.IsStd]

lemma intVacuum_finVec_eq_prod {x : n → 𝔸f (P.E s)} : intVacuum V (finVec x) =
    ∏ i : n, P.vacuumScale s * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit ↦ x i) := by sorry

lemma norm_intVacuum_le_one {x : n → 𝔸f (P.E s)} {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (intVacuum V (finVec x))‖ ≤ 1 := by sorry

lemma norm_gal_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : Gal(ℂ/K P)) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by sorry

open NumberField InfinitePlace in

lemma exists_algEquiv_norm_eq (P : Parameters) (σ : ℂ ≃+* ℂ) :
    ∃ σ' : Gal(ℂ/P.K), ∀ z : ℂ, ‖σ z‖ = ‖σ' z‖ := by sorry

lemma norm_ringEquiv_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : ℂ ≃+* ℂ) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by sorry

lemma norm_dataInner_self_le {f : 𝒮 V} {M : ℝ}
    (h_bound : ∀ x : n → 𝔸f (P.E s), ‖f (finVec x)‖ ≤ M) :
    ‖V.dataInner f f‖ ≤ M ^ 2 := by sorry

lemma exists_intVacuum_ne_zero : ∃ x : n → 𝔸f (P.E s), intVacuum V (finVec x) ≠ 0 := by sorry

end IntegralVacuum

section ConjugateTranslates

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

lemma bigOmega_pos {P : Parameters} {s : ℕ} : 0 < bigOmega P s := by sorry

@[simp] lemma jetScale_ne_zero {P : Parameters} {s : ℕ} : jetScale P s ≠ 0 := by sorry

lemma norm_gal_periodFactor_div_mul_areaScale_sq (P : Parameters) (s : ℕ) {σ : Gal(ℂ/K P)} {Ω : ℂˣ}
    (h_area : (P.cmCurve.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹ := by sorry

section FixedSpace

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ} [DecidableEq n]

lemma finitePart_le_span_translates {V : Space (P.E s) n ε} {F : 𝒮 V} {c : ℂ} (hc_ne : c ≠ 0)
    {Γ : Type} [Fintype Γ] {a : Γ → n → 𝔸f (P.E s)} {b : n → 𝔸f (P.E s)}
    (hc : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)) :
    V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) := by sorry

lemma map_zetaLinearSeries (σ : Gal(ℂ/K P)) (Ω : ℂˣ) (k : Fin (P.q₁ s)) (j : n) :
    (zetaLinearSeries P.cmPeriod (P.jetScale s) k j).map (σ : ℂ →+* ℂ) =
      (zetaLinearSeries Ω (σ (P.periodFactor s) / Ω * P.areaScale) k j).rename
        (Prod.map (placePerm s σ).symm id) := by sorry

lemma exists_rational_translate_eq {V : Space (P.E s) n ε} {F : 𝒮 V} (hF_mem : F ∈ V.finitePart)
    {β : 𝔸f P.K} {U : P.K → Set (𝔸f P.K)}
    (hU : ∀ x : P.K, U x ∈ nhds (β * algebraMap P.K (𝔸f P.K) x)) (γ : n → P.E s) :
    ∃ a : P.K, V.ϱ (finVec (finAdeleIncl P.K (P.E s) β • finiteImage γ)) F =
        V.ϱ (finVec (finiteImage (a • γ))) F ∧
      ∀ (k : Fin (P.q₁ s)) (i : n),
        algebraMap P.K (𝔸f P.K) (a * P.zetaCoord s k (γ i)) ∈ U (P.zetaCoord s k (γ i)) := by sorry

lemma IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq {V : Space (P.E s) n ε}
    {σ : Gal(ℂ/K P)} {Ω : ℂˣ} {e e' : ℕ+} {F F' : 𝒮 V}
    (hF : IsThetaProduct V P.cmCurve P.cmPeriod e F)
    (hF' : IsThetaProduct V (P.cmCurve.galConjugate σ) Ω e' F') {γ γ' : n → P.E s}
    (h_series : ∀ (k : Fin (P.q₁ s)) (j : n),
      MvPowerSeries.map (σ : ℂ →+* ℂ) (taylorAtZero
        (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (γ j))) =
        taylorAtZero (zetaCoordThetaTranslate (P.cmCurve.galConjugate σ) Ω k (γ' j))) :
    IsJetConjugate σ (placePerm s σ) (P.jetScale s) (σ (P.periodFactor s) / Ω * P.areaScale)
      (V.ϱ (finVec (finiteImage γ)) F) (V.ϱ (finVec (finiteImage γ')) F') := by sorry

end FixedSpace

lemma exists_isJetConjugate_translates (P : Parameters) (s : ℕ) :
    ∃ B : Gal(ℂ/K P) → 𝔸f (P.E s),
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F ∈ V.finitePart, V.θ F = 1 ∧
        V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) ∧
        ∀ σ : Gal(ℂ/K P), ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
          ∀ x : n → 𝔸f (P.E s), IsJetConjugate σ (placePerm s σ) (P.jetScale s) t
            (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F') := by sorry

end ConjugateTranslates

end New.Parameters

end
