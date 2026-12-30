import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

section Parameters

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

@[local grind]
structure New.Parameters where

  q₀ : ℕ

  d : ℕ

  dvd_q₀ : 18480 ∣ q₀

  d_prime : d.Prime

  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

instance : NeZero P.q₀ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def _root_.New.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma _root_.New.mul_lt_l₀ (s : ℕ) : 27 * s < l₀ s := by sorry

lemma _root_.New.l₀_le_mul {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by sorry

def _root_.New.towerDeg : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

lemma _root_.New.towerDeg_eq (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := by sorry

abbrev q₁ : ℕ := P.q₀ * towerDeg s

lemma two_dvd_q₀ : 2 ∣ P.q₀ := by sorry

lemma three_dvd_q₀ : 3 ∣ P.q₀ := by sorry

lemma dvd_d_add_one_div_four_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 := by sorry

lemma sixty_four_lt_d : 64 < P.d := by sorry

lemma chiK_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 := by sorry

lemma thirteen_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (h_ne : chiK P.d p ≠ 1) : 13 ≤ p := by sorry

abbrev K : IntermediateField ℚ ℂ := QuadField P.d

def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)
  deriving NeZero

lemma q₁_mul_d_dvd_q₂ {P : Parameters} {s : ℕ} : q₁ P s * P.d ∣ P.q₂ s := by sorry

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d := by sorry

def E : Type := CyclotomicField (P.q₁ s) P.K
  deriving Field, Algebra P.K, NumberField

protected abbrev Φ : Type := InfinitePlace (P.E s)

def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / rootDiscr (P.E s))

instance : IsCyclotomicExtension {P.q₁ s} P.K (P.E s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.q₁ s) P.K) := by sorry

def toCycloField {P : Parameters} {s : ℕ} : E P s →ₐ[ℚ] cycloField (P.q₁ s * P.d) :=
  have hζ := zeta_spec (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d))

  let := (QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).toAlgebra

  (SplittingField.lift _ (by
    simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le (mul_comm ..))])).toRatAlgHom

instance : IsAbelianGalois ℚ (P.E s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsAbelianGalois P.K (P.E s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsTotallyComplex (P.E s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ}
    (h_mk : InfinitePlace.mk φ.toRingHom = InfinitePlace.mk ψ.toRingHom) : φ = ψ := by sorry

instance : CommGroup (P.Φ s) :=
  (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦ InfinitePlace.mk (lift.comp g.toAlgHom).toRingHom)
    (by
      refine ⟨fun g g' h ↦ AlgEquiv.ext fun x ↦ ?_, fun w ↦ ?_⟩
      · exact lift.injective (AlgHom.congr_fun (P.algHom_eq_of_mk_eq s h) x)
      ·

        obtain ⟨g, hg⟩ : ∃ g : Gal(P.E s/P.K),
            g • InfinitePlace.mk (lift : P.E s →ₐ[P.K] ℂ).toRingHom = w :=
          exists_smul_eq_of_comap_eq (k := P.K) (by subsingleton)
        exact ⟨g⁻¹, hg⟩)).symm.commGroup

def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ :=
  (P.galOfPlace s).trans (autEquivPow (P.E s) (P.irreducible_cyclotomic s))

def placeOfInt (ν : ℤ) : P.Φ s :=
  if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1

def placeClass {s m : ℕ} (d : m ∣ P.q₁ s) : P.Φ s →* (ZMod m)ˣ :=
  (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom

def ζ : P.E s := zeta (P.q₁ s) P.K (P.E s)

instance : CMType (P.E s) where
  Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).toRingHom
  mk_Φ := (P.galOfPlace s).left_inv

@[simp]
lemma phi_algebraMap (v : InfinitePlace (P.E s)) (x : P.K) :
    Φ v (algebraMap P.K (P.E s) x) = x := by sorry

end New.Parameters

end Parameters

section InfinitePlaces

open IsCyclotomicExtension Finset Polynomial Complex Fintype ZMod NeZero

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by sorry

lemma expand_towerDeg_cyclotomic :
    expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by sorry

lemma numInfPlaces_E (s : ℕ) : Core.numInfPlaces (P.E s) = towerDeg s * P.q₀.totient := by sorry

lemma card_placeClass_eq_one_eq_towerDeg (h_dvd : P.q₀ ∣ P.q₁ s) :
    #{v : P.Φ s | P.placeClass h_dvd v = 1} = towerDeg s := by sorry

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := by sorry

lemma phi_mul (v v' : P.Φ s) (x : P.E s) : Φ (v * v') x = Φ v (P.galOfPlace s v' x) := by sorry

@[simp]
lemma star_zeta : star (P.ζ s) = (P.ζ s)⁻¹ := by sorry

lemma galOfPlace_zeta (v : P.Φ s) :
    P.galOfPlace s v (P.ζ s) = P.ζ s ^ (P.placeMulEquiv s v : ZMod (P.q₁ s)).val := by sorry

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s := by sorry

lemma placeOfInt_pow {ν : ℤ} (i : ℕ) : P.placeOfInt s ν ^ i = P.placeOfInt s (ν ^ i) := by sorry

lemma placeMulEquiv_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    (P.placeMulEquiv s (P.placeOfInt s ν) : ZMod (P.q₁ s)) = ν := by sorry

lemma placeClass_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) {m : ℕ} {h_dvd : m ∣ P.q₁ s} :
    (P.placeClass h_dvd (P.placeOfInt s ν) : ZMod m) = ν := by sorry

lemma galOfPlace_placeOfInt_zeta {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by sorry

lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by sorry

@[simp]
lemma placeClass_placeOfInt_eq_neg_one_iff {ν : ℤ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    P.placeClass h_dvd (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.q₀) = -1 := by sorry

end New.Parameters

end InfinitePlaces

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

lemma exists_zeta_pow_eq {y : P.E s} (hy : IsOfFinOrder y) : ∃ k < P.q₁ s, ζ P s ^ k = y := by sorry

lemma norm_zeta_eq_one : Algebra.norm P.K (ζ P s) = 1 := by sorry

lemma prod_phi_eq_norm {y : P.E s} :
    ∏ v : NumberField.InfinitePlace (P.E s), Φ v y = Algebra.norm P.K y := by sorry

end New.Parameters

end
