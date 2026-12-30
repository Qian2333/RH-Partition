import Lib.ClassField.Places.ValuationSubrings
import New.Reduction.Data.FieldsAndPlaces

noncomputable section

namespace New.Parameters

noncomputable def placePerm {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) :=
  Equiv.mulLeft (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s)

lemma placePerm_apply {P : Parameters} {s : ℕ} (σ : Gal(ℂ/P.K)) (v : P.Φ s) :
    placePerm s σ v = (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s) * v := by sorry

lemma apply_Phi_eq_Phi_placePerm {P : Parameters} {s : ℕ} {σ : Gal(ℂ/P.K)}
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ v) x := by sorry

section Different

open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap

variable {P : Parameters} {s : ℕ} {z : 𝓞 (E P s)}

abbrev zetaInt (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (isPrimitiveRoot_zeta (P := P) (s := s)).toInteger

@[simp]
lemma coe_zetaInt : P.zetaInt s = P.ζ s := by sorry

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.q₁ s) := by sorry

abbrev betaKInE (P : Parameters) (s : ℕ) : 𝓞 (E P s) := betaK P.d

def sqrtNegDInE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  algebraMap (𝓞 (K P)) (𝓞 (E P s)) (sqrtNegDInt P.d)

@[simp]
lemma coe_sqrtNegDInE :
    (P.sqrtNegDInE s).val = algebraMap (QuadField P.d) (P.E s) (sqrtNegD P.d) := by sorry

lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s := by sorry

lemma star_zetaInt_pow_mul_zetaInt_pow_eq_one (c : ℕ) :
    star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1 := by sorry

lemma sqrtNegDInE_sq : P.sqrtNegDInE s ^ 2 = -P.d := by sorry

lemma sqrtNegDInE_dvd_d : P.sqrtNegDInE s ∣ P.d := by sorry

lemma map_differentIdeal_eq_span_sqrtNegDInE :
    (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s))) = span {P.sqrtNegDInE s} := by sorry

lemma betaKInE_mul_one_sub (P : Parameters) (s : ℕ) :
    betaKInE P s * (1 - P.betaKInE s) = (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) := by sorry

lemma star_betaKInE (P : Parameters) (s : ℕ) : star (betaKInE P s) = 1 - P.betaKInE s := by sorry

instance : HasPrimitiveRoot5040 (P.E s) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma eval_derivative_cyclotomic_dvd_q₁ (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s := by sorry

lemma map_differentIdeal_adjoin_eq_span (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s))) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} := by sorry

lemma span_derivative_cyclotomic_dvd_differentIdeal (hz : IsPrimitiveRoot z (P.q₁ s)) :
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∣
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by sorry

lemma differentIdeal_eq_span_and_adjoin_eq_top (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∧
    (𝓞 P.K)[z] = ⊤ := by sorry

lemma differentIdeal_eq_span_derivative_cyclotomic (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} := by sorry

lemma adjoin_eq_top_of_isPrimitiveRoot (hz : IsPrimitiveRoot z (P.q₁ s)) : (𝓞 P.K)[z] = ⊤ := by sorry

lemma adjoin_betaKInE_zetaInt_eq_top : adjoin ℤ {P.betaKInE s, P.zetaInt s} = ⊤ := by sorry

lemma relDifferent_spec (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s ∧
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} =
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ∧
    (𝓞 P.K)[z] = ⊤ := by sorry

abbrev relDifferentGen (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)

lemma relDifferentGen_dvd_q₁ : P.relDifferentGen s ∣ P.q₁ s := by sorry

lemma differentIdeal_eq_span_relDifferentGen :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) = span {P.relDifferentGen s} := by sorry

@[simp↓]
lemma relDifferentGen_ne_zero (P : Parameters) (s : ℕ) : (relDifferentGen P s).val ≠ 0 := by sorry

lemma differentIdeal_eq_span_relDifferentGen_mul :
    differentIdeal ℤ (𝓞 (P.E s)) = span {P.relDifferentGen s * P.sqrtNegDInE s} := by sorry

lemma conductor_mem_differentIdeal :
    ((P.q₁ s * P.d : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by sorry

lemma relDifferentGen_eq_prod_sub [DecidableEq (𝓞 (P.E s))] :
    P.relDifferentGen s =
      ∏ a ∈ (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s), (P.zetaInt s - a) := by sorry

lemma exists_unit_mul_zetaInt_sub_real {a : 𝓞 (P.E s)} (ha : IsPrimitiveRoot a (P.q₁ s)) :
    ∃ u : 𝓞 (P.E s), star u * u = 1 ∧ star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := by sorry

lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 (P.E s), star c * c = 1 ∧ star (c * P.relDifferentGen s) = c * P.relDifferentGen s := by sorry

def differentGenPhase (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (exists_unit_mul_relDifferentGen_real (P := P) (s := s)).choose

lemma star_differentGenPhase_mul_self : star (P.differentGenPhase s) * P.differentGenPhase s = 1 := by sorry

lemma star_differentGenPhase_mul_relDifferentGen :
    star (P.differentGenPhase s * P.relDifferentGen s) = P.differentGenPhase s * P.relDifferentGen
      s := by sorry

lemma isUnit_differentGenPhase : IsUnit (P.differentGenPhase s) := by sorry

def deltaE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s)

lemma deltaE_def : P.deltaE s = P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s) := by sorry

lemma star_deltaE : star (P.deltaE s) = -P.deltaE s := by sorry

lemma differentIdeal_eq_span_deltaE : differentIdeal ℤ (𝓞 (P.E s)) = span {P.deltaE s} := by sorry

lemma prod_deltaE_eq_rootDiscr_pow :
    ∏ v : P.Φ s, v (P.deltaE s).val = rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) := by sorry

lemma norm_Φ_differentGenPhase (v : P.Φ s) : ‖Φ v (P.differentGenPhase s).val‖ = 1 := by sorry

lemma infinitePlace_apply_deltaE (v : P.Φ s) :
    v (P.deltaE s).val = v (P.relDifferentGen s).val * √P.d := by sorry

end Different

section Decomposition

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Quotient FiniteField Algebra CharP ZMod
  NeZero QuadField Polynomial

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters} {s p : ℕ}

def galOfPlaceInt (v : P.Φ s) : 𝓞 (P.E s) →+* 𝓞 (P.E s) :=
  MulSemiringAction.toRingHom Gal(P.E s/P.K) (𝓞 (P.E s)) (P.galOfPlace s v)

@[simp]
theorem coe_galOfPlaceInt {v : P.Φ s} (x : 𝓞 (P.E s)) :
    (galOfPlaceInt v x : P.E s) = P.galOfPlace s v x := by sorry

instance : SMul (P.Φ s) (FinPlace (P.E s)) := ⟨(FinPlace.comap <| P.galOfPlace s ·)⟩

@[simp]
lemma mem_asIdeal_smul_iff {v : P.Φ s} {w : FinPlace (P.E s)} {x : 𝓞 (P.E s)} :
    x ∈ (v • w).asIdeal ↔ galOfPlaceInt v x ∈ w.asIdeal := by sorry

@[simp]
def frobElem (s p : ℕ) : P.Φ s × ℤ := (P.placeOfInt s (chiK P.d p * p), chiK P.d p)

def IsIdOrConjWithSign (c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (e : ℤ) : Prop :=
  c = RingEquiv.refl (𝓞 (P.E s)) ∧ e = 1 ∨ c = starRingAut ∧ e = -1

lemma isIdOrConjWithSign_refl : IsIdOrConjWithSign (RingEquiv.refl (𝓞 (P.E s))) 1 := by sorry

lemma isIdOrConjWithSign_star : IsIdOrConjWithSign (starRingAut : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (-1) := by sorry

lemma IsIdOrConjWithSign.sign_eq_one_or_neg_one {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}
    (h_sign : IsIdOrConjWithSign c e) : e = 1 ∨ e = -1 := by sorry

lemma ringHom_ext_zetaInt_betaKInE {R : Type*} [CommRing R] {f g : 𝓞 (P.E s) →+* R}
    (h_zeta : f (P.zetaInt s) = g (P.zetaInt s)) (h_beta : f (P.betaKInE s) = g (P.betaKInE s)) :
    f = g := by sorry

lemma ne_two_of_not_dvd_q₁ (hp_not_dvd : ¬p ∣ P.q₁ s) : p ≠ 2 := by sorry

variable [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {v : P.Φ s} {w w' : FinPlace (P.E s)} {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}

lemma isCoprime_q₀_of_not_dvd (hp_not_dvd : ¬p ∣ P.q₁ s) : IsCoprime (p : ℤ) P.q₀ := by sorry

lemma forall_map_galOfPlaceInt_eq_pow_iff (hp_not_dvd : ¬p ∣ P.q₁ s) (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      φ (galOfPlaceInt v (P.zetaInt s)) =
          φ (galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s)) ∧
        chiK P.d p ^ n * e * φ (P.sqrtNegDInE s) = φ (P.sqrtNegDInE s) := by sorry

lemma chiK_pow_eq_one_or_neg_one (hp_not_dvd : ¬p ∣ P.d) (n : ℕ) :
    chiK P.d p ^ n = 1 ∨ chiK P.d p ^ n = -1 := by sorry

omit [Fact p.Prime] in

lemma map_galOfPlaceInt_zetaInt_inj [IsDomain R] (φ : 𝓞 (P.E s) →+* R) (hp_not_dvd : ¬p ∣ P.q₁ s)
    (u : P.Φ s) :
    φ (galOfPlaceInt v (P.zetaInt s)) = φ (galOfPlaceInt u (P.zetaInt s)) ↔ v = u := by sorry

lemma map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow [IsDomain R] (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      (v, e) = P.frobElem s p ^ n := by sorry

lemma exists_mk_galOfPlaceInt_eq_pow_of_smul_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (h_smul : v • w = HeightOneSpectrum.comap c c.surjective w) :
    ∃ n : ℕ, ∀ x : 𝓞 (P.E s), Ideal.Quotient.mk w.asIdeal (galOfPlaceInt v x) =
      Ideal.Quotient.mk w.asIdeal (c x) ^ p ^ n := by sorry

lemma smul_eq_iff_exists_frobElem_pow (h_sign : IsIdOrConjWithSign c e)
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = HeightOneSpectrum.comap c c.surjective w ↔ ∃ n : ℕ, (v, e) = P.frobElem s p ^ n := by sorry

lemma smul_eq_self_iff_exists_frobElem_pow (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = w ↔ ∃ n : ℕ, (v, (1 : ℤ)) = P.frobElem s p ^ n := by sorry

lemma smul_eq_star_iff_exists_frobElem_pow (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = star w ↔ ∃ n : ℕ, (v, (-1 : ℤ)) = P.frobElem s p ^ n := by sorry

lemma q_eq_pow_orderOf_frobElem (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.q = p ^ orderOf (P.frobElem s p) := by sorry

lemma natCast_notMem_sq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by sorry

lemma intValuation_natCast_eq_exp_neg_one (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.intValuation p = WithZero.exp (-1) := by sorry

open scoped Pointwise in

lemma exists_gal_smul_mem_iff (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ σ : Gal(P.E s/ℚ), ∀ x : 𝓞 (P.E s), σ • x ∈ w.asIdeal ↔ x ∈ w'.asIdeal := by sorry

lemma exists_smul_eq_or_star (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ v : P.Φ s, v • w = w' ∨ star (v • w) = w' := by sorry

@[local simp]
lemma not_dvd_q₁_mul_d_of_inert (h_inert : chiK P.d p = -1) : ¬p ∣ P.q₁ s * P.d := by sorry

lemma smul_eq_self_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Even n := by sorry

lemma smul_eq_star_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = star w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Odd n := by sorry

lemma natCast_dvd_pow_sub_galOfPlaceInt_star (hp_inert : chiK P.d p = -1) {n : ℕ} (hn : Odd n)
    (y : 𝓞 (P.E s)) :
    (p : 𝓞 (P.E s)) ∣ y ^ p ^ n - galOfPlaceInt (P.placeOfInt s (-p ^ n)) (star y) := by sorry

lemma betaKInE_mul_star_notMem_of_star_eq (h_star : star w = w) :
    P.betaKInE s * star (P.betaKInE s) ∉ w.asIdeal := by sorry

lemma not_dvd_q₁_of_star_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_star : star w = w) :
    ¬p ∣ P.q₁ s := by sorry

lemma natCast_eq_neg_one_of_star_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_star : star w = w) :
    (p : ZMod (2 ^ (s + 1))) = -1 := by sorry

lemma q_eq_pow_lcm_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    w.q = p ^ (orderOf (P.placeOfInt s (-p))).lcm 2 := by sorry

omit [Fact p.Prime] in
lemma chiK_eq_one_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) : chiK P.d p = 1 := by sorry

@[local simp]
lemma not_dvd_q₁_mul_d_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ¬p ∣ P.q₁ s * P.d := by sorry

omit [Fact p.Prime] in
lemma frobElem_eq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) : P.frobElem s p = 1 := by sorry

lemma smul_ne_star (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w ≠ star w := by sorry

end Decomposition

end New.Parameters

end
