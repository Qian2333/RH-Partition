import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import New.Derivatives.Field.PrimeDecomposition

noncomputable section

namespace New.Parameters

section SplitPrimes

open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime]

lemma smul_eq_self_iff_eq_one {v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w = w ↔ v = 1 := by sorry

lemma q_eq_of_modEq_one {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) : w.q = p := by sorry

lemma star_mem_iff_notMem {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    star a ∈ w.asIdeal ↔ a ∉ w.asIdeal := by sorry

lemma intValuation_eq_of_mul_star {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by sorry

lemma eq_of_smul_eq_or_smul_eq_star {u v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (huv : v • w = u • w ∨ v • w = star (u • w)) : u = v := by sorry

lemma nonempty_infinitePlace_equiv_finPlace (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) {a : 𝓞 (P.E s)}
    {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    Nonempty
      (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal}) := by sorry

end SplitPrimes

end New.Parameters

section WeilDataOfE

open Ideal NumberField RingOfIntegers Polynomial IsDedekindDomain.HeightOneSpectrum NeZero Nat

namespace New

noncomputable def diagonalAtPlaces {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) :
    E →* 𝔸f E where
  toFun x := idem S * algebraMap E (𝔸f E) x + (1 - idem S)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    linear_combination
      -(algebraMap E (𝔸f E) x - 1) * (algebraMap E (𝔸f E) y - 1) * idem_mul_self S

@[simp]
lemma diagonalAtPlaces_eq {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E) :
    diagonalAtPlaces S x = idem S * algebraMap E (𝔸f E) x + (1 - idem S) := by sorry

open scoped Classical in

lemma diagonalAtPlaces_apply {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E)
    (w : FinPlace E) :
    diagonalAtPlaces S x w = if w ∈ S then algebraMap E (𝔸f E) x w else 1 := by sorry

end New

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

lemma valuation_map_relDifferentGen (f : 𝓞 (P.E s) →+* 𝓞 (P.E s)) (hf : Function.Injective f)
    (w : FinPlace (P.E s)) :
    w.valuation (P.E s) (f (P.relDifferentGen s)).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by sorry

lemma valuation_star_relDifferentGen (w : FinPlace (P.E s)) :
    (star w).valuation (P.E s) (P.relDifferentGen s).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by sorry

lemma betaKInE_mem_or_star_mem {w : FinPlace (P.E s)} (h_mem : P.relDifferentGen s ∈ w.asIdeal) :
    P.betaKInE s ∈ w.asIdeal ∨ star (P.betaKInE s) ∈ w.asIdeal := by sorry

noncomputable def α (P : Parameters) (s : ℕ) : (𝔸f (P.E s))ˣ :=
  Units.map (diagonalAtPlaces {w : FinPlace (P.E s) | P.betaKInE s ∈ w.asIdeal})
    (Units.mk0 (P.relDifferentGen s).val (P.relDifferentGen_ne_zero s))⁻¹

open scoped Classical in

lemma alpha_apply (w : FinPlace (P.E s)) :
    (P.α s).val w = if P.betaKInE s ∈ w.asIdeal then
      algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val⁻¹ w else 1 := by sorry

open scoped Classical in

lemma inv_alpha_apply (w : FinPlace (P.E s)) :
    (P.α s)⁻¹.val w = if P.betaKInE s ∈ w.asIdeal then
      algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w else 1 := by sorry

lemma inv_alpha_mem : (P.α s)⁻¹.val ∈ Ô (P.E s) := by sorry

open scoped Classical in

lemma v_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.α s).val w) =
      if P.betaKInE s ∈ w.asIdeal then (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹ else
        1 := by sorry

open scoped Classical in

lemma v_star_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v (star (P.α s).val w) = if star (P.betaKInE s) ∈ w.asIdeal then
      (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹ else 1 := by sorry

lemma v_alpha_mul_star_mul_relDifferentGen (w : FinPlace (P.E s)) :
    Valued.v ((P.α s * star (P.α s).val * (P.relDifferentGen s).val) w) = 1 := by sorry

lemma q₁_mul_alpha_mem : P.q₁ s * (P.α s).val ∈ Ô (P.E s) := by sorry

lemma twelve_dvd_q₁ : 12 ∣ P.q₁ s := by sorry

lemma norm_zeta_pow_eq_one (k : ℕ) : Algebra.norm P.K (P.ζ s ^ k) = 1 := by sorry

lemma norm_zeta_sub_one_eq_one : Algebra.norm P.K (P.ζ s - 1) = 1 := by sorry

lemma exists_unit_prod_phi_eq_one_and_mul_star_eq (y : P.E s) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 (P.E s))ˣ, ∏ w : InfinitePlace (P.E s), Φ w (δ : P.E s) = 1 ∧
      y * star (δ : P.E s) = δ := by sorry

lemma v_neg_inv_sqrtNegDInE_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) * (P.α s).val *
        star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by sorry

noncomputable instance instWeilDataE : WeilData (P.E s) :=
  letI : SplittingChar (P.E s) :=
    (nonempty_splittingChar exists_unit_prod_phi_eq_one_and_mul_star_eq).some
  { j := -(P.sqrtNegDInE s).val⁻¹
    star_j := by simp [← map_star_CM]
    im_pos := by simp [pos]
    α := P.α s
    self_dual := v_neg_inv_sqrtNegDInE_mul_alpha_mul_star
    isIntegral_traceOne := by sorry
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }

lemma weilData_j_eq : (WeilData.j : P.E s) = -(P.sqrtNegDInE s : P.E s)⁻¹ := by sorry

lemma phi_weilData_j (τ : P.Φ s) : Φ τ (WeilData.j : P.E s) = Complex.I / √P.d := by sorry

lemma traceOne_eq_betaKInE : (WeilData.traceOne : P.E s) = P.betaKInE s := by sorry

lemma v_weilData_j_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j * (P.α s).val * star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by sorry

end New.Parameters

end WeilDataOfE

namespace New.Parameters

open NumberField Finset Circle InfinitePlace

noncomputable def vacuumRoot (P : Parameters) (s : ℕ) : ℂ :=
  (chiFin (α P s))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹

lemma vacuumRoot_pow_numInfPlaces (P : Parameters) (s : ℕ) :
    vacuumRoot P s ^ Core.numInfPlaces (P.E s) = (chiFin (P.α s))⁻¹ := by sorry

lemma exists_chiFin_alpha_pow_mem (P : Parameters) (s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ chiFin (P.α s) ^ k ∈ K P := by sorry

lemma exists_vacuumRoot_pow_mem (P : Parameters) (s : ℕ) :
    ∃ n : ℕ, 0 < n ∧ vacuumRoot P s ^ n ∈ K P := by sorry

lemma ideleAbs_alpha_eq_prod (P : Parameters) (s : ℕ) :
    ideleAbs (finIdeleIncl (P.α s)) = ∏ v : P.Φ s, v (P.relDifferentGen s).val := by sorry

lemma norm_gal_vacuumRoot (P : Parameters) (s : ℕ) (σ : Gal(ℂ/K P)) :
    ‖σ (vacuumRoot P s)‖ ^ 2 = rootDiscr (P.E s) / √P.d := by sorry

end New.Parameters

end
