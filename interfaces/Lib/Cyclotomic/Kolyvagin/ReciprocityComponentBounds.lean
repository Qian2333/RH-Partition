import Lib.ClassField.Global.Chebotarev
import Lib.Cyclotomic.Kolyvagin.DerivativeCocycles
import Lib.PadicComparison.Descent.TestCategory

namespace New.OddPart

section ReciprocityLaw

open DiscreteUnits Finset Subgroup QZ MonoidHom NeZero Fact Pointwise Submodule IsLocalRing
  IsPlaceOver

variable {O M : Type} [CommRing O]
  {N l m e q ν : ℕ} [NeZero N] [NeZero m] [Fact l.Prime] [Fact q.Prime] [PadicIntegerRing O l]
  {ψ : DirichletCharacter O N} {g τ φ : Gal(Ω/ℚ)}
  {B : ClosurePlace} [AddCommGroup M] [Module O M]
  {χ : Gal(Ω/ℚ) →* Oˣ} {s : Set Gal(Ω/ℚ)} {z : Gal(Ω/ℚ) → M} (hz : z ∈ vanishingCocycles χ M s)

private lemma apply_mul_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    (g h : Gal(Ω/ℚ)) : z (g * h) = z g + (χ g).val • z h := by sorry

private lemma isLocallyConstant_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s) :
    IsLocallyConstant z := by sorry

private lemma apply_eq_zero_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    {g : Gal(Ω/ℚ)} (hg : g ∈ s) : z g = 0 := by sorry

private lemma mem_decompGroup_of_isFrob {A : ClosurePlace} {q : ℕ} {σ : Gal(Ω/ℚ)}
    (hσ : IsFrob A q σ) : σ ∈ decompGroup Gal(Ω/ℚ) A := by sorry

private lemma mem_decompGroup_of_mem_inertiaGroup {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) : i ∈ decompGroup Gal(Ω/ℚ) A := by sorry

lemma cyclotomicPowDirichlet_smul_eq_self (hg : g ∈ cycloGalGroup (N * m)) {y : M}
    (hy : m • y = 0) :
    (cyclotomicPowDirichlet l e ψ g).val • y = y ∧
      (cyclotomicPowDirichlet l e ψ g)⁻¹.val • y = y := by sorry

noncomputable def openCocycleKer : OpenSubgroup Gal(Ω/ℚ) :=
  OpenSubgroup.mk (cocycleKer χ hz.2.1) (hz.1 {0})

lemma not_cycloGalGroup_le_openCocycleKer (γ : Gal(Ω/ℚ)) (hγ : z γ = 0)
    (h_ne : ((χ γ).val - 1) • z ≠ 0) (f : ℕ) [NeZero f] :
    ¬cycloGalGroup f ≤ openCocycleKer hz := by sorry

omit [PadicIntegerRing O l] in

lemma finite_vanishingCocycles [Finite M] {n : ℕ}
    (h_triv : ∀ g : cycloGalGroup (N * l ^ n), ∀ {y : M}, (χ g).val • y = y)
    (hs : ↑(cycloGalGroup N) ∩ inertiaAbove (placesDividing ℚ l)ᶜ ⊆ s) :
    Finite (vanishingCocycles χ M s) := by sorry

lemma exists_inertia_cyclotomicPowDirichlet_eq {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation (l : Ω) < 1) (e : ℕ) :
    ∃ i ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicPowDirichlet l e ψ i).val = a ^ e := by sorry

private lemma apply_eq_zero_of_mem_inertiaGroup_of_valuation_eq_one
    {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν) {A : ClosurePlace}
    {t : FinPlace ℚ} (hA : IsPlaceOver A t) (hA_l : A.valuation l = 1) {g : Gal(Ω/ℚ)}
    (hg : g ∈ cycloGalGroup (N * m)) (hg_inertia : g ∈ inertiaGroup Gal(Ω/ℚ) A) : x g = 0 := by sorry

private lemma pow_sub_one_smul_apply_eq_zero_of_mem_decompGroup {a : ℕ} (ha : l.Coprime a)
    (ha_one : a ≡ 1 [MOD N]) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν)
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {A : ClosurePlace} (hA : A.valuation l < 1)
    {g : Gal(Ω/ℚ)} (hg : g ∈ cycloGalGroup (N * m)) (hg_dec : g ∈ decompGroup Gal(Ω/ℚ) A) :
    (a ^ e - 1 : O) • x g = 0 := by sorry

private lemma apply_conj_eq_smul_of_cyclotomicCharMod_eq {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {φ σ : Gal(Ω/ℚ)}
    (hφ : φ ∈ cycloGalGroup (N * m)) {u : (ZMod (N * m))ˣ}
    (hσ : cyclotomicCharMod Ω (N * m) σ = u) :
    x (σ⁻¹ * φ * σ⁻¹⁻¹) = (u.val.val ^ e * ψ u.val.val : O) • x φ := by sorry

private lemma two_smul_apply_eq_zero_of_mul_self_eq_one {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {σ : Gal(Ω/ℚ)}
    (hσ : σ ∈ cycloGalGroup (N * m)) (hσ_sq : σ * σ = 1) :
    (2 : O) • x σ = 0 := by sorry

private lemma injective_of_forall_isPlaceOver_inv_smul {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    (dec_B : decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup (N * m))
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u)) :
    Function.Injective w := by sorry

private lemma mem_range_of_valuation_lt_one {v : FinPlace ℚ}
    (over_v : ∀ A : ClosurePlace, A.valuation (v.q : Ω) < 1 → IsPlaceOver A v)
    (hB : B.valuation (v.q : Ω) < 1) {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u))
    {t : FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (ht : (placeOver t).valuation (v.q : Ω) < 1) :
    t ∈ Set.range w := by sorry

lemma artin_reciprocity_of_mem_component {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hq_one : q ≡ 1 [MOD N * m])
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {y : DiscreteUnits Ω}
    (hy : ∀ g : cycloGalGroup (N * m), galUnitsRep g y = y)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) = 1 → A.valuation q = 1 →
      (∃ r : DiscreteUnits Ω,
        A.valuation (y - m • r).toMul = 1 ∧
        ∀ i ∈ inertiaGroup (cycloGalGroup (N * m)) A, galUnitsRep i r = r) ∨
        ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u) :
    ∃ k : (ZMod (N * m))ˣ → ℤ,

      (∀ u : (ZMod (N * m))ˣ, ordRat ℚ B (galUnitsRep (s u) y) = k u) ∧

      (∑ u : (ZMod (N * m))ˣ, k u * (u.val.val ^ e * ψ u.val.val)) • (2 * (a ^ e - 1) : O) • x φ =
        0 := by sorry

private lemma exists_apply_eq_galUnitsRep_sub {κ : Gal(Ω/ℚ) → M} {s : Set Gal(Ω/ℚ)}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M s)
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (L : M →+ DiscreteUnits Ω) :
    ∃ r : DiscreteUnits Ω, ∀ g : cycloGalGroup (N * l), L (κ g) = galUnitsRep g r - r := by sorry

private lemma eq_zero_of_forall_smul_equivFun_symm_eq {z : M} [Module (ZMod l) (O ∙ z)]
    (b : Module.Basis (Fin (Module.finrank (ZMod l) (O ∙ z))) (ZMod l) (O ∙ z))
    (m : Fin (Module.finrank (ZMod l) (O ∙ z)) → (ZMod (N * l))ˣ → ℤ) (j : ZMod l)
    (h_coords : ∀ u : (ZMod (N * l))ˣ,
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = z)
    {Y : Type} [AddCommGroup Y] [Module O Y] {c : Y} (hc : c ≠ 0)
    (h_kill : ∀ i : Fin (Module.finrank (ZMod l) (O ∙ z)),
      (∑ u : (ZMod (N * l))ˣ, m i u * (u.val.val ^ e * ψ u.val.val : O)) • c = 0)
    (h_totient : IsUnit ((N * l).totient : O)) :
    z = 0 := by sorry

lemma reciprocity_mod_ell {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) [Finite M] (h_totient : IsUnit ((N * l).totient : O))
    (hq_one : q ≡ 1 [MOD N * l]) (hx_tors : l • x = 0) {κ : Gal(Ω/ℚ) → M} {T : Finset Nat.Primes}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M (inertiaOff N l T))
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (hτ : τ ∈ inertiaGroup Gal(Ω/ℚ) B)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (q : Ω) = 1 →
      (∀ r ∈ T, ¬A.valuation r < 1) ∨ ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    (h_ne : (2 * (a ^ e - 1) : O) • x φ ≠ 0) :
    κ τ = 0 := by sorry

end ReciprocityLaw

section ComponentBound

open NeZero ZMod Selmer Ideal.Quotient Function QZ Finset Nat HasEnoughRootsOfUnity

variable {O : Type} [CommRing O]
  {N l e X ν : ℕ} [NeZero N] [L : Fact l.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N}

lemma exists_isFrob_notMem (m : ℕ) [NeZero m] {U V : OpenSubgroup Gal(Ω/ℚ)}
    (hU : ¬cycloGalGroup m ≤ U) (hV : ¬cycloGalGroup m ≤ V) :
    ∃ q : Primes, q ≡ 1 [MOD m] ∧
      ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
        A.valuation (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ U ∧ σ ∉ V := by sorry

lemma exists_place_above (r : Primes) : ∃ A : ClosurePlace, A.valuation (r : Ω) < 1 := by sorry

def IsTrivialAbove {M : Type} [Zero M] (x : Gal(Ω/ℚ) → M) (r : Primes) : Prop :=
  ∀ A : ClosurePlace, A.valuation (r : Ω) < 1 → ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0

omit [PadicIntegerRing O l] in

lemma sum_range_eq_sum_units_add (a n : ℕ) :
    ∑ x ∈ range (N * l ^ (n + 1)), (a * x / (N * l ^ (n + 1)) : ℕ) * (x ^ e * ψ x : O) =
      ∑ u : (ZMod (N * l ^ (n + 1)))ˣ,
          (a * ZMod.val u.val / (N * l ^ (n + 1)) : ℕ) *
            (ZMod.val u.val ^ e * ψ (ZMod.val u.val) : O) +
        l ^ e * ψ l * ∑ x ∈ range (N * l ^ n), (a * x / (N * l ^ n) : ℕ) * (x ^ e * ψ x : O) := by sorry

lemma sum_floorDiff_dvd (h : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (he_ne_zero : e ≠ 0) (n : ℕ) {a : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a) :
    ((∑ x : (ZMod (N * l ^ n))ˣ, floorDiff a (ofZMod (N * l ^ n) x) *
        ((x : ZMod (N * l ^ n)).val ^ e * ψ (x : ZMod (N * l ^ n)).val) : O) :
      QuotSpan (l ^ n : O)) ∣ ((a ^ (e + 1) - 1) * X : O) := by sorry

private lemma ne_zero_of_coprime {a : ℕ} (hla : l.Coprime a) : a ≠ 0 := by sorry

lemma nsmul_component_eq_zero (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0)
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) :
    (4 * X * X) • z = 0 := by sorry

omit [NeZero N] in
lemma isUnit_natCast_of_not_dvd {k : ℕ} (hk : ¬l ∣ k) : IsUnit (k : O) := by sorry

lemma isUnit_totient_mul (hl : N < l) : IsUnit (φ (N * l) : O) := by sorry

lemma exists_modEq_one_forall_isUnit_pow_sub_one (hl : N < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      ∀ k : ℕ, 0 < k → k < l - 1 → IsUnit (a ^ k - 1 : O) := by sorry

private lemma isUnit_two_of_two_lt (hl : 2 < l) : IsUnit (2 : O) := by sorry

lemma exists_modEq_one_coprime_isUnit_pow_sub_one (he_ne_zero : e ≠ 0) (hl : N + e + 3 < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      IsUnit (a ^ e - 1 : O) ∧ IsUnit (a ^ (e + 1) - 1 : O) := by sorry

omit [Fact l.Prime] in

lemma mem_cycloGalGroup_and_valuation_eq_one {r : Primes} {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hr : r ≡ 1 [MOD N * l]) (hA : A.valuation (r : Ω) < 1) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) :
    i ∈ cycloGalGroup N ∧ A.valuation (l : Ω) = 1 ∧ i ∈ inertiaGroup Gal(Ω/ℚ) A := by sorry

lemma exists_isFrob_forall_isTrivialAbove {r : Primes} {A : ClosurePlace} (hr : r ≡ 1 [MOD N * l])
    (hA : A.valuation (r : Ω) < 1) :
    ∃ σ : Gal(Ω/ℚ), IsFrob A r σ ∧
      ∀ x ∈ component l e ψ ν, l • x = 0 → x σ = 0 → IsTrivialAbove x r := by sorry

lemma exists_ne_zero_forall_isTrivialAbove {m : ℕ}
    (h_blind : ∀ γ : Fin m → Gal(Ω/ℚ), ∃ x ∈ component l e ψ ν, (∀ i : Fin m, x (γ i) = 0) ∧ x ≠ 0)
    {T : Finset Primes} (hT : ∀ r ∈ T, r ≡ 1 [MOD N * l]) (h_card : #T ≤ m) :
    ∃ z ∈ component l e ψ ν, z ≠ 0 ∧ l • z = 0 ∧ ∀ r ∈ T, IsTrivialAbove z r := by sorry

lemma mem_vanishingCocycles_of_mem_insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r)
    {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l (insert r T)))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T) := by sorry

lemma isUnit_natCast_of_pow_factorization_succ_dvd (hX : X ≠ 0)
    (h_dvd : (l ^ (X.factorization l + 1) : O) ∣ X) :
    IsUnit (l : O) := by sorry

lemma finite_component : Finite (component l e ψ ν) := by sorry

lemma finite_vanishingCocycles_inertiaOff_empty (m : ℕ) :
    Finite (vanishingCocycles (cyclotomicPowDirichlet l e ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅)) := by sorry

lemma not_cycloGalGroup_le_openCocycleKer_of_ne_zero (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O))
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_ne : z ≠ 0)
    (f : ℕ) [NeZero f] : ¬cycloGalGroup f ≤ openCocycleKer hz := by sorry

lemma exists_finset_forall_exists_isFrob (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O)) (m f : ℕ) [NeZero f] :
    ∃ Q : Finset Primes, (∀ r ∈ Q, r ≡ 1 [MOD f]) ∧
      ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup f ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0 := by sorry

omit [Fact l.Prime] [PadicIntegerRing O l] in

lemma apply_eq_zero_of_mem_inertiaGroup {M : Type} [AddCommGroup M] [Module O M]
    {χ : Gal(Ω/ℚ) →* Oˣ} {y : Gal(Ω/ℚ) → M} (hy : y ∈ vanishingCocycles χ M (inertiaOff N l ∅))
    {r : Primes} (hr : r ≡ 1 [MOD N * l]) {A : ClosurePlace} (hA : A.valuation (r : Ω) < 1)
    {ι : Gal(Ω/ℚ)} (hι : ι ∈ inertiaGroup Gal(Ω/ℚ) A) : y ι = 0 := by sorry

variable (l e ψ) in

private def IsTight (m : ℕ) (T : Finset Primes) : Prop :=
  (∀ r ∈ T, r ≡ 1 [MOD N * l]) ∧
    ∀ y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l T), l • y = 0 →
        y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)

private lemma IsTight.modEq_one {m : ℕ} {T : Finset Primes} (hT : IsTight l e ψ m T) :
    ∀ r ∈ T, r ≡ 1 [MOD N * l] := by sorry

private lemma IsTight.mem_vanishingCocycles_of_nsmul_eq_zero {m : ℕ} {T : Finset Primes}
    (hT : IsTight l e ψ m T) {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅) := by sorry

private lemma IsTight.insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} (hT : IsTight l e ψ m T) {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r) :
    IsTight l e ψ m (insert r T) := by sorry

private lemma nsmul_mem_vanishingCocycles_of_isTight {a m : ℕ} [NeZero a] (ha : a ≡ 1 [MOD N])
    (hla : l.Coprime a) (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O))
    (h_pow : IsUnit (a ^ e - 1 : O))
    (h_blind : ∀ δ : Fin m → Gal(Ω/ℚ),
      ∃ x ∈ component l e ψ ν, (∀ j : Fin m, x (δ j) = 0) ∧ x ≠ 0)
    {γ : Gal(Ω/ℚ)} (hγ_unit : IsUnit (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O))
    {Q : Finset Primes} (hQ_mod : ∀ r ∈ Q, r ≡ 1 [MOD a * (N * l ^ m)])
    (hQ_frob : ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup (a * (N * l ^ m)) ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0)
    {p : Primes} {κ : Finset Primes → Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hκ : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p Q κ) {i : ℕ} (hi : i ≤ m) :
    ∀ S ⊆ Q, #S ≤ i → IsTight l e ψ m (insert p S) →
      l ^ i • κ S ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l ∅) := by sorry

lemma exists_detecting_points_component (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0) (hX : X ≠ 0)
    (hl : N + e + 3 < l) :
    ∃ γ : Fin (X.factorization l + 1) → Gal(Ω/ℚ),
      ∀ x ∈ component l e ψ ν, (∀ i : Fin (X.factorization l + 1), x (γ i) = 0) → x = 0 := by sorry

end ComponentBound

end New.OddPart
