import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies

section UnitPairs

open Matrix Polynomial New U Set

lemma New.charpoly_map_eq_self_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] {ι : O →+* R} (h_inj : (⇑ι).Injective) {τ : O →+* O} {σ : R →+* R}
    (hιτ : ∀ x : O, ι (τ x) = σ (ι x)) {v : R} (hσv : σ v = v) {Y : Matrix n n O} {g : Matrix n n R}
    (hY : Y.map ι = v • (g - 1)) (hg : g.charpoly.map σ = g.charpoly) :
    Y.charpoly.map τ = Y.charpoly := by sorry

lemma New.exists_det_one_add_smul_eq {O R k : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Fintype k] [DecidableEq k] (h_closed : IsIntegrallyClosedIn O R) {C : Matrix k k R} {F : O[X]}
    (hF : F.Monic) (hC : aeval (-C) (F.map (algebraMap O R)) = 0) {m M : O} (hM : M ∣ m) :
    ∃ w : O, (1 + m • C).det = 1 + algebraMap O R (M * w) := by sorry

lemma New.aeval_charpoly_dvd_of_smul_sub_one {O R n k : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {ι : O →+* R} {v : R} {Y : Matrix n n O}
    {g : Matrix n n R} (hY : Y.map ι = v • (g - 1)) (B : Matrix k k R) (r : O[X]) :
    aeval B g.charpoly ∣ aeval (aeval (v • (B - 1)) (r.map ι)) ((aeval Y r).charpoly.map ι) := by sorry

lemma New.star_smul_sub_one_mul_one_add_smul_eq_neg {R n : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {a v : R} (hav : a * v * v = v) (hv_star : star v = v)
    (γ : U (1 : Matrix n n R)) :
    star (v • (γ.val.val - 1)) * (1 + a • v • (γ.val.val - 1)) = -(v • (γ.val.val - 1)) := by sorry

lemma indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem {G A : Type*} [Group G] {L : Subgroup G}
    {Nm : G → G} (j : A → G) (h_norm_mem : ∀ {δ : G}, δ ∈ L → Nm δ ∈ L) {γ a : G}
    (ha_mem : γ ∈ L → a ∈ L) :
    (∀ x : A, j x = γ → Nm a = γ → (indicator L 1 ∘ j) x = indicator L (1 : G → ℂ) a) ∧
    ∀ δ : G, Nm δ = γ → indicator L (1 : G → ℂ) δ ≠ 0 → a⁻¹ * δ ∈ L := by sorry

lemma New.exists_twisted_root_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c u : O} (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R}
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hv_star : star v = v) (hσv : σ v = v) {Y : Matrix n n O} {g : U (1 : Matrix n n R)}
    (hY : Matrix.map Y (algebraMap O R) = v • (g.val.val - 1)) (hY_unit : IsUnit (1 + m • Y))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z z' : O[X], ∀ {k : Type} [Fintype k] [DecidableEq k] {B : Matrix k k R},
      aeval B g.val.val.charpoly = 0 →
      let B' := v • (B - 1)
      let T := aeval B' (twistedNorm (.map τ) p (1 + m • z))
      aeval B' ((1 + m • z') * (1 + m • z)) = 1 ∧
      (star B' * (1 + m • B') = -B' → (1 + m • B') * star T = T) := by sorry

lemma New.exists_det_one_add_smul_aeval_eq_of_smul_sub_one {O R n k : Type} [CommRing O]
    [CommRing R] [Algebra O R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (h_closed : IsIntegrallyClosedIn O R) {u M m : O} (hm_eq : u * M = m) {v : R}
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Matrix.map Y (algebraMap O R) = v • (g - 1))
    {B : Matrix k k R} (hB : aeval B g.charpoly = 0) {z z' : O[X]}
    (h_prod : aeval (v • (B - 1)) ((1 + m • z') * (1 + m • z)) = 1) :
    ∃ w w' : O, (1 + algebraMap O R (M * w)) * (1 + algebraMap O R (M * w')) = 1 ∧
      (1 + m • aeval (v • (B - 1)) z).det = 1 + algebraMap O R (M * w) := by sorry

lemma New.exists_isNormRoot_and_mem_of_mem {O R n : Type} [CommRing O] [CommRing R] [Algebra O R]
    [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R} {M : O}
    {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} (hm_eq : u * M = m)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D)
    (hu_star : star (algebraMap O R u) = algebraMap O R u) (hv_star : star v = v)
    (hum : algebraMap O R u * algebraMap O R m = algebraMap O R m) (hσv : σ v = v)
    (Y : ∀ s : U (1 : Matrix n n R), s ∈ L → Matrix n n O)
    (hY : ∀ (s : U (1 : Matrix n n R)) (hs : s ∈ L),
      Matrix.map (Y s hs) (algebraMap O R) = v • (s.val.val - 1))
    {g : U (1 : Matrix n n R)} (hg : g ∈ L) (hg_unit : IsUnit (1 + m • Y g hg))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z : Polynomial R, IsNormRoot n σ p (algebraMap O R u) D g.val.val.charpoly z ∧
      ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = g.val.val.charpoly →
        IsRootQuotient γ (algebraMap O R u • z) a.val → γ ∈ L → a ∈ L := by sorry

lemma New.cocyclesSplit_and_isMatchingPair_of_congruence {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] (h_starModule : StarModule O R)
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} (hσ : ∀ (x : R), σ (star x) = star (σ x))
    {v : R} {M : O} {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} {A : Type*}
    {j : A → U (1 : Matrix n n R)} (hm_eq : u * M = m)
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D) :

    CocyclesSplit p (algebraMap O R u) L (mapEnd hσ) ∧

    IsMatchingPair (A := A) hσ p (algebraMap O R u) D j L (indicator L 1 ∘ j) (indicator L 1) := by sorry

end UnitPairs

section BaseChangeLevel

open NumberField Matrix Set Valued Module Ideal Subtype

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']

section

variable [NumberField E'] (μ : (𝔸f E)ˣ →* ℂˣ)

structure IsStepUnramifiedPlace (u : FinPlace E') : Prop where

  exists_notMem_inertia : ∃ τ : Gal(E'/E), τ ∉ u.asIdeal.inertia Gal(E'/E)

  apply_localNorm_eq_one (x : (LocField u)ˣ) (hx : v x.val = 1) :
    μ (locIdele (u.below E) (localNorm E u x)) = 1

variable (E') in

def IsStepUnramifiedAt (w : FinPlace E) : Prop :=
  ∀ u : FinPlace E', u.below E = w → IsStepUnramifiedPlace μ u

end

variable [CMType E'] [Fintype n] [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ)

structure IsMatchingLevel (S : Set (FinPlace E)) (L : Subgroup (Gf E' n)) : Prop where

  isOpen : L.IsOpen

  galoisGf_mem_iff (k : Gf E' n) : galoisGf σ k ∈ L ↔ k ∈ L

  cocyclesSplit : CocyclesSplit (finrank E E') (idem (placesAbove E' S)) L (galoisGf σ)

  isMatchingPairAbove_indicator :
    IsMatchingPairAbove σ μ S L (indicator L 1 ∘ baseChangeGf (E' := E')) (indicator L 1)

structure IsBaseChangeLevel (H : Subgroup (Gf E n))
    (K : (u : FinPlace E') → Subgroup (GL n (LocField u))) : Prop where

  le_localIntGL (u : FinPlace E') : K u ≤ localIntGL n u

  isMatchingLevel (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) K)

  comap_le : (localLevel n univ K).comap baseChangeGf ≤ H

  eq_localIntGL (w : FinPlace E) (hw : IsStepUnramifiedAt E' μ w) (hH : maxCompactAt n w ≤ H)
    (u : FinPlace E') (hu : u ∈ placesAbove E' {w}) : K u = localIntGL n u

end New

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}

lemma IsStepUnramifiedPlace.of_star {u : FinPlace E'}
    (h_unram : IsStepUnramifiedPlace μ (star u)) : IsStepUnramifiedPlace μ u := by sorry

noncomputable def adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F))
    (x : 𝔸f F) : 𝔸f F :=
  x + idem A * (1 - x)

@[fun_prop]
lemma continuous_adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F)) :
    Continuous (adeleOneOn A) := by sorry

lemma adeleOneOn_mul_adeleOneOn_of_mul_eq_one (A : Set (FinPlace E')) {a b : 𝔸f E'}
    (h_mul : a * b = 1) : adeleOneOn A a * adeleOneOn A b = 1 := by sorry

lemma isStepUnramifiedPlace_of_mem_placesAbove {T : Set (FinPlace E)}
    (hT : ∀ w ∈ T, IsStepUnramifiedAt E' μ w) {u : FinPlace E'} (hu : u ∈ placesAbove E' T) :
    IsStepUnramifiedPlace μ u := by sorry

lemma eventually_mem_kerCompNorm_of_apply_localNorm_eq_one {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, ∀ x : (LocField u)ˣ, v x.val = 1 →
      μ (locIdele (u.below E) (localNorm E u x)) = 1) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ := by sorry

lemma eventually_mem_kerCompNorm {A : Set (FinPlace E')} (hA : ∀ u ∈ A, IsStepUnramifiedPlace μ u) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ := by sorry

lemma eventually_mem_of_baseChangeGf_congr {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : stdLevel E n ⊓ Gf.trivialOn n S ≤ H) {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, u.below E ∉ S) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'),
      ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - adeleOneOn A x • Y = 1 → g ∈ H := by sorry

noncomputable def congruenceLevel {F : Type} [Field F] [NumberField F] (n : Type) [Fintype n]
    [DecidableEq n] (k : 𝔸f F) (u : FinPlace F) :
    Subgroup (GL n (LocField u)) :=
  congruenceGL ((v.leSubmodule 1).comap (.mulLeft v.integer (k u))) id

lemma mem_congruenceLevel {k : 𝔸f E'} {u : FinPlace E'} {g : GL n (LocField u)} :
    g ∈ congruenceLevel n k u ↔ g ∈ localIntGL n u ∧ ∀ i j : n, k u * (g.val - 1) i j ∈ LocInt u := by sorry

lemma mem_localLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (S : Set (FinPlace E)) (g : Gf E' n) :
    g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' := by sorry

lemma isIntegrallyClosedIn_Ô : IsIntegrallyClosedIn (Ô E') (𝔸f E') := by sorry

noncomputable def intAdeleMap {F : Type} [Field F] [NumberField F] (f : E →+* F) : Ô E →+* Ô F :=
  (adeleMap f).restrict (Ô E) (Ô F) fun _ ↦ (adeleMap_mem_Ô f).mpr

@[simp] lemma intAdeleMap_iterate (i : ℕ) (x : Ô E) :
    ((intAdeleMap f)^[i] x : 𝔸f E) = (adeleMap f ^ i) x := by sorry

omit [CMType E] [CMType E'] in

lemma notMem_inertia_of_comap_ne {u : FinPlace E'} (h_moved : u.comap σ ≠ u) :
    σ ∉ u.asIdeal.inertia Gal(E'/E) := by sorry

variable (σ) in
include hμ in

lemma exists_intAdeleMap_eq_isUnit_sub_star :
    ∃ c : Ô E', intAdeleMap σ c = c ∧ IsUnit (c - star c) := by sorry

lemma galoisGf_mem_localLevel_congruenceLevel_iff {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hk_fixed : adeleMap (σ : E' →+* E') k = k) (S : Set (FinPlace E)) (g : Gf E' n) :
    galoisGf σ g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) := by sorry

lemma isMatchingLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hm_star : star m = m) (hk_fixed : adeleMap (σ : E' →+* E') k = k)
    (h_tame : ∀ e : Ô E', intAdeleMap σ e = e →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') (e * m))
    (h_idele : ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - (m : 𝔸f E') * y = 1 → d ∈ kerCompNorm E' μ)
    (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) (congruenceLevel n k)) := by sorry

lemma congruenceLevel_adeleOneOn_eq_localIntGL_of_mem {A : Set (FinPlace E')} (x : 𝔸f E')
    {u : FinPlace E'} (hu : u ∈ A) : congruenceLevel n (adeleOneOn A x) u = localIntGL n u := by sorry

lemma comap_localLevel_congruenceLevel_le {H : Subgroup (Gf E n)} {m : Ô E'} {k : 𝔸f E'}
    (hmk : m * k = 1)
    (h_mem_of_congr : ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - (m : 𝔸f E') • Y = 1 → g ∈ H) :
    (localLevel n univ (congruenceLevel n k)).comap baseChangeGf ≤ H := by sorry

include hσ hμ

lemma exists_isTameAtLevel_intAdeleMap :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ m : Ô E', intAdeleMap σ m = m →
      (∀ u : FinPlace E', (C : 𝓞 E') ∈ u.asIdeal →
        (∀ g : Gal(E'/E), g ∈ u.asIdeal.inertia Gal(E'/E)) → reduceAt u m = 0) →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') m := by sorry

lemma exists_isBaseChangeLevel {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ K : (u : FinPlace E') → Subgroup (GL n (LocField u)), IsBaseChangeLevel σ μ H K := by sorry

end New

end BaseChangeLevel
