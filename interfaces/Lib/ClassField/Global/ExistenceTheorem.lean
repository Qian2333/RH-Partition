import Lib.ClassField.Global.NormTheorems

namespace New

open NumberField QuotientGroup Subgroup Set QZChar Cohomology Function QZ DiscreteUnits NeZero
  Module Nat Pi Fact

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

@[simp]
lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y : 𝔸f M, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y := by sorry

noncomputable abbrev idelesPowAt (n : ℕ) : Subgroup (𝔸f K)ˣ :=
  ⨅ v : S, (powMonoidHom n).range.comap (ideleAt v.val)

lemma idelesPowAt_one : idelesPowAt S 1 = ⊤ := by sorry

lemma val_ideleAt_principalIdele (v : FinPlace K) (x : Kˣ) :
    ((ideleAt v (principalIdele x) : (LocField v)ˣ) : LocField v) = algebraMap K (LocField v) x := by sorry

private lemma cokerKerIndex_natCast_eq_index_range_powMonoidHom_div {Y : Type} [CommGroup Y]
    (n : ℕ) :
    cokerKerIndex (n : End ℤ (Additive Y)) =
      ((powMonoidHom n : Y →* Y).range.index : ℚ) / Nat.card (powMonoidHom n : Y →* Y).ker := by sorry

lemma index_range_pow_eq {Y : Type} [CommGroup Y] {n t : ℕ}
    (h_coker :
      let q := cokerKerIndex (n : End ℤ (Additive Y))
      q ≠ 0 ∧ q = t) :
    let f := (powMonoidHom n : Y →* Y)
    f.range.index ≠ 0 ∧ f.range.index = t * Nat.card f.ker := by sorry

lemma index_pow_local_le (v : FinPlace K) :
    let i := (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).range.index
    i ≠ 0 ∧ i ≤ n ^ 2 * (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by sorry

lemma index_idelesPowAt_ne_zero_and_le [Fintype S] :
    (idelesPowAt S n).index ≠ 0 ∧
      (idelesPowAt S n).index ≤ n ^ (2 * S.ncard + finrank ℚ K) := by sorry

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

lemma QZChar.sup_le_ker_abelianLift_artinMap (n : ℕ) (χ : QZChar Γ)
    (h_conj : ∀ c : Γ, IsComplexConj c → χ.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), n • χ.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), χ.val g = 0) :
    principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S ≤
      (abelianLift χ).ker.comap (artinMap Γ) := by sorry

lemma QZChar.eq_zero_of_unramified_off (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (z : Z1 (Representation.trivial ℤ Γ V))
    (h_conj : ∀ c : Γ, IsComplexConj c → z.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), z.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), z.val g = 0) (g : Γ) :
    z.val g = 0 := by sorry

lemma sum_ord_smul_frob_eq_zero {n : ℕ} {χ : QZChar Γ} (hχ_tors : n • χ = 0) {x : Kˣ}
    (h_art : abelianLift χ (artinMap Γ (principalIdele x)) = 1)
    {J : Type*} [Fintype J] {w : J → FinPlace K} (hw : Injective w)
    {A : J → ClosurePlace} (hA : ∀ j : J, IsPlaceOver (A j) (w j))
    {s : J → Γ} (hs : ∀ j : J, IsFrob (A j) (w j).q (s j))
    (hχ_unram : ∀ j : J, inertiaGroup Γ (A j) ≤ ker χ)
    (h_rest : ∀ v ∉ range w,
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 ∨
      (∃ r : DiscreteUnits Ω,
        placeOver v ((ofBase Γ Ω (Additive.ofMul x)).val - n • r).toMul.val = 1 ∧
          ∀ g ∈ inertiaGroup Γ (placeOver v), unitsRep g r = r) ∧
        inertiaGroup Γ (placeOver v) ≤ ker χ) :
    ∑ j : J, -((w j).valuation K x).log • χ.val (s j) = 0 := by sorry

lemma IsPlaceOver.smul_root_eq_of_local_pow {A : ClosurePlace} {v : FinPlace K}
    (h_over : IsPlaceOver A v) {x : Kˣ}
    (hx_pow : ideleAt v (principalIdele x) ∈ (powMonoidHom n).range)
    {r : Ω} (hr : r ^ n = algebraMap K Ω x) (g : Γ) (hg : g ∈ decompGroup Γ A)
    (h_fix : cyclotomicCharMod Ω n g = 1) : g • r = r := by sorry

omit [Algebra K Ω] in

lemma index_sup_idelesPowAt_le [IsTotallyComplex K] {S : Set (FinPlace K)} (hS_fin : S.Finite)
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (h_loc : ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range)
    (h_tors : n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker) :
    (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≠ 0 ∧
      (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≤
        (powMonoidHom n : S.unit K →* S.unit K).range.index := by sorry

lemma rootPowHom_injective : Injective (rootPowHom Ω n).val := by sorry

end

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

variable (K) in
include K in
omit [NumberField K] in

lemma exists_kummer_hom (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      ∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a := by sorry

variable (K) in

noncomputable def kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
      Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
  (exists_kummer_hom K h_fix).choose

omit [NumberField K] in

lemma rootPowHom_kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants)
    (a : DiscreteUnits Ω) (ha : n • a = ↑x) (g : Γ) :
    (rootPowHom Ω n).val ((kummerChar K h_fix x).val g) = unitsRep g a - a := by sorry

omit [NumberField K] in

lemma kummerChar_apply_eq_zero_iff (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) {a : DiscreteUnits Ω}
    (ha : n • a = ↑x) (g : Γ) : (kummerChar K h_fix x).val g = 0 ↔ unitsRep g a = a := by sorry

private lemma QZChar.mem_ker_iff_val_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    (χ : QZChar G) (g : G) : g ∈ ker χ ↔ χ.val g = 0 := by sorry

omit [NumberField K] [NeZero n] in

private lemma val_pow_eq_algebraMap_of_nsmul_eq_ofBase {x : Kˣ} {r : DiscreteUnits Ω}
    (hr : n • r = (ofBase Γ Ω (Additive.ofMul x)).val) :
    (r.toMul : Ω) ^ n = algebraMap K Ω x := by sorry

private lemma kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {v : FinPlace K}
    (hn_unit : (n : 𝓞 K) ∉ v.asIdeal) {x : Kˣ} (hx_unit : v.valuation K (x : K) = 1) {g : Γ}
    (hg : g ∈ inertiaGroup Γ (placeOver v)) :
    (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul x))).val g = 0 := by sorry

private lemma exists_unit_pow_eq_of_nsmul_eq_ofBase {S : Set (FinPlace K)} {u : S.unit K}
    {y : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants}
    (hy : n • y = ofBase Γ Ω (Additive.ofMul (u : Kˣ))) :
    ∃ x : S.unit K, ofBase Γ Ω (Additive.ofMul (x : Kˣ)) = y ∧ x ^ n = u := by sorry

private lemma dvd_natCard_ker_powMonoidHom_of_cyclotomicCharMod_eq_one
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (S : Set (FinPlace K)) :
    n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker := by sorry

private lemma mem_range_powMonoidHom_of_kummerChar_eq_zero
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {S : Set (FinPlace K)} {u : S.unit K}
    (hu : ∀ g : Γ, (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))).val g = 0) :
    u ∈ (powMonoidHom n : S.unit K →* S.unit K).range := by sorry

private lemma subgroupOf_comap_idelesPowAt_le_range_powMonoidHom
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) [IsTotallyComplex K] {S : Set (FinPlace K)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) :
    ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range := by sorry

lemma mem_sup_of_kummerChar_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] {S : Set (FinPlace K)}
    (hS_fin : S.Finite) (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) (a : (𝔸f K)ˣ)
    (ha : ∀ u : S.unit K,
      abelianLift (ofZModCocycle n (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul u.val))))
        (artinMap Γ a) = 1) :
    a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S := by sorry

lemma exists_kummer_chars (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      (∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a) ∧
      ∀ [IsTotallyComplex K] {S : Set (FinPlace K)}, S.Finite →
        principalIdele.range ⊔ idelesUnitOff S = ⊤ →
        (∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) →
        ∀ a : (𝔸f K)ˣ,
          (∀ u : S.unit K,
            abelianLift (ofZModCocycle n (κ (ofBase Γ Ω (Additive.ofMul u.val))))
              (artinMap Γ a) = 1) →
          a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S := by sorry

lemma QZChar.apply_eq_zero_of_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] (ψ : QZChar (𝔸f K)ˣ)
    (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1)
    {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) : ψ.val a = 0 := by sorry

end Kummer

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

lemma exists_comp_artinMap_of_ker_le (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ)
    (h_ker : (artinMap Γ).ker ≤ θ.ker) :
    ∃ μ : Γ →* C, Continuous μ ∧ ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → μ g = θ x := by sorry

lemma QZChar.commutator_le_commutator_ker {G : Type*} [Group G] [TopologicalSpace G] (χ : QZChar G)
    [Finite (G ⧸ ker χ)] :
    commutator G ≤ ⁅(⊤ : Subgroup G), ker χ⁆ := by sorry

omit [NumberField K] in

private lemma QZChar.topologicalClosure_commutator_le_map_ker (χ : QZChar Γ) [Finite (Γ ⧸ ker χ)]
    (μ : ker χ →* Multiplicative QZ) (hμ_cont : Continuous μ)
    (hμ_conj : ∀ (g : Γ) (k : ker χ), μ (MulAut.conjNormal g k) = μ k) :
    (commutator Γ).topologicalClosure ≤ μ.ker.map (ker χ).subtype := by sorry

private lemma map_conjNormal_eq_of_forall_artinMap_eq (χ : QZChar Γ) [Finite (Γ ⧸ ker χ)]
    (ψ : QZChar (𝔸f K)ˣ) (μ : ker χ →* Multiplicative QZ)
    (hμ : ∀ (z : (𝔸f (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))ˣ) (k : ker χ),
      artinMap (ker χ) z = k →
        μ k = toHom ψ (z.map (adeleNorm K (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))))
    (g : Γ) (k : ker χ) :
    μ (MulAut.conjNormal g k) = μ k := by sorry

private lemma QZChar.apply_eq_zero_of_pow_eq_one_of_artinMap_eq_one [IsTotallyComplex K]
    (ψ : QZChar (𝔸f K)ˣ) (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1) {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) :
    ψ.val a = 0 := by sorry

lemma exists_comp_artinMap [IsTotallyComplex K] [T1Space C] (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ)
    (hθ_rat : ∀ x : Kˣ, θ (principalIdele x) = 1) :
    ∃ μ : Γ →* C, Continuous μ ∧ ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → μ g = θ x := by sorry

variable {Γ} in

structure OddPart.IsUnramifiedTorsionHom (m : ℕ) {B : Type*} [AddCommGroup B] (x : Γ → B) :
    Prop where

  isLocallyConstant : IsLocallyConstant x

  map_mul (g h : Γ) : x (g * h) = x g + x h

  nsmul_eq_zero (g : Γ) : m • x g = 0

  unramified : ∀ v : FinPlace K, v ∉ S → ∀ g : Γ, g ∈ inertiaGroup Γ (placeOver v) → x g = 0

private lemma index_map_artinMap_dvd_classNumber_mul_index (m : ℕ) :
    ((principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S).map (artinMap Γ)).index ∣
      classNumber K * (idelesPowAt S m).index := by sorry

lemma OddPart.exists_detecting_points_hom [IsTotallyComplex K] (m : ℕ)
    (h_finite : (idelesPowAt S m).index ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Γ) (n : ι → ℕ),

      (∀ i : ι, 2 ≤ n i) ∧

      ∏ i : ι, n i ∣ classNumber K * (idelesPowAt S m).index ∧

      ∀ {B : Type*} [AddCommGroup B] {x : Γ → B}, IsUnramifiedTorsionHom S m x →
        (∀ i : ι, n i • x (p i) = 0) ∧ ((∀ i : ι, x (p i) = 0) → x = 0) := by sorry

end ExistenceTheorem

end New
