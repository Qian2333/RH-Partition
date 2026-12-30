import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Lib.General.Groups.ProfiniteCharacters

section LocalFrobenius

open IsLocalRing FiniteField Polynomial Ideal.Quotient MulSemiringAction Subgroup

private lemma New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup {Γ Ω : Type*}
    [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) :
    IsInvariantSubring Γ (valRingBelow Ω A).toSubring := by sorry

private lemma New.isFrob_iff_forall_smul_residue_eq_pow {Γ Ω : Type*} [Group Γ] [Field Ω]
    [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A)
    (g : Γ) (q : ℕ) :
    letI := (New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup
      h_decomp).toMulSemiringAction
    IsFrob A q g ↔ ∀ y : ResidueField (valRingBelow Ω A), g • y = y ^ q := by sorry

lemma New.IsLocalGalois.frobenius_spec {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K]
    [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    [L : IsLocalGalois Γ K A] :

    (∃ φ : Γ, IsFrob A (residueCard K A) φ) ∧

    (∀ {φ : Γ}, IsFrob A (residueCard K A) φ →
      DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ)) ∧

    ∀ x : valRingBelow Ω A, IsIntegral (valRingBelow K A) (x : Ω) := by sorry

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

lemma New.IsLocalGalois.exists_isFrob [L : IsLocalGalois Γ K A] :
    ∃ φ : Γ, IsFrob A (residueCard K A) φ := by sorry

lemma New.IsLocalGalois.denseRange_frob_pow_mul_inertia [L : IsLocalGalois Γ K A] {φ : Γ}
    (hφ : IsFrob A (residueCard K A) φ) :
    DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) := by sorry

lemma New.IsLocalGalois.isIntegral_valRingBelow [L : IsLocalGalois Γ K A] (x : valRingBelow Ω A) :
    IsIntegral (valRingBelow K A) (x : Ω) := by sorry

end LocalFrobenius

namespace New

section LocalValuation

open IsDiscreteValuationRing Subgroup MulAction Ideal Cohomology Finset Valuation

variable {Γ k Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

lemma IsUniformiser.valuationVia_lt_one {π : k} (h : IsUniformiser A π) : valuationVia k A π < 1 := by sorry

lemma dvd_iff_valuationVia_le {x y : valRingBelow k A} :
    x ∣ y ↔ valuationVia k A y ≤ valuationVia k A x := by sorry

lemma isUniformiser_iff_irreducible [IsDiscreteValuationRing (valRingBelow k A)] {π : k} :
    IsUniformiser A π ↔ ∃ h : π ∈ valRingBelow k A, Irreducible (⟨π, h⟩ : valRingBelow k A) := by sorry

lemma Cohomology.exists_val_eq_pow_index [h_galois : IsProGalois Γ k Ω]
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) (x : Ω) :
    ∃ c : k, valuationVia k A c = A.valuation x ^ (stabilizer Γ x).index := by sorry

lemma IsUniformiser.card_quotient_span_eq_pow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : valRingBelow k A} (a : ℕ)
    (hx : valuationVia k A x = valuationVia k A π ^ a) :
    Nat.card (valRingBelow k A ⧸ span {x}) = residueCard k A ^ a := by sorry

lemma IsUniformiser.exists_valuationVia_eq_zpow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) (x : k) (hx : x ≠ 0) :
    ∃ a : ℤ, valuationVia k A x = valuationVia k A π ^ a := by sorry

lemma IsUniformiser.exists_addMonoidHom_valuation_pow_eq_iff (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) :
    ∃ f : DiscreteUnits Ω →+ ℚ, ∀ p : kˣ, IsUniformiser A p.val →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia k A p ^ a ↔ n * f x = a := by sorry

lemma IsUniformiser.valuation_pow_eq_zpow_iff_mul_ordRat_eq (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : DiscreteUnits Ω} (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * ordRat k A x = a := by sorry

lemma IsUniformiser.ordRat_eq_one (L : IsLocalGalois Γ k A) {π : kˣ} (h : IsUniformiser A π.val) :
    ordRat k A (DiscreteUnits.ofBase Γ Ω (Additive.ofMul π)) = 1 := by sorry

lemma IsLocalGalois.exists_isUniformiser (L : IsLocalGalois Γ k A) :
    ∃ π : kˣ, IsUniformiser A π.val := by sorry

lemma IsLocalGalois.ordRat_eq_zero (L : IsLocalGalois Γ k A) {x : DiscreteUnits Ω} :
    ordRat k A x = 0 ↔ A x.toMul = 1 := by sorry

end LocalValuation

section LocalExtension

open Nat IsLocalRing Module Algebra.TensorProduct Ideal Subtype Rat IsIntegralClosure ResidueField

universe w

variable {Γ k : Type*} {Ω : Type w} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [G : IsLocalGalois Γ k A]

lemma valuation_residueCard_lt_one : A (residueCard k A) < 1 := by sorry

variable (k A) in

structure IsRamificationData (k' : Type*) [Field k'] [Algebra k' Ω] (n e f : ℕ) : Prop where

  mul_eq : e * f = n

  residueCard_eq : residueCard k' A = residueCard k A ^ f

  ordRat_eq : ordRat k' A = e • ordRat k A

variable (k A) in

structure IsLocalExtension (V : Subgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω] : Prop where

  isLocalGalois : IsLocalGalois V k' A

  exists_isRamificationData :
    ∃ e f : ℕ, IsRamificationData k A k' V.index e f ∧ (inertiaGroup Γ A ≤ V → e = 1)

  card_quotient (n : ℕ) :
    Nat.card (valRingBelow k' A ⧸ span {(n : valRingBelow k' A)}) =
      Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) ^ V.index

private lemma ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow {V : Subgroup Γ} {k' : Type*}
    [Field k'] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] (L : IsLocalGalois V k' A)
    {π : kˣ} (hπ : IsUniformiser A π.val) {π' : k'ˣ} (hπ' : IsUniformiser A π'.val) {e : ℕ}
    (hπ_val : valuationVia k' A (algebraMap k k' π) = valuationVia k' A π'.val ^ (e : ℤ)) :
    ordRat k' A = e • ordRat k A := by sorry

private lemma index_le_of_isFrob_pow_mem {V : OpenSubgroup Γ} {σ : Γ}
    (hσ : IsFrob A (residueCard k A) σ) {f : ℕ} [NeZero f]
    (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) (h_pow : σ ^ f ∈ (V : Subgroup Γ)) :
    V.index ≤ f := by sorry

lemma IsLocalGalois.isLocalExtension (V : OpenSubgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' := by sorry

lemma IsLocalGalois.of_finite (V : OpenSubgroup Γ)
    (k' : Type w := fixedFieldOf (V : Subgroup Γ)) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' := by sorry

lemma IsLocalGalois.isLocalExtension_fixedFieldOf (V : OpenSubgroup Γ) :
    IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) := by sorry

lemma IsLocalGalois.exists_ordRat_eq_intCast {x : DiscreteUnits Ω}
    (h_fixed : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) :
    ∃ n : ℤ, ordRat k A x = n := by sorry

end LocalExtension

section UnramifiedCharacters

variable {Γ Ω k : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

lemma exists_openNormalSubgroup_apply_eq {Y X : Type*} [IsProGalois Γ k Ω] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y : Y, f (u, y) = f (1, y) := by sorry

lemma existsUnique_unramified_char {φ : Γ} (hφ : IsFrob A (residueCard k A) φ) (r : QZ) :
    ∃! χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) ∧ χ.val φ = r := by sorry

end UnramifiedCharacters

end New
