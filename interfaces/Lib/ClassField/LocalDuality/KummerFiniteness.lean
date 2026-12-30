import Lib.ClassField.GaloisCohomology.KummerCyclicClasses
import Lib.ClassField.GaloisCohomology.TateIndexFormula

section LocalPowerIndex

open Ideal Quotient Nat Polynomial Valuation IsLocalRing Function.Exact Module LinearMap

lemma New.exists_root_near_one {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω)
    {l : ℕ} {a : Ω} {r : A.ValueGroup} (hr : r ≠ 0) (ha : A.valuation (a - 1) ≤ A.valuation l * r) :
    ∃ z : Ω, a = z ^ l ∧ A.valuation (z - 1) ≤ r := by sorry

lemma New.exists_local_root_near_one (Γ : Type*) {L Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] (A : ValuationSubring Ω)
    [hLocal : IsLocalGalois Γ L A] {l : ℕ} [NeZero l] {a : L} {r : A.ValueGroup} (hr : r ≠ 0)
    (hr_lt : r < A.valuation l) (ha : A.valuation (algebraMap L Ω a - 1) ≤ A.valuation l * r) :
    ∃ x : L, a = x ^ l ∧ A.valuation (algebraMap L Ω x - 1) ≤ r := by sorry

lemma New.IsLocalGalois.finite_quotient_span_singleton {Γ L Ω : Type} [Group Γ]
    [TopologicalSpace Γ] [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω]
    {A : ValuationSubring Ω} (hLocal : IsLocalGalois Γ L A) {x : valRingBelow L A} (hx : x ≠ 0) :
    Finite (valRingBelow L A ⧸ span {x}) := by sorry

lemma New.eq_one_of_pow_eq_one_of_valuation_sub_lt {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {A : ValuationSubring Ω} {l : ℕ} {u : L} (h_pow : u ^ l = 1)
    (h_close : A.valuation (algebraMap L Ω u - 1) < A.valuation l) : u = 1 := by sorry

lemma New.IsLocalGalois.exists_surjective_ord {Γ L Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (hLocal : IsLocalGalois Γ L A) {π : Lˣ} (hπ : IsUniformiser A π.val) {Y : Type} [AddCommGroup Y]
    (y : Y ≃+ Additive Lˣ) :
    ∃ f : Y →+ ℤ, Function.Surjective f ∧ ∀ (a : Y) (n : ℤ),
      A.valuation.comap (algebraMap L Ω) (y a).toMul = A.valuation.comap (algebraMap L Ω) π ^ n ↔
        f a = n := by sorry

lemma New.cokerKerIndex_local_units {Γ L Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field L]
    [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (hLocal : IsLocalGalois Γ L A) (l : ℕ) [NeZero l] {Y : Type} [AddCommGroup Y]
    (y : Y ≃+ Additive Lˣ) :

    cokerKerIndex (l : End ℤ Y) ≠ 0 ∧

    cokerKerIndex (l : End ℤ Y) =
      l * Nat.card (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) := by sorry

end LocalPowerIndex

section LocalFiniteness

open Nat Function HasEnoughRootsOfUnity NeZero LinearMap CommGroup Ideal

namespace New.IsLocalGalois

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

lemma card_kummer_cocycles [hLocal : IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    let c := Nat.card (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker

    0 < c ∧

    c = n ^ 2 * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) := by sorry

lemma finite_ker_natCast_Z1_unitsModule [IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    Finite (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker := by sorry

lemma card_ker_natCast_Z1_unitsModule [IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    Nat.card (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker =
      n ^ 2 * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) := by sorry

lemma finite_Z1 [IsLocalGalois Γ k A] ⦃R : Type⦄ [CommRing R] (M : DiscreteModule R Γ)
    [Finite M] : Finite (Z1 M.ρ) := by sorry

end New.IsLocalGalois

end LocalFiniteness
