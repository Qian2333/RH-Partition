import Lib.ClassField.Local.ArtinMap

namespace New

open Module QZChar Set FinPlace IsGalois

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]

private lemma QZChar.toHom_eq_abelianLift [IsTopologicalGroup Γ] (χ : QZChar Γ) (g : Γ) :
    toHom χ g = abelianLift χ (g : TopologicalAbelianization Γ) := by sorry

private lemma QZChar.mem_ker_iff_abelianLift_eq_one [IsTopologicalGroup Γ] (χ : QZChar Γ) (g : Γ) :
    g ∈ ker χ ↔ abelianLift χ (g : TopologicalAbelianization Γ) = 1 := by sorry

namespace IsPlaceOver

variable {A : ClosurePlace} {v : FinPlace K} (χ : QZChar Γ)
  {L : Type*} [Field L] [EmbeddedNumberField L] [Algebra K L]
  (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (U : Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

lemma ncard_above_mul_relIndex_eq_finrank :
    {u : FinPlace L | u.below K = v}.ncard * U.relIndex (decompGroup Γ A) = finrank K L := by sorry

variable {U}

lemma q_eq_and_comap_ne_self_of_decompGroup_le (h_dec : decompGroup Γ A ≤ U) (u : FinPlace L)
    (hu : u.below K = v) :
    u.q = v.q ∧ ∀ σ : Gal(L/K), σ ≠ 1 → u.comap σ ≠ u := by sorry

lemma range_abelianLift_comp_artinAt :
    ((abelianLift χ).comp (New.artinAt Γ v)).range = (decompGroup Γ A).map (toHom χ) := by sorry

lemma artinAt_trivial_iff_decompGroup_le :
    (∀ x : (LocField v)ˣ, abelianLift χ (New.artinAt Γ v x) = 1) ↔ decompGroup Γ A ≤ ker χ := by sorry

lemma artinAt_units_trivial_iff_inertiaGroup_le :
    (∀ x : (LocField v)ˣ, Valued.v x.val = 1 → abelianLift χ (New.artinAt Γ v x) = 1) ↔
      inertiaGroup Γ A ≤ ker χ := by sorry

lemma abelianLift_artinAt_of_inertiaGroup_le_ker (h_unr : inertiaGroup Γ A ≤ ker χ) {φ : Γ}
    (hφ : IsFrob A v.q φ) (x : Kˣ) :
    abelianLift χ (New.artinAt Γ v (ideleAt v (principalIdele x))) =
      Multiplicative.ofAdd ((v.valuation K x).log • χ.val φ) := by sorry

end IsPlaceOver

variable (χ : QZChar Γ) {L : Type} [Field L] [EmbeddedNumberField L] [Algebra K L]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

lemma QZChar.eventually_artinAt_eq_one :
    ∀ᶠ a : (𝔸f K)ˣ in nhds 1,
      a ∈ idelesUnitOff ∅ ∧ ∀ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v a)) = 1 := by sorry

@[local simp]
lemma abelianLift_artinMap_eq_finprod (χ : QZChar Γ) (a : (𝔸f K)ˣ) :
    abelianLift χ (artinMap Γ a) =
      ∏ᶠ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v a)) := by sorry

@[fun_prop]
lemma continuous_artinMap : Continuous (artinMap Γ) := by sorry

@[simp]
lemma artinMap_locIdele (v : FinPlace K) (x : (LocField v)ˣ) :
    artinMap Γ (locIdele v x) = artinAt Γ v x := by sorry

lemma artinMap_map_adeleNorm {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [MulSemiringAction Γ' Ω]
    [IsProGalois Γ' L Ω] {y : (𝔸f L)ˣ} {g : Γ} {g' : Γ'} (hy : artinMap Γ' y = g') (j : Ω →+* Ω)
    (hj : ∀ x : K, j (algebraMap K Ω x) = algebraMap L Ω (algebraMap K L x))
    (hg : ∀ z : Ω, j (g • z) = g' • j z) :
    artinMap Γ (y.map (adeleNorm K L)) = g := by sorry

end New
