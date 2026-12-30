import Lib.ClassField.Global.ArtinReciprocity

namespace New

open Subgroup QZChar QuotientGroup Set Module Function IsScalarTower Algebra

variable (Γ : Type)
  {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (χ : QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

open Pointwise in

lemma isClosed_range_artinMap : IsClosed (artinMap (K := K) Γ).range.carrier := by sorry

lemma artinMap_surjective : Surjective (artinMap (K := K) Γ) := by sorry

variable {Γ} [IsScalarTower K L Ω] [hχ : IsProGalois (ker χ) L Ω] [IsGalois K L]

lemma exists_isProGalois_ker_of_isCyclic (h_cyc : IsCyclic Gal(L/K)) :
    ∃ χ : QZChar Gal(Ω/K), IsProGalois (ker χ) L Ω := by sorry

omit [EmbeddedNumberField K] [EmbeddedNumberField L] in
variable [NumberField K] [NumberField L] in

lemma hasse_norm [IsCyclic Gal(L/K)] (x : Kˣ)
    (h_loc : ∀ v : FinPlace K,
      algebraMap K (LocField v) x ∈ closure
        (range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y)))
    (hx_pos : IsTotallyPositive x.val) :
    ∃ z : Lˣ, z.map (Algebra.norm K) = x := by sorry

omit [IsGalois K L] in

lemma index_ker_abelianLift_comp_artinMap :
    ((abelianLift χ).comp (artinMap Γ)).ker.index = finrank K L := by sorry

lemma abelianLift_artinMap_eq_one_iff (a : (𝔸f K)ˣ) :
    abelianLift χ (artinMap Γ a) = 1 ↔
      ∃ (x : Kˣ) (y : (𝔸f L)ˣ),
        IsTotallyPositive x.val ∧ a = principalIdele x * Units.map (adeleNorm K L) y := by sorry

end New
