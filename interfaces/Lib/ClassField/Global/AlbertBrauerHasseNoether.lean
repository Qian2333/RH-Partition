import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.HeckeL.ContinuationAtOne
import Lib.General.NumberTheory.SUnitsAndClassNumber

namespace New

open NumberField Complex DiscreteUnits Cohomology QZChar DiscreteModule ComplexEmbedding NeZero
  PadicInt Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

lemma Cohomology.isTotallyPositive_of_isTotallyComplex [t : IsTotallyComplex K] (x : K) :
    IsTotallyPositive x := by sorry

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

lemma Cohomology.isReal_comp_algebraMap {j : Ω →+* ℂ} (hj : ∀ x : Ω, j (c • x) = star (j x)) :
    IsReal (j.comp (algebraMap K Ω)) := by sorry

variable (Γ) in

lemma exists_isComplexConj [NumberField K] {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ c : Γ, IsComplexConj c := by sorry

include G in

lemma IsComplexConj.mul_self (hc : IsComplexConj c) : c * c = 1 := by sorry

lemma IsTotallyPositive.exists_resH2_cyclicClass_eq_zero {χ : ↥(QZChar Γ)} {x : Kˣ}
    (hx : IsTotallyPositive x.val) :
    ∃ U : OpenSubgroup Γ,
      (∀ c : Γ, IsComplexConj c → c ∈ U) ∧
      (unitsModule Γ).resH2 U
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) = 0 := by sorry

lemma IsComplexConj.false_of_isTotallyComplex (hc : IsComplexConj c) [t : IsTotallyComplex K] :
    False := by sorry

omit [TopologicalSpace Γ] in

lemma IsComplexConj.cyclotomicCharMod_eq_neg_one (hc : IsComplexConj c) {N : ℕ} [NeZero N] :
    cyclotomicCharMod Ω N c = -1 := by sorry

omit [TopologicalSpace Γ] in

lemma IsComplexConj.cyclotomicChar_eq_neg_one (hc : IsComplexConj c) (l : ℕ) [Fact (Nat.Prime l)] :
    cyclotomicChar Ω l c = -1 := by sorry

end New

section SecondInequality

open Complex Module QuotientGroup Subgroup AddChar Finset DFunLike New

attribute [local instance low] Fintype.ofFinite

lemma New.exists_mul_prod_eq_one {G ι : Type*} [Monoid G] [Fintype ι] (ψ : G →* ℂ) (c : ι → G →* ℂ)
    (h : ∀ x : G, (∀ i : ι, c i x ≠ -1) → ψ x = 1) :
    ∃ T : Finset ι, ψ * T.prod c = 1 := by sorry

variable {K : Type*}
  (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {W : Subgroup (𝔸f K)ˣ} (hW_open : W.IsOpen)
  (hW_pos : ∀ x : Kˣ, IsTotallyPositive x.val → principalIdele (x : Kˣ) ∈ W)

include hW_open hW_pos

lemma New.exists_hasPrimeDensity_addChar_uniformizer (f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ) :
    ∃ m : ℕ,
      HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
        ((if f = 0 then 1 else 0) - m) := by sorry

omit hW_pos in

private lemma index_re_le_sum_of_hasPrimeDensity [FiniteIndex W]
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W)
    (d : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ → ℂ)
    (hd : ∀ f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ,
      HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
        (d f)) :
    (W.index : ℂ).re ≤ (∑ f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ, (finrank K L : ℂ) * d f).re := by sorry

private lemma hasPrimeDensity_addChar_uniformizer_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W)
    (f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ) :
    HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
      (if f = 0 then 1 else 0) := by sorry

private lemma index_le_finrank_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) :
    W.index ≤ finrank K L := by sorry

lemma New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) (a : (𝔸f K)ˣ) :
    ∃ᶠ v : FinPlace K in Filter.cofinite, v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W := by sorry

lemma New.second_inequality (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) :
    FiniteIndex W ∧
    W.index ≤ finrank K L ∧
    ∀ a : (𝔸f K)ˣ, ∃ᶠ v : FinPlace K in Filter.cofinite,
      v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W := by sorry

end SecondInequality

namespace New

open Ideal NumberField Cohomology Units NeZero Algebra QZChar

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

@[local simp]
lemma map_adeleNorm_principalIdele (x : Lˣ) :
    (principalIdele x).map (adeleNorm K L) = principalIdele (x.map (Algebra.norm K)) := by sorry

lemma adeleNorm_mem_closure {y : 𝔸f L} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} :
    adeleNorm K L y v ∈
      closure (Set.range fun x : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K x)) := by sorry

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]

lemma abelianLift_artinAt_eq_one_of_mem_closure {v : FinPlace K} {u : (v.adicCompletion K)ˣ}
    (hu : u.val ∈
      closure (Set.range fun x : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K x))) :
    abelianLift χ (artinAt Γ v u) = 1 := by sorry

@[simp]
lemma abelianLift_artinMap_adeleNorm (y : (𝔸f L)ˣ) :
    abelianLift χ (artinMap Γ (Units.map (adeleNorm K L) y)) = 1 := by sorry

lemma exists_localNorm_of_abelianLift_artinAt {w : FinPlace L} {x : (LocField (w.below K))ˣ}
    (hx : abelianLift χ (artinAt Γ (w.below K) x) = 1) :
    ∃ y : (LocField w)ˣ, localNorm K w y = x := by sorry

open InfinitePlace Subgroup Finset Nat SUnit DiscreteModule MulSemiringAction Function

lemma relIndex_mul_index_sup {E G : Type*} [Group E] [CommGroup G] {f : E →* G} {J N : Subgroup G}
    {U : Subgroup E} (h_top : f.range ⊔ J = ⊤) (h_mem : ∀ {x : E}, f x ∈ J ↔ x ∈ U) :
    (N.comap f).relIndex U * (f.range ⊔ N ⊓ J).index = N.relIndex J := by sorry

omit [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] in

lemma relIndex_norm_unit_pow [IsGalois K L] {l : ℕ} (hl : l.Prime) (hL : Module.finrank K L = l)
    {S : Set (FinPlace K)} (hS : S.Finite) (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (h_unr : ∀ w : FinPlace L, w.below K ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {T : Set (FinPlace L)} (hT : T = FinPlace.comap (algebraMap K L) ⁻¹' S) :
    (((T.unit L).map (Units.map (Algebra.norm K))).relIndex (S.unit K) * l) ^ (l - 1) *
        l ^ (T.ncard + Fintype.card (InfinitePlace L)) =
      (l ^ l) ^ (S.ncard + Fintype.card (InfinitePlace K)) := by sorry

omit [NumberField K] [NumberField L] in

lemma isUnramifiedAtInfinitePlaces_of_mem_ker (hc : ∀ c : Γ, IsComplexConj c → c ∈ ker χ) :
    IsUnramifiedAtInfinitePlaces K L := by sorry

lemma card_range_abelianLift_comp_artinAt [IsGalois K L] {l : ℕ} (hl : l.Prime)
    (hL : Module.finrank K L = l) (v : FinPlace K) :
    Nat.card ((abelianLift χ).comp (artinAt Γ v)).range ^ (l - 1) *
      l ^ {w : FinPlace L | w.below K = v}.ncard = l ^ l := by sorry

private noncomputable def localSymbols (χ : QZChar Γ) (S : Finset (FinPlace K)) :
    (𝔸f K)ˣ →* (i : S) → ((abelianLift χ).comp (artinAt Γ i)).range :=
  MonoidHom.pi fun v : SetLike.coe S ↦
    ((abelianLift χ).comp (artinAt Γ v.val)).rangeRestrict.comp (ideleAt v.val)

private lemma relIndex_ker_localSymbols_pow_mul_pow [IsGalois K L]
    (hl : (Module.finrank K L).Prime) (S : Finset (FinPlace K))
    (hT : (FinPlace.comap (algebraMap K L) ⁻¹' (S : Set (FinPlace K))).Finite) :
    (localSymbols χ S).ker.relIndex (idelesUnitOff S) ^ (Module.finrank K L - 1) *
        Module.finrank K L ^ (FinPlace.comap (algebraMap K L) ⁻¹' (S : Set (FinPlace K))).ncard =
      (Module.finrank K L ^ Module.finrank K L) ^ #S := by sorry

lemma exists_map_norm_eq_of_abelianLift_artinAt_eq_one [IsGalois K L]
    (hl : (Module.finrank K L).Prime) (hc : ∀ c : Γ, IsComplexConj c → c ∈ ker χ) {x : Kˣ}
    (hx : ∀ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1) :
    ∃ z : Lˣ, z.map (Algebra.norm K) = x := by sorry

lemma albert_brauer_hasse_noether (α : (unitsModule Γ).H2)
    (h_dec : ∀ {A : ClosurePlace} {v : FinPlace K}, IsPlaceOver A v →
      (unitsModule Γ).resH2 (decompGroup Γ A) α = 0)
    (U : OpenSubgroup Γ) (h_conj : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U α = 0) :
    α = 0 := by sorry

end New
