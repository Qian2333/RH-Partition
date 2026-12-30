import Lib.Adelic.Adeles.IdeleModulus
import Lib.ClassField.LocalDuality.DualityInequality
import Lib.ClassField.Places.TameInertia

noncomputable section

namespace New

lemma star_locIdele {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] {v : FinPlace E}
    (x : (LocField v)ˣ) :
    star (locIdele v x) = locIdele (star v) (x.map (conjLoc rfl).toMonoidHom) := by sorry

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

def algHeckeChars : Subgroup (((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ)) :=
  Subgroup.ofDiv
    {θ : ((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ) |
      IsOpen (SetLike.coe θ.1.ker) ∧
      ∀ x : Kˣ, θ.1 (principalIdele x) = ∏ σ : K →+* ℂ, σ x ^ (-θ.2.toAdd σ)}
    ⟨1, by simp⟩ fun θ hθ η hη ↦ by
      constructor
      ·
        exact Subgroup.isOpen_mono (H₁ := θ.1.ker ⊓ η.1.ker) (by aesop_cat) (hθ.1.inter hη.1)
      · simp_all [zpow_add₀, field, Finset.prod_mul_distrib]

abbrev AlgHeckeChar : Type := ↥(algHeckeChars K)

abbrev AlgHeckeChar.character {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (𝔸f K)ˣ →* ℂˣ :=
  θ.val.1

abbrev AlgHeckeChar.infinityType {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (K →+* ℂ) → ℤ :=
  θ.val.2.toAdd

variable {K} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

def artinAt (v : FinPlace K) :
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)ˣ →*
      Γ ⧸ (commutator Γ).topologicalClosure :=

  (QuotientGroup.map _ (commutator Γ).topologicalClosure (decompGroup Γ (placeOver v)).subtype
      (Set.MapsTo.closure (fun g hg ↦
        map_derivedSeries_le_derivedSeries (decompGroup Γ (placeOver v)).subtype 1 ⟨g, hg, rfl⟩)
        (by fun_prop))).comp (localArtin Γ (placeOver v) v)

def artinMap : (𝔸f K)ˣ →* TopologicalAbelianization Γ :=
  Classical.epsilon fun f : (𝔸f K)ˣ →* TopologicalAbelianization Γ ↦
    ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
      QZChar.abelianLift χ (f a) =
        ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a))

theorem abelianLift_artinMap_eq_finprod_of_exists
    (h_exists : ∃ f : (𝔸f K)ˣ →* TopologicalAbelianization Γ,
      ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
        QZChar.abelianLift χ (f a) =
          ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)))
    (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ) :
    QZChar.abelianLift χ (artinMap Γ a) =
      ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)) := by sorry

end New

section LocalArtinMap

open QuotientGroup

lemma New.IsLocalArtin.exists_frob_of_isUniformiser {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    [L : IsLocalGalois Γ k A] {π : kˣ} {F : kˣ →* TopologicalAbelianization Γ}
    (hF : IsLocalArtin Γ k A F) (h : IsUniformiser A π.val) :
    ∃ φ : Γ, IsFrob A (residueCard k A) φ ∧ F π = φ⁻¹ := by sorry

end LocalArtinMap

namespace New

open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

lemma isOpen_of_forall_pow_mem {n : ℕ} (hn : n ≠ 0) {T : Subgroup (LocField w)ˣ}
    (h_pow : ∀ y : (LocField w)ˣ, y ^ n ∈ T) :
    T.IsOpen := by sorry

lemma continuous_hom_locField_units [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (f : (LocField w)ˣ →* TopologicalAbelianization Γ) :
    Continuous f := by sorry

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

def inertiaAbove (S : Set (FinPlace K)) : Set Gal(Ω/K) :=
  {g : Gal(Ω/K) | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}

namespace IsPlaceOver

include h

lemma isLocalArtin_comp_unitsMap {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j)
    {f : (LocField w)ˣ →* TopologicalAbelianization (decompGroup Γ A)}
    (hf : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by sorry

lemma isLocalArtin_localArtin {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j) :
    let f := localArtin Γ A w

    IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f ∧

    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by sorry

omit h [Algebra K Ω] in

lemma finite_and_localNorm_eq_norm (k : Type) [Field k] [NumberField k] [Algebra k K]
    (w : FinPlace K) :
    letI : Algebra (LocField (w.below k)) (LocField w) := (locMap (algebraMap k K) rfl).toAlgebra
    Module.Finite (LocField (w.below k)) (LocField w) ∧
    ∀ y : (LocField w)ˣ, localNorm k w y = y.map (Algebra.norm (LocField (w.below k))) := by sorry

omit h in

lemma _root_.New.IsPadicAt.below {k : Type} [Field k] [EmbeddedNumberField k] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)] {i : Ω →+* PadicAlgCl p}
    (h_at : IsPadicAt w p A i) {j : Ω →+* Ω}
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    letI : Algebra (LocField (w.below k)) (PadicAlgCl p) :=
      ((algebraMap (LocField w) (PadicAlgCl p)).comp (locMap (algebraMap k K) rfl)).toAlgebra
    IsPadicAt (w.below k) p (A.comap j) (i.comp j) := by sorry

section Norm

variable {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k] [EmbeddedNumberField k]
  [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K]

omit h in

structure _root_.New.IsNormCompatible (A : ClosurePlace) (w : FinPlace K) (ψ : Γ →* Γ')
    (j : Ω →+* Ω) (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x) : Prop where

  localArtin_localNorm {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      (⟨ψ g, decompGroup.map hψ g.property⟩ : decompGroup Γ' (A.comap j))

  exists_localNorm_eq {χ : QZChar (decompGroup Γ' (A.comap j))} {x : (LocField (w.below k))ˣ}
    (hχ : ∀ g' : decompGroup Γ' (A.comap j), χ.val g' = 0 ↔ ∃ g : decompGroup Γ A, ψ g = g')
    (hx : abelianLift χ (localArtin Γ' (A.comap j) (w.below k) x) = 1) :
    ∃ y : (LocField w)ˣ, localNorm k w y = x

omit h in

lemma localArtin_localNorm_eq_of_isCompletionEmb {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below k)) (LocField w)]
    [Module.Finite (LocField (w.below k)) (LocField w)]
    [Algebra (LocField w) (PadicAlgCl p)] [Algebra (LocField (w.below k)) (PadicAlgCl p)]
    [IsScalarTower (LocField (w.below k)) (LocField w) (PadicAlgCl p)]
    {i : Ω →+* PadicAlgCl p} (emb_w : IsCompletionEmb w p Γ A i) {j : Ω →+* Ω}
    (emb_u : IsCompletionEmb (w.below k) p Γ' (A.comap j) (i.comp j))
    (φ : decompGroup Γ A →* decompGroup Γ' (A.comap j)) (φ_cont : Continuous φ)
    (hφ : ∀ (g : decompGroup Γ A) (x : PadicAlgCl p), φ g • x = g • x)
    (norm_eq : ∀ y : (LocField w)ˣ,
      localNorm k w y = y.map (Algebra.norm (LocField (w.below k))))
    (art_u : IsLocalArtin (decompGroup Γ' (A.comap j)) (LocField (w.below k)) (intQpBar p)
      (localArtin Γ' (A.comap j) (w.below k)))
    (art_w : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) (localArtin Γ A w))
    {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      ((φ g : decompGroup Γ' (A.comap j)) :
        TopologicalAbelianization (decompGroup Γ' (A.comap j))) := by sorry

lemma isNormCompatible (ψ : Γ →* Γ') (j : Ω →+* Ω)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    IsNormCompatible (k := k) A w ψ j hψ := by sorry

lemma localArtin_localNorm (ψ : Γ →* Γ') (j : Ω →+* Ω := 1)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x := by tauto)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x) := by simp) :
    IsNormCompatible (k := k) A w ψ j hψ := by sorry

end Norm

lemma denseRange_localArtin : DenseRange (localArtin Γ A w) := by sorry

lemma exists_isFrob_localArtin_eq_inv {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    ∃ s : decompGroup Γ A, IsFrob A w.q s.val ∧ localArtin Γ A w x = s⁻¹ := by sorry

lemma exists_mem_inertiaGroup_localArtin_eq {x : (LocField w)ˣ} (hx : v x.val = 1) :
    ∃ s : decompGroup Γ A, ↑s ∈ inertiaGroup Γ A ∧ localArtin Γ A w x = s := by sorry

lemma exists_localArtin_eq_of_isFrob_pow {g : Γ} {n : ℕ} (hg : IsFrob A (w.q ^ n) g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) := by sorry

lemma exists_localArtin_eq_of_mem_inertiaGroup {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    ∃ x : (LocField w)ˣ, v x.val = 1 ∧
      localArtin Γ A w x = (⟨g, hg.left⟩ : decompGroup Γ A) := by sorry

lemma exists_localArtin_eq_of_isFrob {g : Γ} (hg : IsFrob A w.q g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-1) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) := by sorry

lemma exists_localArtin_eq {q : ℕ} {g : Γ} (hg : IsFrob A q g⁻¹) (n : ℕ)
    (hq : q = w.q ^ n := by simp) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) := by sorry

lemma artinAt_eq_of_localArtin_eq {x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ}
    {g : decompGroup Γ A} (hg : localArtin Γ A w x = g) :
    artinAt Γ w x = g := by sorry

lemma abelianLift_artinAt (χ : ↥(QZChar Γ))
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ) :
    abelianLift χ (New.artinAt Γ w x) =
      abelianLift (QZChar.comap (subgroupIncl (decompGroup Γ A)) χ) (localArtin Γ A w x) := by sorry

lemma abelianLift_artinAt_principal (χ : ↥(QZChar Γ)) (x : Kˣ) :
    classOfInvariant (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (abelianLift χ (New.artinAt Γ w (ideleAt w (principalIdele x)))).toAdd =
      -(unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) := by sorry

lemma abelianLift_artinAt_eq_one_iff {χ : ↥(QZChar Γ)} {x : Kˣ} :
    abelianLift χ (New.artinAt Γ w (ideleAt w (principalIdele x))) = 1 ↔
      (unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) = 0 := by sorry

open Valuation

omit h in

lemma valuation_smul_div_sub_lt_one {G k E : Type} [Group G] [TopologicalSpace G] [Field k]
    [Field E] [Algebra k E]
    [MulSemiringAction G E] {B : ValuationSubring E} [L : IsLocalGalois G k B]
    {F : kˣ →* TopologicalAbelianization G} (hF : IsLocalArtin G k B F) {π u : kˣ}
    (hπ : IsUniformiser B π.val) (hu : B.valuation (algebraMap k E u) = 1) {g : G} (hg : F u = g)
    {y : E} (hy : y ^ (residueCard k B - 1) = algebraMap k E π) :
    B.valuation (g • y / y - algebraMap k E u) < 1 := by sorry

lemma valuation_sub_lt_one_iff_of_localArtin_eq {π : K} (hπ : IsUniformiser A π)
    {s : decompGroup Γ A}
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ} (hu : v u.val = 1)
    (hs : localArtin Γ A w u = s) {y : Ω} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x : K} :
    v (u.val - algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) x) < 1 ↔
      A.valuation (s.val • y / y - algebraMap K Ω x) < 1 := by sorry

end IsPlaceOver

end

def IsTameGenerator [Algebra K Ω] {A : ClosurePlace} (γ : inertiaGroup Gal(Ω/K) A) : Prop :=
  ∀ n : ℕ, A.valuation n = 1 → ∃ (π : Kˣ) (y : Ω),
    IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n

namespace IsPlaceOver

open Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

lemma exists_tameGenerator :
    ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ, ∃ y : Ω,
      IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n := by sorry

noncomputable def tameGenerator : inertiaGroup Gal(Ω/K) A := h.exists_tameGenerator.choose

lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n := by sorry

lemma isTameGenerator_tameGenerator : IsTameGenerator h.tameGenerator := by sorry

lemma exists_eq_pow_and_apply_conj_eq_pow {γ : inertiaGroup Gal(Ω/K) A} (hγ : IsTameGenerator γ)
    {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :

    (∃ i : ℕ, f s = f γ ^ i) ∧

    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by sorry

lemma tame_inertia {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :

    (∃ i : ℕ, f s = f h.tameGenerator ^ i) ∧

    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by sorry

structure IsTameUnit (u : (LocField w)ˣ) : Prop where

  mem_unitGroup : u ∈ (LocInt w).unitGroup

  localArtin_eq : localArtin Gal(Ω/K) A w u =
    (⟨h.tameGenerator, h.tameGenerator.property.left⟩ : decompGroup Gal(Ω/K) A)

  mem_zpowers_residue (z : (ResField w)ˣ) :
    z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, mem_unitGroup⟩)

  valuation_eq_one : Valued.v u.val = 1

lemma exists_isTameUnit : ∃ u : (LocField w)ˣ, h.IsTameUnit u := by sorry

end IsPlaceOver

end New

end
