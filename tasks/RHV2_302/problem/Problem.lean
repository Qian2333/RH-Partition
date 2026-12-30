import Lib.Shimura.HeckeTower.Model

namespace New.Variety

open CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber Algebra TensorProduct specOver Over
  Module

variable {V : Type} [CommRing V] {A B : Over (Spec ⟨V⟩)} [AddObj A] [AddObj B]

lemma point_snd_eq_zero_of_section {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [Module.Finite K R] (c : R →ₐ[K] K) (ρ : R →ₐ[K] R[ε]) (hρ : ∀ r : R, (ρ r).fst = r) (f : R) :
    c (ρ f).snd = 0 := by sorry

lemma cartier (K : Type) [Field.{0} K] [IsAlgClosed K] [CharZero K] [Algebra V K] [FaithfulSMul V K]
    {S : Type} [CommRing S] [Algebra V S] [Module.Finite V S] [Flat V S] {ι : specOver V S ⟶ A}
    (hι_mono : Mono ι)
    (h_coset : ∀ {T : Over (Spec (CommRingCat.of V))} (x y z : T ⟶ specOver V S),
      ∃ w : T ⟶ specOver V S, w ≫ ι = x ≫ ι - y ≫ ι + z ≫ ι)
    {s : S} (hs : s ≠ 0) :
    ∃ o : S →ₐ[V] K, o s ≠ 0 := by sorry

lemma ker_factors_of_points [ValuativeArc V] [IsSeparated B.hom] (ψ : A ⟶ B) [IsAdditive ψ]
    [IsFinite ψ.left] [Flat ψ.left] {Y Z : Scheme} {j : Z ⟶ Y}
    [IsClosedImmersion (X := Z) (Y := Y) j]
    (r : A.left ⟶ Y) (hr : ∀ s : specOver V ℂ ⟶ A,
      IsOfFinAddOrder s → s ≫ ψ = 0 → ∃ l : (specOver V ℂ).left ⟶ Z, l ≫ j = s.left ≫ r)
    ⦃T : Over (Spec (CommRingCat.of V))⦄ (z : T ⟶ A) (hz : z ≫ ψ = 0) :
    ∃ l : T.left ⟶ Z, l ≫ j = z.left ≫ r := by sorry

end New.Variety

section GoodPrimeArithmetic

open Ideal CharP RingHom Pointwise

lemma New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker {E : Type} [Field E]
    [CMBase E] {D : PEL E} {k : Type*}
    [Field k] {ρ : NumberField.RingOfIntegers E →+* k} (h_good : D.IsGoodAt (ker ρ)) :

    Fact (ringChar k).Prime ∧

    (ker ρ ≠ ⊥ ∧
     ∃ c : NumberField.RingOfIntegers E,
       ρ c = 0 ∧ c ≠ 0 ∧ ∃ t : NumberField.RingOfIntegers E, t - 1 ∈ ker ρ ∧ t • ker ρ ≤ span {c}) ∧

    ∃ b : ℤ,
      ρ (D.β - b) = 0 ∧
      IsCoprime (D.β - b) (star D.β - b) ∧
      span {D.level} ⊔ ker ρ * span {↑(ringChar k), star D.β - b} = ⊤ := by sorry

end GoodPrimeArithmetic

namespace New.Variety

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField Over Category Submodule
  CommRingCat RingHom Finset TrivSqZeroExt DualNumber AddMonObj Module specOver
  Matrix

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {V : ValuationSubring ℂ} {k : Type} [Field k]
  {φ : V →+* k} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (Spec (CommRingCat.of k))}
  {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
  {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

variable (x C) in

noncomputable abbrev placeTorsion : Submodule (𝓞 E) (specOver k C ⟶ x.groupScheme) :=
  torsionBySet (𝓞 E) (specOver k C ⟶ x.groupScheme) (ker x.baseHom)

noncomputable def placeTorsionMap : placeTorsion x C →ₗ[𝓞 E] placeTorsion x C' where
  toFun := fun ⟨y, hy⟩ ↦ ⟨specOver.map G ≫ y, by simp_all [← ModuleObj.comp_smul]⟩
  map_add' := by simp [comp_add]
  map_smul' := by simp

@[simp]
lemma placeTorsionMap_comp {C'' : Type} [CommRing C''] [Algebra k C''] (ψ : C'' →ₐ[k] C)
    (y : placeTorsion x C'') :
    placeTorsionMap (G.comp ψ) y = placeTorsionMap G (placeTorsionMap ψ y) := by sorry

lemma ker_factors_of_torsionPoint {A : Over (Spec (.of V))} [IsAbelianScheme A]
    (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ] {Y : Over (Spec (.of V))} {W : Scheme} {j : W ⟶ Y.left}
    (r : y.groupScheme ⟶ Y) [IsClosedImmersion j]
    (hr : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 →
      ∃ l : Spec (.of V) ⟶ W, l ≫ j = (e.torsionPoint s ≫ r).left)
    ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ y.groupScheme) (hz : z ≫ ψ = 0) :
    ∃ l : T.left ⟶ W, l ≫ j = (z ≫ r).left := by sorry

structure IsLieLine {R : Type} [CommRing R] [Algebra R k] (x : ThetaObject X (Spec (.of R)))
    (ρ : 𝓞 E →+* k) (b : ℤ) (L : k →+ (specOver R k[ε] ⟶ x.groupScheme)) : Prop where

  apply_one_ne_zero : L 1 ≠ 0

  fstHom_comp (m : k) : specOver.map (fstHom R k k) ≫ L m = 0

  smul_apply (a : 𝓞 E) (m : k) : a • L m = L (ρ a * m)

  scale_comp (m : k) :
    specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars R) ≫ L 1 = L m

  exists_smul_eq (v : specOver R k[ε] ⟶ x.groupScheme)
    (hv : specOver.map (fstHom R k k) ≫ v = 0) : ∃ m : k, (star D.β - b) • v = L m

lemma exists_isLieLine {R : Type} [CommRing R] [IsLocalRing R] [Algebra R k]
    (x : ThetaObject X (Spec (.of R))) {ρ : 𝓞 E →+* k} (hρ : ρ = (algebraMap R k).comp x.baseHom)
    {b : ℤ} (hb : ρ (D.β - b) = 0) :
    ∃ L : k →+ (specOver R k[ε] ⟶ x.groupScheme), IsLieLine x ρ b L := by sorry

lemma IsLieLine.exists_detects_tangent {R : Type} [CommRing R] [Algebra R k]
    {x : ThetaObject X (Spec (.of R))} {ρ : 𝓞 E →+* k} {b : ℤ}
    {L : k →+ (specOver R k[ε] ⟶ x.groupScheme)} (hL : IsLieLine x ρ b L) {d : 𝓞 E} (hd : ρ d = 0)
    (h_coprime : IsCoprime d (star D.β - b)) {S : Type} [CommRing S] [Algebra R S]
    (ι : specOver R S ⟶ x.groupScheme) [Mono ι.left] (h_ker : d • ι = 0)
    (h_lift : ∀ ⦃W : Over (Spec (.of R))⦄ (w : W ⟶ x.groupScheme), d • w = 0 →
      ∃ u : W ⟶ specOver R S, u ≫ ι = w)
    (o : S →ₐ[R] k) :
    ∃ T : S, ∀ v : S →ₐ[R] k[ε],
      (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0 := by sorry

lemma exists_detecting_tangent_vectors {R S : Type} [CommRing R] [IsLocalRing R] [Algebra R k]
    [CommRing S] [Algebra R S] (y : ThetaObject X (Spec (.of R))) {ρ : 𝓞 E →+* k}
    (hρ : ρ = (algebraMap R k).comp y.baseHom) {b : ℤ} (hb : ρ (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) {M : ℕ} {ι : specOver R S ⟶ y.groupScheme}
    [IsClosedImmersion ι.left] (ι_ker : ι ≫ ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) = 0)
    (ι_lift : ∀ ⦃W : Over (Spec (.of R))⦄ (w : W ⟶ y.groupScheme),
      w ≫ ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) = 0 → ∃ u : W ⟶ specOver R S, u ≫ ι = w)
    (o : S →ₐ[R] k) :
    ∃ T : S, ∀ v : S →ₐ[R] k[ε],
      (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0 := by sorry

def VanishesAlong {R B B' : Type} [CommRing R] [CommRing B] [CommRing B']
    {A : Over (Spec (.of R))} [AddObj A] {s : Spec (.of B) ⟶ Spec (.of R)} (p : Over.mk s ⟶ A)
    (G : B →+* B') : Prop :=
  (homMk (specMap G) : Over.mk (specMap G ≫ s) ⟶ Over.mk s) ≫ p = 0

lemma vanishesAlong_iff {R B B' : Type} [CommRing R] [CommRing B] [CommRing B']
    {A : Over (Spec (.of R))} [AddObj A] {s : Spec (.of B) ⟶ Spec (.of R)}
    {s' : Spec (.of B') ⟶ Spec (.of R)} {p : Over.mk s ⟶ A} {G : B →+* B'}
    (a : Over.mk s' ⟶ Over.mk s) (ha : a.left = specMap G) :
    VanishesAlong p G ↔ a ≫ p = 0 := by sorry

noncomputable def sectionCount {J : Type} (c : J → AdelicTorsion E D.Index)
    {T : Over (Spec (.of V))} (p : T ⟶ y.groupScheme) : ℕ :=
  Nat.card {i : J // toUnit T ≫ e.torsionPoint (c i) = p}

structure IsLocalEquation {J : Type} (c : J → AdelicTorsion E D.Index) {B : Type} [CommRing B]
    {s : Spec (.of B) ⟶ Spec (.of V)} (z : Over.mk s ⟶ y.groupScheme) (f : B) : Prop where

  map_eq_zero {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ]
    {υ : 𝓞 E} {u : Over.mk s ⟶ y.groupScheme} (hu : υ • u = z)
    (hυ : ∀ t : AdelicTorsion E D.Index, e.torsionPoint t ≫ ψ = 0 → υ • t ∈ Set.range c)
    {B' : Type} [CommRing B'] {G : B →+* B'} (hG : VanishesAlong (u ≫ ψ) G) : G f = 0

  vanishesAlong {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
    [IsIsogeny ψ] (hψ : ∀ i : J, e.torsionPoint (c i) ≫ ψ = 0) {B' : Type} [CommRing B']
    {G : B →+* B'} (hG : G f = 0) : VanishesAlong (z ≫ ψ) G

lemma pow_card_dvd_of_sections {O S B J : Type*} [CommRing O] [IsDomain O] [CommRing S]
    [Algebra O S] [Algebra.FiniteType O S] [Algebra O k] [CommRing B] {o : S →ₐ[O] k} {T : S}
    (hT : ∀ v : S →ₐ[O] k[ε], (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0)
    {θ : J → S →ₐ[O] O} (hθ : θ.Injective) (hθo : ∀ (j : J) (a : S), algebraMap O k (θ j a) = o a)
    {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, g ∣ χ (algebraMap O S (θ j T) - T)) (s : Finset J) (a : S)
    (ha : ∀ j ∈ s, θ j a = 0) :
    g ^ #s ∣ χ a := by sorry

lemma exists_dvd_pow_card_of_sections {O S B J : Type*} [CommRing O] [CommRing S]
    [Algebra O S] [Algebra O k] [CommRing B] [Finite J] {o : S →ₐ[O] k} {T : S}
    (θ : J → S →ₐ[O] O) {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, (∀ a : S, algebraMap O k (θ j a) = o a) →
      χ (algebraMap O S (θ j T) - T) ∣ g) :
    ∃ F : S, (∀ j : J, θ j F = 0) ∧
      χ F ∣ g ^ Nat.card {j : J // ∀ a : S, algebraMap O k (θ j a) = o a} := by sorry

private lemma map_eq_zero_of_vanishesAlong_of_sections {J : Type} {κ : J → AdelicTorsion E D.Index}
    {S : CommAlgCat V} {ι : specOver V S ⟶ y.groupScheme} [IsClosedImmersion ι.left]
    {θ : J → S →ₐ[V] V}
    (hθ : ∀ i : J, Spec.map (ofHom (θ i)) ≫ ι.left = (e.torsionPoint (κ i)).left)
    {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ] {υ : 𝓞 E}
    (h_sec : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range κ)
    {B : Type} [CommRing B] {s : Spec (.of B) ⟶ Spec (.of V)} {u : Over.mk s ⟶ y.groupScheme}
    {z' : Over.mk s ⟶ specOver V S} {γ : of S ⟶ of B} (hz' : z'.left = Spec.map γ)
    (hu : υ • u = z' ≫ ι) {B' : Type} [CommRing B'] {G : B →+* B'}
    (h_zero : VanishesAlong (u ≫ ψ) G) {F : S} (hF_zero : ∀ i : J, θ i F = 0) :
    G (γ.hom F) = 0 := by sorry

private lemma exists_spec_map_comp_eq_torsionPoint_of_smul_eq_zero {S : CommAlgCat V}
    {ι : specOver V S ⟶ y.groupScheme} {d : 𝓞 E}
    (ι_lift : ∀ ⦃W : Over (Spec (.of V))⦄ (w : W ⟶ y.groupScheme),
      w ≫ (d • 𝟙 y.groupScheme) = 0 → ∃ u : W ⟶ specOver V S, u ≫ ι = w)
    {s : AdelicTorsion E D.Index} (hs : d • s = 0) :
    ∃ θ : S →ₐ[V] V, Spec.map (ofHom θ) ≫ ι.left = (e.torsionPoint s).left := by sorry

private lemma vanishesAlong_of_map_pow_card_eq_zero [Algebra V k] {J : Type} [Finite J]
    {κ : J → AdelicTorsion E D.Index} {S : CommAlgCat V} [Module.Finite V S]
    {ι : specOver V S ⟶ y.groupScheme} [IsClosedImmersion ι.left] {θ : J → S →ₐ[V] V}
    (hθ : ∀ i : J, Spec.map (ofHom (θ i)) ≫ ι.left = (e.torsionPoint (κ i)).left)
    (θ_inj : θ.Injective) {o : S →ₐ[V] k} {T : S}
    (hT : ∀ v : S →ₐ[V] k[ε], (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0)
    {B : Type} [CommRing B] {s : Spec (.of B) ⟶ Spec (.of V)} {z' : Over.mk s ⟶ specOver V S}
    {γ : of S ⟶ of B} (hz' : z'.left = Spec.map γ)
    (γ_unit : ∀ a : S, o a ≠ 0 → IsUnit (γ.hom a)) {t : B}
    (γ_t : ∀ i : J, (∀ a : S, algebraMap V k (θ i a) = o a) →
      γ.hom (algebraMap V S (θ i T) - T) = t)
    {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
    (h_ker : ∀ i : J, e.torsionPoint (κ i) ≫ ψ = 0) {B' : Type} [CommRing B'] {G : B →+* B'}
    (h_pow : G (t ^ Nat.card {i : J // ∀ a : S, algebraMap V k (θ i a) = o a}) = 0) :
    VanishesAlong ((z' ≫ ι) ≫ ψ) G := by sorry

lemma exists_isLocalEquation_pow_sectionCount (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) {b : ℤ} (hb : x.baseHom (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (M : ℕ) {B : Type} [CommRing B]
    [IsLocalRing B] [Algebra k B] (z : (Over.map (specMap φ)).obj (specOver k B) ⟶ y.groupScheme)
    (hz : (D.β - b) ^ M • z = 0) (π : B →ₐ[k] k) :
    ∃ t : B, π t = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index), c.Injective →
      (∀ i : J, c i ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)) →
      IsLocalEquation e c z
        (t ^ sectionCount e c ((Over.map (specMap φ)).map (specOver.map π) ≫ z)) := by sorry

private noncomputable def torsionReduction (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) :
    torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom) →+ placeTorsion x k :=
  .mk' (fun s ↦ ⟨ho.isGroupBaseChange.pointEquiv.symm
      (toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s), by
    refine (mem_torsionBySet_iff _ _).2 fun a ↦ ?_
    simp [← ModuleObj.comp_smul, (mem_torsionBySet_iff _ _).1 s.property a, ← map_smul]⟩)
    (by simp [comp_add])

private lemma torsionReduction_eq_iff (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y)
    (s : torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)) (w : placeTorsion x k) :
    torsionReduction e ho s = w ↔
      toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s =
        ho.isGroupBaseChange.pointEquiv w.val := by sorry

open Pointwise in

private lemma smul_mem_torsionBySet_of_comp_smul_eq_zero (e : y.FullLevelStructure) {c t : 𝓞 E}
    (h_dvd : t • ker x.baseHom ≤ Ideal.span {c}) {s : AdelicTorsion E D.Index}
    (hs : e.torsionPoint s ≫ (c • 𝟙 y.groupScheme) = 0) :
    t • s ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom) := by sorry

open Pointwise in

lemma exists_param_pow_card_eq_zero (hw : D.IsGoodAt (ker x.baseHom))
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) :
    let T : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
      torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)
    ∃ ν : T →+ placeTorsion x k,
      (∃ s ∈ T, s ≠ 0 ∧
        toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s = 0) ∧
      ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
        (π : B →ₐ[k] k), ∃ t : B,
        π t = 0 ∧
        t ^ Nat.card {s : T // ν s = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0) := by sorry

end New.Variety
