import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.ThetaNormality.RiemannRelation
import Lib.Shimura.Uniformisation.TorusModel

section LinearSystemExtension

open AlgebraicGeometry New PointFn LineBundle Finset CategoryTheory

def New.Variety.ThetaNull.IsLocalCombination {Z : Scheme} {J X : Type} (Q : Type*) [Fintype Q]
    (ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)) (w m : X → J → ℂ) : Prop :=
  ∀ (j : J) (s : Z), ∃ U : Z.Opens, s ∈ U ∧ ∃ (e : Q → J) (c : PointFn Z), IsRegularOn c U ∧
    ∀ a : X, LandsIn (ξ a) U → c (CommRingCat.of ℂ) (ξ a) * ∑ q : Q, m a (e q) = w a j

lemma New.Variety.ThetaNull.exists_isLinearSystem {Z : Scheme} {J X : Type} {Q : Type*}
    [Fintype J] [Fintype Q] {M : LineBundle Z J} {ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)}
    {m w : X → J → ℂ} (hξ : IsSeparatingFamily ξ) (hM : M.IsLinearSystem)
    (hm : ∀ a : X, M.IsHomogeneousCoords (ξ a) (m a))
    (h_wm : IsLocalCombination Q ξ w m) (h_mw : IsLocalCombination Q ξ m w) :
    ∃ N : LineBundle Z J,
      N.IsLinearSystem ∧ (∀ a : X, N.IsHomogeneousCoords (ξ a) (w a)) ∧
        N.picClass = M.picClass := by sorry

end LinearSystemExtension

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap
  Category Over Spec IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

omit [Finite ι] in

lemma LineBundle.IsHomogeneousCoords.pi {K : Type} {X : Scheme} {t : Spec (CommRingCat.of ℂ) ⟶ X}
    {V : Sort*} [Fintype K] {M : K → LineBundle X ι} {θ : ι → V → ℂ} {w : K → V}
    (h : ∀ l : K, (M l).IsHomogeneousCoords t fun k : ι ↦ θ k (w l)) :
    (LineBundle.pi M).IsHomogeneousCoords t fun μ : K → ι ↦ ∏ l : K, θ (μ l) (w l) := by sorry

open HasRingHomProperty MorphismProperty Hom in
omit [IsReduced S] in

lemma smooth_of_allSpecializeTo_isReduced {A : Over S} [AddObj A] [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ AlgebraicGeometry.IsReduced (Limits.pullback A.hom t)) :
    Smooth A.hom := by sorry

lemma exists_isAbelianScheme (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i)) {O : Type}
    [CommRing O] {A : Over S} {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_sep : ∀ i : κ, IsSeparatingFamily fun v : V ↦ (lift (e i v) (𝟙 (Over.mk (η i)))).left)
    (h_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left) [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t))
    {f : O → (A ⟶ A)} {F : κ → O →+* V →L[ℂ] V}
    (hf : ∀ (d : O) (i : κ) (z : V), e i z ≫ f d = e i (F i d z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over S) ⟶ A)
    (hm : ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ m)
    (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    ∃ (_ : IsAbelianScheme A) (_ : ModuleObj O A) (ε : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)),
      (e = fun (i : κ) (z : V) ↦ ε i z) ∧ ∀ (c : O) (i : κ) (z : V), c • e i z = e i (F i c z) := by sorry

section LevelCoordinates

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

def Variety.ThetaNull.IsNonvanishingIndex {S : Scheme}
    (c : D.levelTorsion → LineBundle S D.dualTorsion) (t : S) (a : D.dualTorsion) : Prop :=
  ∀ l k : D.dualTorsion, l + k = a → t ∈ (c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k

def ThetaFamily.IsModelledOn {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 E))}
    (X : ThetaFamily D S τ) (t : Spec (CommRingCat.of ℂ) ⟶ S) {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) : Prop :=
  ∃ m : TorusModel (X := X) t x.toPeriodMap, m.θ = fun z k ↦ x.thetaCoord k z

section Torus

variable {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)

lemma ThetaTori.ThetaTorus.isCutOutAt_range_thetaCoord {S : Scheme}
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hx : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords t fun k : D.dualTorsion ↦ x.thetaCoord k (x.torsionLift ω)) :
    IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) c t
      (Set.range fun (z : V) (k : D.dualTorsion) ↦ x.thetaCoord k z) := by sorry

lemma ThetaTori.ThetaTorus.thetaCoord_add_torsionLift (l k : D.dualTorsion) (z : V) :
    x.thetaCoord k (z + x.torsionLift l) =
      (x.automorphyForm (x.torsionLift l) z + x.automorphyForm (x.torsionLift l) (x.torsionLift l) /
        2).exp *
        (x.multiplier (x.torsionLift l) * x.bicharacter
          (torsionLift_mem_latticeOver x.toPeriodMap l) k *
          x.thetaCoord (l + k) z) := by sorry

lemma ThetaTori.ThetaTorus.sum_bicharacter_sq_eq_zero
    [Fintype (D.lagrangian.addSubgroupOf D.dualTorsion)] {s : D.dualTorsion}
    (hs : s ∉ D.lagrangian.addSubgroupOf D.dualTorsion) :
    ∑ l : D.lagrangian.addSubgroupOf D.dualTorsion,
      x.bicharacter (torsionLift_mem_latticeOver x.toPeriodMap s) l ^ 2 =
      0 := by sorry

lemma ThetaTori.ThetaTorus.exists_eigenline (b : ℤ) {ρ : 𝓞 E →+* ℂ}
    (hρ : ∀ d : 𝓞 E, ρ d = Φ v₀ d.val) :
    ∃ Y : V, Y ≠ 0 ∧ (∀ d : 𝓞 E, x.intAction d Y = ρ d • Y) ∧
      ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w : V, x.intAction (star D.β - b) w - ρ (D.β - b) • w = ξ w • Y := by sorry

lemma ThetaTori.ThetaTorus.map_eq_zero_of_mem_periodLattice {S : Scheme}
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {A : Over S} [AddObj A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : V →+ (Over.mk t ⟶ A)}
    (he_coords : ∀ z : V, N.IsHomogeneousCoords (e z).left fun k : D.dualTorsion ↦ x.thetaCoord k z)
    {l : V} (hl : l ∈ x.periodLattice) : e l = 0 := by sorry

end Torus

lemma isRiemannTuple_paddingTuple {a : Fin (D.paddedNorm - 3) → 𝓞 E} {d : 𝓞 E}
    (ha : star d * d + 3 + ∑ l : Fin (D.paddedNorm - 3), star (a l) * a l = D.paddedNorm) :
    IsRiemannTuple (paddingTuple a d) D := by sorry

lemma isRiemannTuple_paddingTuple_one_zero :
    IsRiemannTuple (paddingTuple (1 : Fin (D.paddedNorm - 3) → 𝓞 E) 0) D := by sorry

lemma PEL.hasClassLaws_of_riemann_relation {S : Scheme} {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {c : Pic A.left}
    (h_riemann : ∀ (a : Fin (D.paddedNorm - 3) → 𝓞 E) (d : 𝓞 E),
      star d * d + 3 + ∑ l : Fin (D.paddedNorm - 3),
        star (a l) * a l = D.paddedNorm → ∀ (T : Over S) (y z : T ⟶ A),
        c.atPoint (d • y + z) + c.atPoint (y - star d • z) +
          ∑ l : Fin (D.paddedNorm - 3), c.atPoint (a l • y) +
            c.atPoint (0 : T ⟶ A) =
          c.atPoint z + c.atPoint (-(star d • z)) + c.atPoint y + (D.paddedNorm - 3) • c.atPoint
            y) :
    D.HasClassLaws c := by sorry

variable {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat}
  {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
  {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} {c : D.levelTorsion → LineBundle S D.dualTorsion}

lemma Variety.exists_isRegularOn_bicharacter
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S) :
    ∃ (W : S.Opens) (r : D.dualTorsion → D.dualTorsion → PointFn S), LandsIn t W ∧
      (∀ l m : D.dualTorsion, IsRegularOn (r l m) W) ∧
      ∀ (l m : D.dualTorsion) (i : κ), LandsIn (η i) W →
        r l m (CommRingCat.of ℂ) (η i) =
          (x i).bicharacter (torsionLift_mem_latticeOver (x i).toPeriodMap l) m := by sorry

variable {V κ : Type} [FinComplexSpace V] {E : Type} [Field E] [CMBase E] {D : PEL E} {S : Scheme}
  {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat} {g : κ → GL D.Index (𝔸f E)}
  {ℓ : κ → Matrix D.Index D.Index ℂ} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
  {c : D.levelTorsion → LineBundle S D.dualTorsion}

lemma Variety.exists_isRegularOn_riemann_coefficient
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {K : Type} [Fintype K] {p q : Bool ⊕ K → 𝓞 E × 𝓞 E} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card D.dualTorsion : R)) (hp : IsRiemannTuple p D) (hq : IsRiemannTuple q D)
    (hq_inl : ∀ l : Bool, q (Sum.inl l) = (1, 0)) (μ : (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion)
      (t : S) :
    ∃ U : S.Opens, t ∈ U ∧ ∃ (μ' : D.dualTorsion → (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion)
      (r : PointFn S),
      IsRegularOn r U ∧ ∀ (i : κ) (y z : V), LandsIn (η i) U →
        r (CommRingCat.of ℂ) (η i) * ∑ s : D.dualTorsion,
          (x i).thetaProduct (doubledCoeffs q p) (μ' s) y z =
          (x i).thetaProduct (doubledCoeffs p q) μ y z := by sorry

lemma Variety.exists_maps_of_riemann_relation
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {K : Type} [Fintype K] {p q : Bool ⊕ K → 𝓞 E × 𝓞 E} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card D.dualTorsion : R)) (hp : IsRiemannTuple p D) (hq : IsRiemannTuple q D)
    (hp_inl : ∀ l : Bool, p (Sum.inl l) = (1, 0)) (hq_inl : ∀ l : Bool, q (Sum.inl l) = (1, 0))
    {A : Over S} {N : LineBundle A.left D.dualTorsion} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    (ψ : (Bool ⊕ K) ⊕ Bool ⊕ K → (A ⊗ A ⟶ A))
    (hψ : ∀ (l : (Bool ⊕ K) ⊕ Bool ⊕ K) (i : κ) (y z : V), lift (e i z) (e i y) ≫ ψ l =
      e i ((x i).intAction (doubledCoeffs q p l).1 z + (x i).intAction (doubledCoeffs q p l).2 y)) :
    ∃ G : (Bool ⊕ K) ⊕ Bool ⊕ K → (A ⊗ A ⟶ A),
      (∀ (l : (Bool ⊕ K) ⊕ Bool ⊕ K) (i : κ) (y z : V), lift (e i z) (e i y) ≫ G l =
        e i ((x i).intAction (doubledCoeffs p q l).1 z +
          (x i).intAction (doubledCoeffs p q l).2 y)) ∧
      (pi fun l : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ N.pull (G l).left).picClass =
        (pi fun l : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ N.pull (ψ l).left).picClass := by sorry

lemma paddingTuple_inl (a : Fin (D.paddedNorm - 3) → 𝓞 E) (d : 𝓞 E) (l : Bool) :
    paddingTuple a d (Sum.inl l) = (1, 0) := by sorry

lemma Variety.exists_add_and_intAction
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R)) {A : Over S}
      {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {o : 𝟙_ (Over S) ⟶ A} (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    (∃ add : A ⊗ A ⟶ A, ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ add) ∧
      ∀ d : 𝓞 E, ∃ f : A ⟶ A, ∀ (i : κ) (z : V), e i z ≫ f = e i ((x i).intAction d z) := by sorry

lemma Variety.hasClassLaws_picClass
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R)) {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z)) :
    D.HasClassLaws N.picClass := by sorry

lemma Variety.exists_isThetaStructure
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left)
    {σ : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S)
    {T : Over (Spec (CommRingCat.of B))} [AddObj T] [ModuleObj (𝓞 E) T]
    {q : (Over.map t).obj T ⟶ A} (hq : IsGroupBaseChange t (B := T) q) :
    ∃ C : D.dualTorsion → AddChar D.dualTorsion B,
      IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (.comp (hq.pullSection ∘ₗ σ) (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      (hN.isLinearSystem.pull q.left) C := by sorry

lemma Variety.exists_linearMap_coe_eq_of_comp_eq_torsionLift {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] [IsSeparated A.hom]
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    (he_lattice : ∀ (i : κ) (l : V), l ∈ (x i).periodLattice → e i l = 0)
    {σ : D.levelTorsion → (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l)) :
    ∃ ς : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A), ⇑ς = σ := by sorry

noncomputable def Variety.fibrePointMap {E : Type} [Field E] [CMBase E] {S : Scheme}
    (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A] (η : Spec (CommRingCat.of ℂ) ⟶ S) :
    (Over.mk η ⟶ A) →ₗ[𝓞 E] (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Over.pullback η).obj A) :=
  ((isGroupBaseChange_counit (O := 𝓞 E) (A := A) η).pointEquiv (T := 𝟙_ _)).symm.toLinearMap

lemma Variety.fibrePointMap_left {E : Type} [Field E] [CMBase E] {S : Scheme}
    {η : Spec (CommRingCat.of ℂ) ⟶ S} (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A]
    (u : Over.mk η ⟶ A) :
    (fibrePointMap (E := E) A η u).left = (lift u (𝟙 (Over.mk η))).left := by sorry

lemma Variety.exists_uniformisation_pullback_of_isSeparatingFamily {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : Spec (CommRingCat.of ℂ) ⟶ S} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    {A : Over S} [IsAbelianScheme A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) (h_par : N.picClass.ParallelogramLaw) {e : V →+ (Over.mk η ⟶ A)}
    (he_coords : ∀ z : V, N.IsHomogeneousCoords (e z).left fun k : D.dualTorsion ↦ x.thetaCoord k z)
    (he_fibre : IsSeparatingFamily fun z : V ↦ (lift (e z) (𝟙 (Over.mk η))).left)
    (he_lattice : ∀ l : V, l ∈ x.periodLattice → e l = 0)
    (d : ℕ) (h_smooth : SmoothOfRelativeDimension d ((Over.pullback η).obj A).hom) :
    ∃ u : Uniformisation ((Over.pullback η).obj A) V,
      HasThetaCoords u.lattice (atGeneric u.expMap) (N.pull ((mapPullbackAdj η).counit.app A).left)
        x.automorphyForm x.multiplier (flip x.thetaCoord) ∧
      u.expMap = .comp (fibrePointMap (E := E) A η) e ∧ u.lattice = x.periodLattice ∧
      d = abelianDim E D.Index := by sorry

end LevelCoordinates

omit [IsLocallyNoetherian S] in

lemma Variety.exists_isLieChart_hasSignature (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R} {φ : 𝓞 E →+* R}
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} (hβ : IsUnit (φ (star D.β - D.β)))
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    (h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom)
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    {u : ∀ i : κ, Uniformisation ((Over.pullback (η i)).obj A) V}
    (hu_e : ∀ i : κ, (u i).expMap = .comp (fibrePointMap (E := E) A (η i)) (e i))
    (b : ℤ) {B : CommRingCat} (s : Spec B ⟶ S) [IsLocalRing B] :
    ∃ (U : A.left.Opens) (z : Fin (abelianDim E D.Index) → Γ(A.left, U))
      (m : 𝓞 E → Matrix (Fin (abelianDim E D.Index)) (Fin (abelianDim E D.Index)) B),
      IsLieChart A (ι := Fin (abelianDim E D.Index)) s U z m ∧
      HasSignature (preimage (s ≫ π ≫ specMap φ)).hom (star D.β - b) (D.β - b) m := by sorry

unseal ThetaObject.groupScheme ThetaObject.toFamily in

theorem Variety.exists_thetaFamily_of_points (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R}
    {φ : 𝓞 E →+* R} (hφ : Mono (specMap φ))
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {c : D.levelTorsion → LineBundle S D.dualTorsion} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem) [Fintype D.levelTorsion]
    (hπ : (LineBundle.pi c).IsProjEmbedding π)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (hβ : IsUnit (φ (star D.β - D.β))) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (h_closed : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) ↦
      ∃ Z : Set (D.dualTorsion → k), IsCutOutAt D.paddedNorm D.exponentBound
        (thetaRanks D.dualTorsion D.paddedNorm) c t Z)
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a)) :
    ∃ X : ThetaFamily D S (π ≫ specMap φ), ∀ i : κ, X.IsModelledOn (η i) (x i) := by sorry

end New
