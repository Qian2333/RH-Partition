import Lib.Cohomology.ProperBaseChange.PlaceSpace
import Lib.General.Geometry.EtaleCharts
import Lib.Shimura.AbelianScheme.Basic

section SpecOver

open CategoryTheory AlgebraicGeometry CommRingCat Over OverMorphism

namespace New.specOver

variable {R C D E : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing E] [Algebra R C]
  [Algebra R D] [Algebra R E] (φ : C →ₐ[R] D) (ψ : D →ₐ[R] E)

noncomputable def map : specOver R D ⟶ specOver R C :=
  homMk (Spec.map (ofHom φ)) (by simp [← Spec.map_comp, ← ofHom_comp])

@[reassoc]
lemma map_comp : map ψ ≫ map φ = map (ψ.comp φ) := by sorry

@[simp]
lemma map_id : map (AlgHom.id R C) = 𝟙 (specOver R C) := by sorry

lemma map_bijective : (map : (C →ₐ[R] D) → (specOver R D ⟶ specOver R C)).Bijective := by sorry

end New.specOver

end SpecOver

section FactorisationIdeal

open CategoryTheory AlgebraicGeometry Ideal.Quotient Limits.pullback CommRingCat Spec RingHom

namespace New.Variety

lemma le_ker_iff_factors {S B : Type} [CommRing S] [CommRing B] {I : Ideal S} {γ : S →+* B} :
    I ≤ ker γ ↔ ∃ l : Spec (of B) ⟶ Spec (of (S ⧸ I)),
      l ≫ specMap (Ideal.Quotient.mk I) = specMap γ := by sorry

lemma exists_ideal_le_ker_iff_factors {S : Type} [CommRing S] {X Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] (a : Spec (of S) ⟶ X) :
    ∃ I : Ideal S,

      (LocallyOfFinitePresentation i → I.FG) ∧

      ∀ ⦃B : Type⦄ [CommRing B] (γ : S →+* B),
        I ≤ ker γ ↔ ∃ l : Spec (of B) ⟶ Z, l ≫ i = Spec.map (ofHom γ) ≫ a := by sorry

end New.Variety

end FactorisationIdeal

section ProperSchemes

open CategoryTheory Limits AlgebraicGeometry CommRingCat Scheme Spec terminal Ideal TopologicalSpace
  PrimeSpectrum Set Cofan.IsColimit IsOpenImmersion Fintype prod

variable {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R)

lemma New.Variety.exists_locallyOfFiniteType_forall_factors [IsProper s] :
    ∃ (T : CommRingCat) (a : Spec T ⟶ X),
      LocallyOfFiniteType a ∧
      ∀ O : CommRingCat,
        IsComparableRing (id : O → O) →
          ∀ z : Spec O ⟶ X, ∃ u : T ⟶ O, Spec.map u ≫ a = z := by sorry

lemma New.Variety.isProperOver_pointsToBase [IsProper s] : IsProperOver (pointsToBase s) := by sorry

end ProperSchemes

section ProperAtlas

open CategoryTheory AlgebraicGeometry Limits PrimeSpectrum Spec pullback Over Category RingHom
  CommAlgCat HasRingHomProperty ULift

namespace New.Variety

variable {k : Type} [CommRing k] {R : CommRingCat} [Algebra R k] {W : Over (Spec R)}

lemma exists_ideal_preimage_eq_top_iff {A : Type} [CommRing A] (V : (Spec (.of A)).Opens) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      specMap φ ⁻¹ᵁ V = ⊤ ↔ I.map φ = ⊤ := by sorry

lemma isOpenSubfunctor_of_landsIn {Z : Scheme}
    (t : ∀ {A : CommAlg k}, PointsIn (R := R) W A → (Spec ⟨A⟩ ⟶ Z))
    (ht : ∀ (A B : CommAlg k) (φ : A ⟶ B) (x : PointsIn W A),
      t (PointsIn.map φ x) = specMap φ.hom ≫ t x)
    {V : Z.Opens} (U : Subfunctor (algPointsOf k R W))
    (hU : ∀ (A : CommAlg k) (x : PointsIn W A), x ∈ U A ↔ LandsIn (t x) V) :
    IsOpenSubfunctor U := by sorry

lemma left_comp_hom {A : CommAlg k} (x : PointsIn W A) :
    x.down.left ≫ W.hom = specMap (algebraMap k A) ≫ specMap (algebraMap R k) := by sorry

lemma PointsIn.eq_of_left_eq {A : CommAlg k} {x y : PointsIn W A}
    (h_left : x.down.left = y.down.left) : x = y := by sorry

lemma PointsIn.map_left {A B : CommAlg k} (φ : A ⟶ B) (x : PointsIn W A) :
    (x.map φ).down.left = specMap φ.hom ≫ x.down.left := by sorry

lemma exists_hom_specMap_eq {A B : CommAlg k} (u : CommRingCat.of A ⟶ CommRingCat.of B)
    (hu : Spec.map u ≫ specMap (algebraMap k A) = specMap (algebraMap k B)) :
    ∃ φ : A ⟶ B, specMap (φ.hom : A →+* B) = Spec.map u := by sorry

instance isSeparatedFunctor_algPointsOf [IsProper W.hom] :
    IsSeparatedFunctor (algPointsOf k R W) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.PointsOfProperSchemes.3100005082._hygCtx._hyg.3", "R", "inst._@.Lib.General.Geometry.PointsOfProperSchemes.3100005082._hygCtx._hyg.7", "W", "inst._@.Lib.General.Geometry.PointsOfProperSchemes.3100005082._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section SmoothAtlas

lemma exists_etale_coordinates_of_smooth (d : ℕ) {Y : Scheme} (f : Y ⟶ Spec (.of k))
    [hf : SmoothOfRelativeDimension d f] (z : Y) :
    ∃ (A : CommAlg k) (j : Spec (.of A) ⟶ Y) (_ : IsOpenImmersion j) (coord : Fin d → A),
      z ∈ j.opensRange ∧
      j ≫ f = specMap (algebraMap k A) ∧
      (MvPolynomial.aeval (R := k) coord).toRingHom.Etale := by sorry

lemma exists_etaleChart_of_smooth (d : ℕ)
    [hW : SmoothOfRelativeDimension d (snd W.hom (specMap (algebraMap R k)))]
    (t : ∀ {A : CommAlg k}, PointsIn (R := R) W A →
      (Spec (.of A) ⟶ Limits.pullback W.hom (specMap (algebraMap R k))))
    (t_fst : ∀ {A : CommAlg k} (x : PointsIn W A),
      t x ≫ fst W.hom (specMap (algebraMap R k)) = x.down.left)
    (t_snd : ∀ {A : CommAlg k} (x : PointsIn W A),
      t x ≫ snd W.hom (specMap (algebraMap R k)) = specMap (algebraMap k A))
    (t_map : ∀ (A B : CommAlg k) (φ : A ⟶ B) (x : PointsIn W A),
      t (x.map φ) = specMap φ.hom ≫ t x)
    (z : (Limits.pullback W.hom (specMap (algebraMap R k)) : Scheme)) :
    ∃ V : (Limits.pullback W.hom (specMap (algebraMap R k))).Opens, z ∈ V ∧
      ∃ a : EtaleChart d (algPointsOf k R W),
        ∀ (A : CommAlg k) (x : PointsIn W A), x ∈ a.locus.obj A ↔ LandsIn (t x) V := by sorry

lemma hasAtlas_algPointsOf (d : ℕ) [IsProper W.hom]
    [hW : SmoothOfRelativeDimension d (snd W.hom (specMap (algebraMap R k)))] :
    HasAtlas d (algPointsOf k R W) := by sorry

end SmoothAtlas

lemma isAffinelyCovered_algPointsOf {C : Type 1} [Category C] {ι : C ⥤ CommAlg k}
    (h_comparable : ∀ c : C, IsComparableRing (id : ι c → ι c)) (W : Over (Spec R))
    [IsProper W.hom] : IsAffinelyCovered ι (algPointsOf k R W) := by sorry

end New.Variety

end ProperAtlas

section RelationDescent

open CategoryTheory GrothendieckTopology Sheaf Precoverage CartesianMonoidalCategory AddGrpObj

lemma New.Variety.exists_hom_of_rel {S : AlgebraicGeometry.Scheme} {A B W : Over S} [AddObj A]
    [AddObj B] [AddObj W] (f : W ⟶ B) [IsAdditive f] (R : ∀ {T : Over S}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T),
      R x y → R (T := T') (a ≫ x) (a ≫ y))
    (h_sub : ∀ {T : Over S} {x : T ⟶ W} {y : T ⟶ A} {x' : T ⟶ W} {y' : T ⟶ A},
      R x y → R x' y' → R (x - x') (y - y'))
    (h_ker : ∀ {T : Over S} (x : T ⟶ W), R x 0 → x ≫ f = 0) (P : Presieve A.left)
    (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left)
    (h_total : ∀ (Z : AlgebraicGeometry.Scheme) (g : Z ⟶ A.left),
      @P Z g → ∃ x : Over.mk (g ≫ A.hom) ⟶ W, R x ((Over.mk (g ≫ A.hom)).homMk g)) :
    ∃ F : A ⟶ B, IsAdditive F ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by sorry

end RelationDescent
