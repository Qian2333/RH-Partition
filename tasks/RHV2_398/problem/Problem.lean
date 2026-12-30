import Lib.Cohomology.ProjectiveLine.TiltedLineFormula
import Lib.PadicComparison.Duality.LineIntegration

noncomputable section

namespace New.Variety

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Finset IsLocalRing CommAlgCat TotalH
  projLine Ideal Subfunctor relFreeAb
open Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ : Type 1} [Category Γ] {ℓ d : ℕ} {A B R T : Type} [CommRing A]
  {g : Γ ⥤ TestOver A} [CommRing B] [CommRing R] {E Y : TestOver A ⥤ Type 1}
  {U V : Subfunctor Y} [CommRing T] [Algebra A T] (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

def multihomogeneousIdeal (Φ : MvPolynomial (Fin d) A) (J : Ideal A) (φ : A →+* B)
    (r : Fin d → B × B) : Ideal B :=
  span
      {(∑ m ∈ Φ.support,
          φ (Φ.coeff m) * ∏ i : Fin d, (r i).1 ^ m i * (r i).2 ^ (Φ.degreeOf i - m i)) *
        ∏ i : Fin d, (r i).2} ⊔
    Ideal.map φ J

lemma map_multihomogeneousIdeal (Φ : MvPolynomial (Fin d) A) {J : Ideal A} {φ : A →+* B}
    (f : B →+* R) {r : Fin d → B × B} {r' : Fin d → R × R} {l : Fin d → Rˣ}
    (h_row : ∀ i : Fin d, (r i).map f f = (l i : R) • r' i) :
    (multihomogeneousIdeal Φ J φ r).map f = multihomogeneousIdeal Φ J (f.comp φ) r' := by sorry

abbrev testSpec (A T : Type) [CommRing A] [CommRing T] [Algebra A T] :
    (ObjectProperty.FullSubcategory fun (x : CommAlg A) ↦ IsTest x) ⥤ Type 1 :=
  (ObjectProperty.ι _ : TestOver A ⥤ CommAlg A) ⋙ reprBy (of A T)

abbrev testSpec.asAlgHom {c : ObjectProperty.FullSubcategory fun (x : CommAlg A) ↦ IsTest x}
    (ψ : testSpec A T c) : T →ₐ[A] c.obj := ψ.down.hom

def testUnitLocus (a : T) : Subfunctor (testSpec A T) where
  obj _ := {ψ | IsUnit (testSpec.asAlgHom ψ a)}
  map f _ h_unit := h_unit.map f.hom.hom

open IsLocalization Away Algebra in

lemma testUnitLocus.nonempty_testSpec_iso_of_isLocalization_away (a : T) (L : Type) [CommRing L]
    [Algebra A L] [Algebra T L] [IsScalarTower A T L] [Away a L] :
    Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) := by sorry

lemma testUnitLocus.nonempty_iso_away (a : T) (L : Type := Localization.Away a) [CommRing L]
    [Algebra A L] [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] :
    Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) := by sorry

def affineToLines : testSpec A T ⟶ ringOf (𝟭 _) ⋙ projLinePow (Fin d) where
  app _c := ↾fun ψ i ↦ affinePt (testSpec.asAlgHom ψ (e (.X i)))

  naturality _ _ _ := congr(↾fun _ _ ↦ $(.symm (map_affinePt ..)))

instance : Mono (affineToLines e) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["d", "A", "T", "inst._@.Lib.PadicComparison.Duality.GoodPairs.3463958803._hygCtx._hyg.16", "inst._@.Lib.PadicComparison.Duality.GoodPairs.3463958803._hygCtx._hyg.47", "inst._@.Lib.PadicComparison.Duality.GoodPairs.3463958803._hygCtx._hyg.50", "e"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma multihomogeneousIdeal_eq_top_iff {a : T} {c : TestOver A}
    {q : (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)).obj c} :
    multihomogeneousIdeal (e.symm a) ⊥ (algebraMap A c.obj) (fun i : Fin d ↦ unimodularRow (q i)) =
      ⊤ ↔
      q ∈ Subfunctor.range ((testUnitLocus a).ι ≫ affineToLines e) c := by sorry

def multihomFamily (Φ : MvPolynomial (Fin d) A) (J : Ideal A) :
    IdealFamily (elementsProj (projLinePow (Fin d) ⊗ reprBy (CommRingCat.of A))) where
  ideal x := multihomogeneousIdeal Φ J x.2.2.down.hom fun i ↦ unimodularRow (x.2.1 i)
  map_eq := by
    rintro @⟨B, q, ⟨φ⟩⟩ @⟨B', x⟩ ⟨f : B ⟶ B', hf⟩
    obtain rfl : (projLinePow (Fin d) ⊗ reprBy (CommRingCat.of A)).map f (q, ⟨φ⟩) = x := hf
    exact map_multihomogeneousIdeal Φ f.hom fun i ↦ unimodularRow_map f (q i)

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

abbrev offClosedFibre (Y : TestOver A ⥤ Type 1) : Subfunctor Y :=
  (IdealFamily.ofMaximalIdeal (A := A)).topLocus.preimage (toUnit Y)

def sameClassLocus (u : E ⟶ Y) (U : Subfunctor Y) : Subfunctor (fibreProd u u) where
  obj c := {x : (fibreProd u u).obj c |
    relFreeAb.mk (U.preimage u) ((fibreProd.fst u u).app c x) =
      relFreeAb.mk (U.preimage u) ((fibreProd.snd u u).app c x)}
  map f _ := congrArg ((relFreeAb (U.preimage u)).map f)

lemma isZariskiLocallyTop_sameClassLocus_of_injective (u : E ⟶ Y) (U : Subfunctor Y)
    (hu : ∀ c : TestOver A, Function.Injective (u.app c)) :
    IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (sameClassLocus u U) := by sorry

namespace ComparedTheory

lemma isFiniteLerayHirsch_iff_of_locally_bijective (u : E ⟶ Y)
    (h_surj : IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (Subfunctor.range u ⊔ U))
    (h_inj : IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (sameClassLocus u U)) :
    D.IsFiniteLerayHirsch (relFreeAb (U.preimage u)) ↔ D.IsFiniteLerayHirsch (relFreeAb U) := by sorry

seal Abelian.Ext in

def mulClassOp {N N' K P : AbFunctor (TestOver A)} [HasFlatValues N]
    (ξ : TotalH P (tateModule (𝟭 (TestOver A)))) (p : N' ⟶ abTensor N P) (π : N ⟶ K) :
    NaturalOp 0 K N' where

  app t :=
    (pullbackAlong (t.toTestOver.whiskerLeft p)).comp
      ((t.theory.mulClass (TotalH.map (restrictAlong t.toTestOver) ξ)).comp
        (pullbackAlong (t.toTestOver.whiskerLeft π)))
  naturality := by
    intro C _ t φ Θ l b x

    erw [mapThenComp_comp map_homClass, TorsionCoeff.mulClass_naturality (S := _ ⋙ N) (P := _ ⋙ P),
      map_restrictAlong_restrictAlong _ _ ξ, map_comp_assoc, map_homClass]
    rfl

seal CategoryTheory.Abelian.Ext in

lemma isFiniteLerayHirsch_of_prod_projLine
    (h_prod : D.IsFiniteLerayHirsch (relFreeAb
      (V.preimage (fst Y (ringOf (𝟭 (TestOver A)) ⋙ projLine)) ⊔
        (affineChart.whisker (ringOf (𝟭 (TestOver A)))).preimage
          (snd Y (ringOf (𝟭 (TestOver A)) ⋙ projLine))))) :
    D.IsFiniteLerayHirsch (relFreeAb V) := by sorry

variable [Algebra A R] (P : StandardEtalePair R)

open AdjoinRoot Ideal.Quotient testSpec Finsupp

def rootPairs :
    Subfunctor
      ((testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
        (testUnitLocus P.g).toFunctor) where
  obj _ :=
    fun (w, ψ) ↦
      Associated (asAlgHom ψ.val P.f) (asAlgHom ψ.val X - asAlgHom w.val (root P.f)) ∧
      ∀ r : R, asAlgHom w.val (AdjoinRoot.of P.f r) = asAlgHom ψ.val (C r)
  map f := by
    rintro ⟨w, ψ⟩ ⟨h_assoc, h_const⟩
    refine ⟨?_, fun r ↦ congrArg f.hom.hom (h_const r)⟩
    show Associated (f.hom.hom (asAlgHom ψ.val P.f))
      (f.hom.hom (asAlgHom ψ.val X) - f.hom.hom (asAlgHom w.val (root P.f)))
    simpa only [map_sub] using h_assoc.map f.hom.hom

private lemma exists_eq_add_mul_and_sub_derivative_mem {P : StandardEtalePair R} {c : TestOver A}
    {t : c.obj} {m : Ideal c.obj} (w : AdjoinRoot P.f →ₐ[A] c.obj) (ψ : R[X] →ₐ[A] c.obj)
    (ht : t ∈ m) (hX : ψ X = w (root P.f) + t) (hC : ∀ r : R, w r = ψ (C r)) (p : R[X]) :
    ∃ s : c.obj, ψ p = w (AdjoinRoot.mk P.f p) + s * t ∧ s - ψ (derivative p) ∈ m := by sorry

lemma exists_notMem_of_rootPairs {P : StandardEtalePair R} {c : TestOver A} {t : c.obj}
    {m : Ideal c.obj} {ε : c.obj} (w : AdjoinRoot P.f →ₐ[A] c.obj) (ψ : R[X] →ₐ[A] c.obj)
    [IsPrime m] (h_unit : IsUnit (w (AdjoinRoot.mk P.f P.g)) ∨ IsUnit (ψ P.g))
    {S : ∀ d : TestOver A, (c ⟶ d) → Prop} (hε : ε ∉ m) (ht : t ∈ m)
    (hS : ∀ (d : TestOver A) (f : c ⟶ d)
      (hw : ⟨ofHom w ≫ f.hom⟩ ∈ (testUnitLocus (AdjoinRoot.mk P.f P.g)).obj d)
      (hψ : ⟨ofHom ψ ≫ f.hom⟩ ∈ (testUnitLocus P.g).obj d), IsUnit (f.hom.hom ε) →
      (⟨⟨ofHom w ≫ f.hom⟩, hw⟩, ⟨⟨ofHom ψ ≫ f.hom⟩, hψ⟩) ∈ rootPairs P d → S d f)
    (hX : ψ X = w (root P.f) + t) (hC : ∀ r : R, w r = ψ (C r)) :
    ∃ a ∉ m, ∀ (d : TestOver A) (f : c ⟶ d), IsUnit (f.hom.hom a) → S d f := by sorry

private def rootPairsToProdLine :
    (rootPairs P).toFunctor ⟶
      (testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
        projLineAlong (𝟭 (TestOver A)) where
  app c := ↾fun ⟨(w, ψ), _⟩ ↦ (w, affinePt (asAlgHom ψ.val X - asAlgHom w.val (root _)))
  naturality _ _ f := by
    refine congr(↾fun _ ↦ (_, $(?_)))

    erw [map_affinePt, map_sub]
    rfl

private lemma rootPairsToProdLine_app_injective (c : TestOver A) :
    Function.Injective ((rootPairsToProdLine P).app c) := by sorry

private lemma isZariskiLocallyTop_range_rootPairsToProdLine_sup :
    IsZariskiLocallyTop (ringOf (𝟭 (TestOver A)))
      (.range (rootPairsToProdLine P) ⊔
        ((offClosedFibre (testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor).preimage
            (fst ..) ⊔
          (affineChart.whisker (ringOf (𝟭 (TestOver A)))).preimage (snd ..))) := by sorry

seal CategoryTheory.Abelian.Ext in

lemma isFiniteLerayHirsch_principal_open
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus)) (a : T) :
    D.IsFiniteLerayHirsch (relFreeAb (Subfunctor.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔
      offClosedFibre (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)))) := by sorry

seal CategoryTheory.Abelian.Ext in

lemma isFiniteLerayHirsch_offClosedFibre_sup_testUnitLocus_preimage
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus))
    (P : StandardEtalePair R) (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
    D.IsFiniteLerayHirsch (relFreeAb ((offClosedFibre (testSpec A R[X]) ⊔ testUnitLocus
      P.f).preimage (testUnitLocus (A := A) P.g).ι)) := by sorry

lemma isFiniteLerayHirsch_standard_etale
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus))
    (P : StandardEtalePair R) (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
    D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre
      (testUnitLocus (AdjoinRoot.mk P.f P.g)).toFunctor)) := by sorry

end ComparedTheory

end New.Variety

end
