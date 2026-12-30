import Lib.Cohomology.Hodge.Site
import Lib.PadicComparison.Descent.AlmostDescent

open CategoryTheory Function TensorProduct Ideal RingTheory.Sequence MvPolynomial Functor RingHom
  IsLocalization.Away ConcreteCategory TrivSqZeroExt IsLocalizedModule LinearMap Localization Fin

lemma bijective_lTensor_lTensor_toAlgHom_away {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (N : Type*) [AddCommGroup N] [Module R N] (a : R) :
    Bijective
      (((IsScalarTower.toAlgHom R B (Away (algebraMap R B a))).toLinearMap.lTensor N).lTensor
        (Away a)) := by sorry

namespace New.Variety

variable {A k ι : Type} [CommRing A] [CommRing k] {c : HodgeTest k} {n d : ℕ} [Fintype ι]

def someUnitLocus (f : ι → c.baseAlg) : Subfunctor (reprBy c) where
  obj _ := {y | ∃ i : ι, IsUnit (y.1.1 (f i))}
  map a _ := Exists.imp fun _ ↦ IsUnit.map a.1.1

lemma depth_vanishing (H : ℕ → ModuleCat A → ModuleCat A) {I : Ideal A} {l : List A}
    (h_torsion : ∀ (n : ℕ) (M : ModuleCat A) (x : H n M), I ≤ (torsionOf A (H n M) x).radical)
    (h_regular : ∀ (n : ℕ) (M : ModuleCat A) (r : A), IsSMulRegular M r →
      (∀ m < n, Subsingleton (H m (ModuleCat.of A (QuotSMulTop r M)))) → IsSMulRegular (H n M) r)
    (h_le : ofList l ≤ I) (hn : n < l.length) (M : ModuleCat A) (h_weak : IsWeaklyRegular M l) :
    Subsingleton (H n M) := by sorry

private abbrev flatAlgebras (R : Type) [CommRing R] : ObjectProperty (CommAlg R) :=
  fun B ↦ Module.Flat R B

private def flatUnitLocus {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory)
    (b : B.1) : Subfunctor (reprBy B) where
  obj _ := {x | IsUnit (x.1.1 b)}
  map a _ := .map a.1.hom

private abbrev flatAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.1) :
    (flatAlgebras R).FullSubcategory :=
  ⟨.of _ (Away b), B.2.trans ..⟩

private abbrev flatToAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.1) :
    (flatUnitLocus B b).toFunctor.obj (flatAway B b) :=
  ⟨⟨⟨B.1.toAway b⟩⟩, algebraMap_isUnit b⟩

private lemma bijective_pointMap_flatToAway {R : Type} [CommRing R]
    (B : (flatAlgebras R).FullSubcategory) (b : B.1) (D : (flatAlgebras R).FullSubcategory) :
    Bijective ((pointMap (flatToAway B b)).app D) := by sorry

private def commaUnitLocus (g : c.baseAlg) :
    Subfunctor (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor) where
  obj X := {t | IsUnit ((X.hom t.1).1 g)}
  map a _ h := congr(IsUnit (($a.w _).1 g)).mpr (h.map a.right.1.1)

private lemma IsClosedClass.relFreeAb_iSup_commaUnitLocus {f : ι → c.baseAlg}
    (Q : (Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) ⥤ Ab.{1}) → Prop) (hQ : IsClosedClass Q)
    (h_freeAb : ∀ g : c.baseAlg, Q (freeAb.obj (commaUnitLocus g).toFunctor)) :
    Q (relFreeAb (iSup (commaUnitLocus ∘ f))) := by sorry

lemma DepthVanishing.subsingleton_of_isWeaklyRegular {f : ι → c.baseAlg} (l : List c.baseAlg)
    (hl_le : ofList l ≤ span (Set.range f)) (hn : n < l.length)
    (h_reg : IsWeaklyRegular c.baseAlg l) :
    Subsingleton (H (relFreeAb (someUnitLocus f)) hodgeCoeff n) := by sorry

lemma isCohomEquiv_someUnitLocus_of_span_eq_top {f : ι → c.baseAlg}
    (h_span : span (Set.range f) = ⊤) :
    IsCohomEquiv hodgeCoeff (freeAb.map (someUnitLocus f).ι) := by sorry

lemma isWeaklyRegular_X_castAdd (e : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin (d + e)) k)
      (List.ofFn (X (R := k) ∘ castAdd (n := d) e)) := by sorry

lemma hodge_vanishing_along_diagonal {x : Fin (d + d) → c.baseAlg} (hx_etale : (polyEval x).Etale)
    (hn : n < d) :
    Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n) := by sorry

lemma hasZariskiDescent_hodgeCoeff :
    HasZariskiDescent (HodgeTest.sqZeroExt (k := k) ⋙ forget₂ (CommAlg k) CommRingCat)
      hodgeCoeff := by sorry

end New.Variety
