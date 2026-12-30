import Lib.Cohomology.ProjectiveLine.TiltedLineFormula
import Lib.PadicComparison.Duality.LineIntegration

noncomputable section

namespace New.Variety

open CategoryTheory MonoidalCategory ObjectProperty CommAlgCat TotalH Period Ideal Finsupp

set_option backward.isDefEq.respectTransparency false

variable {C : Type _} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] {g : C ⥤ TestOver A}

section

variable [InvertsPrime A ℓ]

lemma isLerayHirschBasis_lineBasis_of_basis (Θ : Theory g) {I : Type*} {S : AbFunctor C}
  [HasFlatValues S]
    {d : I → ℕ} (θ : ∀ i : I,
      H (restrictAlong (elementsProj (projLineAlong g)) Θ.functor)
        Θ.toTorsionCoeff.onElements.functor (d i))
    (i : I) (hθ_eta : (θ i).toTotalH = Θ.cupClass.toTotalH)
    (h_base : IsLerayHirschBasis θ S)
    (h_line : IsLerayHirschBasis θ ((abTensor.obj S).obj (freeAb (projLineAlong g)))) :
    IsLerayHirschBasis Θ.lineBasis S := by sorry

def etaOneClass (c : TestOver A) :=
  H.map _ (freeAb.map (toUnit (testOfPoint A projLine ⋙ reprBy c))) 2
    (H.map _ oneLocConst 2 Theory.locallyConstant.cupClass)

lemma map_etaOneClass {c d : TestOver A} (φ : c ⟶ d) :
    H.map (locConstAlong (testOfPoint A projLine))
        (freeAb.map ((testOfPoint A projLine).whiskerLeft (reprMap φ))) 2 (etaOneClass c) =
      etaOneClass d := by sorry

lemma comp_restrict_pull_map {D D' : Type 1} [Category D] [Category D'] (φ : D' ⥤ D)
    {N N₁ F : AbFunctor D} {N' K : AbFunctor D'} (α : N' ⟶ (restrictAlong φ).obj N) (f : N ⟶ N₁)
    {n : ℕ} (x : H N₁ F n) (T : TotalH ((restrictAlong φ).obj F) K) :
    comp ((Comparison.restrict φ F).pull α n (H.map F f n x)).toTotalH T =
      pullbackAlong (α ≫ (restrictAlong φ).map f)
        (mapThenComp (restrictAlong φ) T x.toTotalH) := by sorry

seal CategoryTheory.Abelian.Ext addCommGroupH in

lemma comp_pull_etaOneClass_eq_pullbackAlong_oneLocConst {M : TorsionCoeff g}
    {T : TotalH
      (Functor.Elements.precomp g (ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙
        (Theory.locallyConstant.toTorsionCoeff.onElements
          (X := projLineAlong (𝟭 (TestOver A)))).functor)
      M.onElements.functor}
    {c : TestOver A} (u : onePointFunctor C ⟶ g ⋙ reprBy c) :
    comp
        ((Comparison.restrict (Functor.Elements.precomp g (ringOf (𝟭 (TestOver A)) ⋙ projLine))
            _).pull
          (freeAbMap ((elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine)).whiskerLeft u)) 2
          (etaOneClass c)).toTotalH
        T =
      pullbackAlong (oneLocConst (g := elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙ g))
        (comp T M.cupClass.toTotalH) := by sorry

lemma etaOneClass_eq_zero_of_hasUniversalPoints {c : TestOver A}
    {u : onePointFunctor C ⟶ g ⋙ reprBy c}
    (hu : (Comparison.restrict g Theory.locallyConstant.functor).HasUniversalPoints u)
    (h_torsion : ∀ (d : C) (x : (locConstAlong g).obj d), ℓ • x = 0)
    (h_descent : HasZariskiDescent (ringOf g) (locConstAlong g))
    (h_zero :
      pullbackAlong (oneLocConst (g := elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙ g))
        (TorsionCoeff.mk (locConstAlong g) h_torsion h_descent).cupClass.toTotalH = 0) :
    etaOneClass c = 0 := by sorry

variable (A) (k : Type _) [Field k] [IsAlgClosed k] [Algebra A k]

def TestOver.restrictScalars : TestOver k ⥤ TestOver A := lift _ (ι _ ⋙ restrictAlg ..) (·.property)

def TestOver.structurePt :
    onePointFunctor (TestOver k) ⟶ restrictScalars A k ⋙ reprBy
      ⟨of A k, isTest_of_preValuationRing⟩ :=
  sectionMap
    { val B := ⟨⟨CommAlg.homOfRingHom _ (by tauto)⟩⟩
      property f := congr(⟨⟨$(by ext; apply f.1.hom.2)⟩⟩) }

lemma hasUniversalPoints_structurePt :
    (Comparison.restrict (TestOver.restrictScalars A k)
      Theory.locallyConstant.functor).HasUniversalPoints
      (TestOver.structurePt A k) := by sorry

end

section

variable (A) [IsAbsIntegrallyClosedLocal A] [PreValuationRing A]

abbrev TestOver.ofSelf : TestOver A where
  obj := of A A
  property := isTest_of_preValuationRing

variable {A} in

lemma pointMap_ofSelf_bijective :
    AllBijective fun D : TestOver A ↦
      pointMap (Y := onePointFunctor (TestOver A)) (A := TestOver.ofSelf A) ⟨⟩ D := by sorry

end

seal locConstCoeff projLine in

lemma lerayHirsch_lineBasis_single_false_eq_zero_of_etaOneClass_eq_zero {C : Type _} [Category C]
    {ℓ : ℕ} (A : Type) [CommRing A] {g : C ⥤ TestOver A} [InvertsPrime A ℓ] [PreValuationRing A]
    (hg : ∀ d : C, ∀ a ≠ (0 : A), IsUnit (algebraMap A (g d).obj a)) (M : TorsionCoeff g)
    (h_generic : etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) ⊥).right = 0)
    (y : TotalH (freeAb.obj (onePointFunctor C)) M.functor) :
    lerayHirsch M.lineBasis (freeAb (onePointFunctor C)) (Finsupp.single false y) = 0 := by sorry

lemma etaOneClass_residueTest_bot_eq_zero {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
    [PreValuationRing A] {k : TestOver A} (k_field : IsField k.obj)
    (h_eta_k : etaOneClass (ℓ := ℓ) k = 0) :
    etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) ⊥).right = 0 := by sorry

seal locConstCoeff projLine addCommGroupH in

lemma hasLineFormula_of_lerayHirsch_ne_zero {C : Type _} [Category C]
    {ℓ : ℕ} (A : Type) [CommRing A] {g : C ⥤ TestOver A} [InvertsPrime A ℓ] [PreValuationRing A]
    (hg : ∀ d : C, ∀ a ≠ (0 : A), IsUnit (algebraMap A (g d).obj a)) (M : TorsionCoeff g)
    (h_ne :
      ¬∀ y : TotalH (freeAb.obj (onePointFunctor C)) M.functor,
        lerayHirsch M.lineBasis (freeAb (onePointFunctor C)) (Finsupp.single false y) = 0) :
    (Theory.locallyConstant (A := A)).HasLineFormula := by sorry

lemma hasLineFormula_locallyConstant {ℓ : ℕ} (A : Type) [CommRing A] [InvertsPrime A ℓ]
    [PreValuationRing A] [Algebra A ℂ_[ℓ]] [FaithfulSMul A ℂ_[ℓ]] :
    (Theory.locallyConstant (A := A)).HasLineFormula := by sorry

end New.Variety

end
