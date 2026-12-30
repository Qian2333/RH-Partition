import Lib.Cohomology.Hodge.DepthVanishing
import Lib.Cohomology.LerayHirsch

namespace New.Variety

open CategoryTheory MonoidalCategory TensorProduct Abelian Function Finsupp AddSubmonoid Module
  Basis Algebra.TensorProduct CommAlgCat CartesianMonoidalCategory TotalH Ext Comparison
  IsCohomEquiv Eqv Finset

private noncomputable def formCoord {k : Type} [Field k] (a : HodgeTest k) {I : Type}
    (g : Finset a.Index ≃ I) (η : I → ℤˣ) :
    (I →₀ a.baseAlg) ≃+ TotalH (freeAb (reprBy a)) hodgeCoeff :=
  a.formBasis.reindex g
    |>.groupSMul η
    |>.repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv hodgeCoeff a))

private noncomputable def formTensor {k : Type} [Field k] (c c' : HodgeTest k) {J : Type}
    [DecidableEq J] (b : Basis J k (_root_.ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))) :
    (J →₀ Finset c'.Index →₀ c'.baseAlg) ≃ₗ[k]
      Finset c'.Index × Finset c.Index →₀ c'.baseAlg ⊗[k] c.baseAlg :=
  (equivFinsuppOfBasisRight (M := Finset c'.Index →₀ c'.baseAlg) b).symm ≪≫ₗ
    (c.formBasis.repr.restrictScalars k).lTensor _ ≪≫ₗ finsuppTensorFinsupp ..

private lemma pullbackAlong_cross_sectionEquiv {k : Type} [Field k] {c c' p : HodgeTest k}
    (l : c' ⟶ p) (q : c ⟶ p) (x : _root_.ExteriorAlgebra c'.baseAlg (c'.Index → c'.baseAlg))
    (y : _root_.ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    pullbackAlong
        (freeAb.map (pointMap (Y := reprBy c' ⊗ reprBy c) (⟨l⟩, ⟨q⟩)) ≫ freeAb.prod _ _)
        (TotalH.comp
          (TotalH.map (abTensor.flip (freeAb (reprBy c))) (sectionEquiv hodgeCoeff c' ⟨x⟩))
          (homClass ((abTensor hodgeCoeff).map ((homReprEquiv c hodgeCoeff).symm ⟨y⟩) ≫
            exteriorAlg.mulPairing))) =
      sectionEquiv hodgeCoeff p ⟨exteriorMap l.snd x * exteriorMap q.snd y⟩ := by sorry

lemma exists_basis_forms_lerayHirsch {k : Type} [Field k] (c : HodgeTest k) :
    ∃ J : Type, ∃ b : Basis J k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)),
      ∀ c' : HodgeTest k,
      Bijective
        (lerayHirsch (Φ := abTensor.flip (freeAb (reprBy c)))
          (fun j : J ↦
            mk₀
              ((abTensor _).map ((homReprEquiv c hodgeCoeff).symm ⟨b j⟩) ≫ exteriorAlg.mulPairing))
          (freeAb (reprBy c'))) := by sorry

private lemma cross_comp_eq_comp_cross {C : Type 1} [Category C] {M N F : AbFunctor C}
    [HasFlatValues M] [HasFlatValues N] [HasFlatValues F] (μ : abTensor F F ⟶ F) (ρ : F ⟶ F)
    (h_balanced : (abTensor F).map ρ ≫ μ = (abTensor.flip F).map ρ ≫ μ) {f g : M ⟶ F}
    (h_factor : g = f ≫ ρ) {a : ℕ} (x : H N F a) :
    TotalH.comp (TotalH.map (abTensor N) (homClass g))
        (H.push ((abTensor.flip.obj F).obj N) μ a (x.mapExactFunctor (abTensor.flip F))).toTotalH =
      TotalH.comp (TotalH.map (abTensor.flip M) (TotalH.comp x.toTotalH (homClass ρ)))
        (homClass ((abTensor F).map f ≫ μ)) := by sorry

private lemma bijective_lerayHirsch_reprBy {k : Type} [Field k] [CharZero k]
    {N : AbFunctor (HodgeTest k)} [HasFlatValues N]
    (h_devissage : ∀ {P : AbFunctor (HodgeTest k) → Prop}, IsClosedClass P →
      (∀ c : HodgeTest k, P (freeAb (reprBy c))) → P N)
    (c : HodgeTest k) :
    Bijective (lerayHirsch (Φ := abTensor N)
      (fun i : Σ a : ℕ, ofVectorSpaceIndex k (H N hodgeCoeff a) ↦
        H.push _ exteriorAlg.mulPairing i.fst
          ((i.snd : H N hodgeCoeff i.fst).mapExactFunctor (abTensor.flip _)))
      (freeAb (reprBy c))) := by sorry

lemma kunneth {k : Type} [Field k] [CharZero k] {X : CommAlg k ⥤ Type 1} {d n : ℕ}
    [hX : HasAtlas d X] (z : HodgeH (freeAb.obj (X ⊗ X)) n) :
    z ∈ AddSubmonoid.closure
      {w : HodgeH (freeAb.obj (X ⊗ X)) n |
        ∃ (a b : ℕ) (e : b + a = n), ∃ (x : HodgeH (freeAb.obj X) a) (y : HodgeH (freeAb.obj X) b),
          w = HodgeH.map (freeAb.prod X X) (cup (exteriorAlg (k := k)).mulPairing x y e :)} := by sorry

end New.Variety
