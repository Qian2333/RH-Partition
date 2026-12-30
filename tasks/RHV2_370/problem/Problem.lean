import Lib.PadicComparison.HodgeTate.Map

noncomputable section

namespace New.Variety

section GaloisTwist

open CategoryTheory Period PadicTest MulSemiringAction AddCommGrpCat TotalH

variable {p : ℕ} {k : Type} [Field k]

lemma PadicTest.genericStructureMap_twist [ThePrime p] (g : Gp p) (c : PadicTest) (z : ℂ_[p]) :
    (twist g c).genericStructureMap z = c.genericStructureMap (g • z) := by sorry

lemma PadicTest.uniqueLift_comp_eq_uniqueLift_twist [ThePrime p] (g : Gp p) (c : PadicTest) :
    c.uniqueLift.comp (g.toAlgHom.restrictScalars ℤ_[p]) = (PadicTest.twist g c).uniqueLift := by sorry

lemma thickeningOver.mulMu_twist [EmbeddedInQpBar p k] (g : Gp p) (c : PadicTest)
    (t : c.GenericRing) :
    mulMu c t = mulMu (PadicTest.twist g c)
        (c.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) * t) := by sorry

def twistGenericCoeff [ThePrime p] (g : Gp p) :
    PadicTest.twist g ⋙ genericCoeff ⟶ genericCoeff where
  app c := ofHom (AddMonoidHom.id (ULift c.GenericRing))

def HodgeTatePair.galTwist [EmbeddedInQpBar p k] (g : Gp p) : HodgeTatePair ⥤ HodgeTatePair where
  obj X := ⟨PadicTest.twist g X.test, X.rank⟩
  map f := ⟨(PadicTest.twist g).map f.1, f.2⟩

def HodgeTatePair.twistForms [EmbeddedInQpBar p k] (g : Gp p) :
    formCoeff ⟶ galTwist g ⋙ formCoeff where
  app X := ofHom (AddMonoidHom.id (ULift
    (ExteriorAlgebra X.test.GenericRing ((toHodgeTest.obj X).Index → X.test.GenericRing))))

seal contraction in

lemma HodgeTatePair.contractionPow_galTwist [EmbeddedInQpBar p k] (g : Gp p) (h : ℕ) :
    pullbackAlong (twistForms g)
        (comp (TotalH.map (restrictAlong (galTwist g)) (contractionPow h))
          (TotalH.homClass (toTest.whiskerLeft (twistGenericCoeff g)))) =
      contractionPow h := by sorry

end GaloisTwist

section GaloisWeight

open CategoryTheory Functor TotalH HodgeTatePair

variable {p : ℕ} {k E : Type} [Field k] [EmbeddedInQpBar p k] {g : Gp p} [Field E] [Algebra E k]

theorem hodgeTateMap_galois_twist
    (hg : ∀ z : E, g (algebraMap k (PadicAlgCl p) (algebraMap E k z)) =
      algebraMap k (PadicAlgCl p) (algebraMap E k z))
    {N : AbFunctor (CommAlg E)} {q h n : ℕ} {x : HodgeH N q} {t : k}
    {ξ : H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n}
    (hξ : hodgeTateMap h x.baseChange = restrictToPairs ξ)
    (ht : algebraMap k (PadicAlgCl p) t = algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) :
    let τ : genericOver ⋙ restrictAlg E k ⟶ PadicTest.twist g ⋙ genericOver ⋙ restrictAlg E k :=
      .mk fun (c : PadicTest) ↦
      CommAlg.homOfRingHom (.id c.GenericRing) fun (z : E) ↦ by
        symm
        erw [c.genericStructureMap_twist, smul_coe_Cp, hg]
        rfl
    restrictToPairs
        ((Comparison.of (PadicTest.twist g) (twistGenericCoeff g)).pull (whiskerRight τ N) n ξ :
        H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n) =
      restrictToPairs (t ^ h • ξ) := by sorry

end GaloisWeight

end New.Variety

end
