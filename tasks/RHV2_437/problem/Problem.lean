import Lib.Cohomology.PointClass.LinearIndependence

open CategoryTheory AlgebraicGeometry Polynomial Finset CartesianMonoidalCategory Functor
  MonoidalCategory

set_option backward.isDefEq.respectTransparency false

lemma Polynomial.exists_dual_eval_mul_eq_coeff_mul (k : Type) [Field k] [Infinite k] (h : ℕ) :
    ∃ L : Module.Dual k (k → k),
      ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a := by sorry

lemma New.Variety.map_scaledGraph_baseChange_cross {E k : Type} [Field E] [CharZero E] [Field k]
    [CharZero k] [Algebra E k] {X : CommAlg E ⥤ Type 1} {W : CommAlg k ⥤ Type 1}
    (f g : W ⟶ restrictAlg E k ⋙ X) (t : k) {d q q' : ℕ} (e : q' + q = d)
    (x : HodgeH (freeAb X) q) (y : HodgeH (freeAb X) q') :
    H.map hodgeCoeff (freeAb.map (scaledGraph t f g)) d
        (HodgeH.baseChange (HodgeH.map (freeAb.prod X X) (cup exteriorAlg.mulPairing x y e :))) =
      HodgeH.map (freeAb.map (lift (𝟙 W) (𝟙 W)) ≫ freeAb.prod W W)
        (cup exteriorAlg.mulPairing (HodgeH.scale t (HodgeH.map (freeAbMap f) x.baseChange))
          (HodgeH.map (freeAbMap g) y.baseChange) e :) := by sorry

seal CategoryTheory.Abelian.Ext in

lemma New.Variety.sum_mul_hodgeTateMap_scaledGraph_eq_zero {p : ℕ} {A : Type*} {E k : Type}
    {d h : ℕ} {I : Type} [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k]
    [IsAlgClosed k] [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0)
    (c : W ⟶ Y) (φ : Module.Dual k (PairH (freeAb (algPointsOf k (CommRingCat.of R) W))))
    (L : Module.Dual k (k → k))
    (hL : ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a)
    (z : HodgeH (freeAb.obj
      (algPointsOf E (CommRingCat.of R) Y ⊗ algPointsOf E (CommRingCat.of R) Y)) d) :
    ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d
      (H.map hodgeCoeff (freeAb.map (scaledGraph t ((algPoints k (CommRingCat.of R)).map (u i))
        ((algPoints k (CommRingCat.of R)).map c))) d (HodgeH.baseChange z)))) = 0 := by sorry

lemma New.Variety.ellAdicCohom.woods_hole {p : ℕ} {A : Type*} {E k : Type} {d h : ℕ} {I : Type}
    [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k] [IsAlgClosed k]
    [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (hW_atlas : HasAtlas d (algPointsOf k (CommRingCat.of R) W))
    (h_proj : HasProjEmbedding W.hom)
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0) :
    IsNullFamily u b d h := by sorry

