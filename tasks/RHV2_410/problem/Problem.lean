import Lib.Cohomology.PointClass.ProjectiveNonvanishing

open CategoryTheory Function CommAlgCat New.Variety CutsOutLocus IsCoordsWithUnit projSpace
  MvPolynomial Finset RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal
  EtaleChart CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

structure New.Variety.IsGenericChart {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    (z : PointsIn Y (of k k)) (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F]
    [Algebra k F] (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (v : ι → k) : Prop where

  injective : Function.Injective κ

  isCoordsWithUnit_point : IsCoordsWithUnit L c.point w

  evalForms_zero : evalForms Λ w 0 = 1

  isNoetherNormalization : IsNoetherNormalization Λ (κ ∘ w)

  isCoordsWithUnit_z : IsCoordsWithUnit L z v

  isHomogeneousSolution : IsHomogeneousSolution k (κ ∘ w) v

lemma New.Variety.exists_generic_chart {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z : PointsIn Y (of k k)) :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (F : Type) (_ : Field F) (_ : Algebra k F)
      (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) (n : ℕ)
        (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1)
      (v : ι → k), IsGenericChart L z c κ w Λ v := by sorry

lemma New.Variety.injective_aeval_of_isNoetherNormalization {k A F ι : Type} [Field k] [CommRing A]
    [Algebra k A] [Field F] [Algebra k F] (κ : A →ₐ[k] F) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    Function.Injective (aeval (R := k) (evalForms Λ w ∘ succ)) := by sorry

lemma New.Variety.exists_fibre_mem_of_isOpenSubfunctor {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type}
    [Finite ι] {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {A : CommAlg k} {F : Type}
    [Field F] [Algebra k F] {κ : A ⟶ of k F} (hκ : Function.Injective κ) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (h_root : ∀ r : A, r ≠ 0 → ∃ P : Polynomial (MvPolynomial (Fin n) k),
      P.coeff 0 ≠ 0 ∧ P.eval₂ (aeval (R := k) (evalForms Λ w ∘ succ)).toRingHom r = 0)
    {η : PointsIn Y (of k F)} (hη : IsCoordsWithUnit L η (κ ∘ w))
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hηV : η ∈ V.obj (of k F)) :
    ∃ q : Fin n → k, ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
      IsHomogeneousSolution k (κ ∘ w) v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
      IsCoordsWithUnit L x v → x ∈ V.obj K := by sorry

lemma New.Variety.EtaleChart.apply_mem_of_coords_mem {k : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
      {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} (hw : IsCoordsWithUnit L c.point w) (M : IntermediateField k F)
    (h_mem : ∀ i : ι, κ (w i) ∈ M) (r : c.coordRing) : κ r ∈ M := by sorry

structure New.Variety.IsEtaleProjection {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    {F : Type} [Field F] [Algebra k F] (g : ι → F) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (U : EtaleChart n (algPointsOf k R Y))
    (w' : ι → U.coordRing) (q : Fin n → k) : Prop where

  isCoordsWithUnit : IsCoordsWithUnit L U.point w'

  isHomogeneousSolution : IsHomogeneousSolution k g w'

  evalForms_zero : evalForms Λ w' 0 = 1

  coordinate_eq : U.coordinate = evalForms Λ w' ∘ succ

  mem_locus : ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
    IsCoordsWithUnit L x v → x ∈ U.locus.obj K

lemma New.Variety.exists_etale_projection {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
    {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} {n : ℕ} {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    (hκ : Function.Injective κ) (hw : IsCoordsWithUnit L c.point w) (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    n = d ∧ ∃ (U : EtaleChart n (algPointsOf k R Y)) (w' : ι → U.coordRing) (q : Fin n → k),
      IsEtaleProjection L (κ ∘ w) Λ U w' q := by sorry

lemma New.Variety.pointClass_eq_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {K : CommAlg k} [Nontrivial K] {y : PointsIn Y (of k k)} {v : ι → K}
    (hy : IsCoordsWithUnit L ((algPointsOf k R Y).map structureMap y) v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) :
    pointClass (X := algPointsOf k R Y) d y = pointClass (X := algPointsOf k R Y) d z₀ := by sorry

lemma New.Variety.map_pointClass_eq_sum {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (s : Finset (W.obj (of k k)))
    (hs : IsCoincidenceSet (constMap x) u s) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y := by sorry

lemma New.Variety.isChartCovered_graph_projection {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d n : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k n)}
    (hΓ : ∀ (A : CommAlg k) (x : (algPointsOf k R Y ⊗ projSpace k n).obj A),
      x ∈ Γ.obj A ↔
        ∃ (v : ι → A) (h : Ideal.span (Set.range (evalForms Λ v)) = ⊤),
          IsCoordsWithUnit L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h)
    [Mono (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n))] :
    IsChartCovered d Γ.toFunctor := by sorry

lemma New.Variety.isOpenSubfunctor_fieldLocus_eq_imp_mem {k : Type} [CommRing k]
    {W X : CommAlg k ⥤ Type 1}
    [IsSeparatedFunctor X] (u u' : W ⟶ X) {V : Subfunctor W} (hV : IsOpenSubfunctor V) :
    IsOpenSubfunctor
      (fieldLocus fun (K : CommAlg k) (x : W.obj K) ↦ u.app K x = u'.app K x → x ∈ V.obj K) := by sorry

lemma New.Variety.mem_offPoints_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} (hx : IsCoordsWithUnit L x v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (T : Set (PointsIn Y (of k k))) :
    x ∈ (offPoints (T \ pointClass d ⁻¹' {pointClass d z₀})).obj A := by sorry

lemma New.Variety.map_pointClass_eq_sum_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A))
    (s : Finset (W.obj (of k k))) (hs_mem : ∀ y ∈ s, u.app (of k k) y = (constMap x).app (of k k) y)
    (hs_all : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K,
      u.app K y = (constMap x).app K y → ∃ y₀ ∈ s, y = W.map structureMap y₀) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y := by sorry

lemma New.Variety.map_pointClass_app_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (y : W.obj (of k k)) :
    HodgeH.map (freeAb.map u) (pointClass d (u.app (of k k) y)) = pointClass d y := by sorry

lemma New.Variety.map_pointClass_eq_zero_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (z : X.obj (of k k))
    (h_none : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K, u.app K y ≠ (constMap z).app K y) :
    HodgeH.map (freeAb.map u) (pointClass d z) = 0 := by sorry

lemma New.Variety.hodgeTateMap_ne_zero_of_isCoincidenceSet {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {n : ℕ} {O : CommAlg k ⥤ Type 1} [IsSeparatedFunctor O]
    [IsChartCovered n O] (proj : O ⟶ projSpace k n)
    (h_inj : Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map proj)) (n + n)))
    (Q : (projSpace k n).obj (of k k)) (t : Finset (O.obj (of k k)))
    (ht : IsCoincidenceSet (constMap Q) proj t) (c : HodgeH (freeAb.obj O) n)
    (h_class : ∀ y ∈ t, pointClass n y = c) :
    hodgeTateMap n c ≠ 0 := by sorry

lemma New.Variety.isSeparatedFunctor_of_injective {k : Type} [CommRing k] {W X : CommAlg k ⥤ Type 1}
    [hX : IsSeparatedFunctor X] (j : W ⟶ X) (hj : ∀ A : CommAlg k, Function.Injective (j.app A)) :
    IsSeparatedFunctor W := by sorry

lemma New.Variety.exists_map_separating_class {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z₀ : PointsIn Y (of k k)) {T : Set (PointsIn Y (of k k))}
    (hT : T.Finite) :
    ∃ (W : CommAlg k ⥤ Type 1) (j : W ⟶ algPointsOf k R Y),
      hodgeTateMap d (HodgeH.map (freeAb.map j) (pointClass d z₀)) ≠ 0 ∧
      ∀ z ∈ T,
        pointClass d z ≠ pointClass d z₀ → HodgeH.map (freeAb.map j) (pointClass d z) = 0 := by sorry

lemma New.Variety.linearIndepOn_hodgeTateMap_pointClass {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} [hX : HasAtlas d (algPointsOf k R Y)]
    (hE : HasProjEmbedding Y.hom) :
    LinearIndepOn k (hodgeTateMap d) (Set.range (pointClass (X := algPointsOf k R Y) d)) := by sorry

