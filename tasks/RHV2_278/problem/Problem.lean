import Lib.Adelic.Unitary.Defs
import Lib.Cohomology.Hodge.DiagonalClass
import Lib.Cohomology.Hodge.Kunneth
import Lib.General.Algebra.MultivariatePolynomials

namespace New.Variety

section IsolatedCoincidences

open CategoryTheory Ideal CommAlgCat Algebra TrivSqZeroExt Matrix Set SqZeroExt NatTrans DualNumber
  Module

variable {k E : Type} {d : ℕ} [Field k] {W X : CommAlg k ⥤ Type 1} [Field E] [Algebra E k]

abbrev ConstIfCoincident (u c : W ⟶ X) (x : W.obj (CommAlgCat.of k k[ε])) : Prop :=
  c.app (CommAlgCat.of k k[ε]) x = u.app (CommAlgCat.of k k[ε]) x →
    x = W.map (SqZeroExt.fst ≫ structureMap) x

def IsCoincidenceSet (u c : W ⟶ X) (s : Finset (W.obj (CommAlgCat.of k k))) : Prop :=
  (∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x) ∧
  (∀ w ∈ s, c.app (CommAlgCat.of k k) w = u.app (CommAlgCat.of k k) w) ∧
  ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
    ∃ w ∈ s, x = W.map structureMap w

lemma exists_isCoincidenceSet (u c : W ⟶ X) [IsAlgClosed k] [hX : IsSeparatedFunctor X]
    (h_red : ∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x)
    {ι : Sort*} [Finite ι] (a : ι → EtaleChart d W)
    (h_cover : ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ i : ι, x ∈ (a i).locus.obj K) :
    ∃ s : Finset (W.obj (CommAlgCat.of k k)), IsCoincidenceSet u c s := by sorry

def HasJacobianRatio {X : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg E k ⋙ X) (d : ℕ) (t n : k)
    (w : W.obj (CommAlgCat.of k k)) : Prop :=
  ∀ A : EtaleChart d X,
    c.app (CommAlgCat.of k k) w ∈ A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)) →
    let ξ (γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])) (i : Fin d) : k :=
      (γ (A.coordinate i)).snd
    ∃ N : Matrix (Fin d) (Fin d) k, N.det = n ∧
      ∀ (v : W.obj (CommAlgCat.of k k[ε]))
        (α γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
        W.map SqZeroExt.fst v = w →
        X.map α A.point = u.app (CommAlgCat.of k k[ε]) v →
        X.map γ A.point = c.app (CommAlgCat.of k k[ε]) v →
        t • ξ α - ξ γ = N *ᵥ (ξ α - ξ γ)

abbrev jetTangent {T : FGModuleCat k} (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (φ : T) : W.obj (CommAlgCat.of k k[ε]) :=
  W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T φ))) v

lemma EtaleChart.tangent_mem_range_of_jet {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    (∀ w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]),
      (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v →
        w ∈ range (jetTangent v)) ∧
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by sorry

lemma EtaleChart.mem_range_jetTangent_of_injective {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v))
    (w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]))
    (hw : (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v) :
    w ∈ range (jetTangent v) := by sorry

lemma EtaleChart.exists_linearEquiv_coordinate_jetTangent {X : CommAlg E ⥤ Type 1}
    (A : EtaleChart d X) {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by sorry

lemma IsTangentPoly.hasJacobianRatio_eval_div {X : CommAlg E ⥤ Type 1}
    {c u : W ⟶ restrictAlg E k ⋙ X} {w : W.obj (CommAlgCat.of k k)} {P : Polynomial k}
    (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W) (hP_one : P.eval 1 ≠ 0) (t : k) :
    HasJacobianRatio u c d t (P.eval t / P.eval 1) w := by sorry

lemma IsTangentPoly.constIfCoincident {c u : W ⟶ X} {w : W.obj (CommAlgCat.of k k)}
    {P : Polynomial k} (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W)
    (hP_one : P.eval 1 ≠ 0) {x : W.obj (CommAlgCat.of k k[ε])} (hx : W.map SqZeroExt.fst x = w) :
    ConstIfCoincident u c x := by sorry

end IsolatedCoincidences

section FixedPointFormula

open CategoryTheory MonoidalCategory CartesianMonoidalCategory RingHom Ideal TrivSqZeroExt
  CommAlgCat Abelian.Ext H HodgeTest Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

def scaledGraph (t : k) (u c : W ⟶ X) : sqZeroExt ⋙ W ⟶ sqZeroExt ⋙ X ⊗ sqZeroExt ⋙ X :=
  CartesianMonoidalCategory.lift (scaleModule t (HodgeTest.sqZeroExt ⋙ W) ≫ sqZeroExt.whiskerLeft u)
    (sqZeroExt.whiskerLeft c)

def constMap (z : X (of k k)) : W ⟶ X where
  app A := ↾fun _ ↦ X.map structureMap z

omit [CharZero k] in

lemma symbolClass_baseChange {E : Type} [Field E] [CharZero E] [Algebra k E] :
    (symbolClass (k := k) (d := d)).baseChange (k := E) = symbolClass := by sorry

omit [CharZero k] in

lemma preimage_lift_le_preimage_scaledGraph (t : k) (u c : W ⟶ X) {U : Subfunctor (X ⊗ X)}
    (hU : IsOpenSubfunctor U) :
    (U.preimage (CartesianMonoidalCategory.lift u c)).whisker HodgeTest.sqZeroExt ≤
      (U.whisker HodgeTest.sqZeroExt).preimage (scaledGraph t u c) := by sorry

omit [CharZero k] in

lemma ker_le_of_cuts_out_coincidences {u c : W ⟶ X} {s : Finset (W.obj (of k k))}
    (hs : IsCoincidenceSet u c s) (a : EtaleChart d W) (ζ : a.coordRing ⟶ of k k)
    (hw : W.map ζ a.point ∈ s)
    (ha_off : a.point ∈ (offPoints (s \ {W.map ζ a.point} : Set (W.obj (of k k)))).obj a.coordRing)
    {I : Ideal a.coordRing}
    (h_cut : ∀ {C : CommAlg k} (α : a.coordRing ⟶ C),
      I ≤ ker α.hom ↔ c.app C (W.map α a.point) = u.app C (W.map α a.point)) :
    ker ζ.hom ≤ I := by sorry

omit [CharZero k] in

private lemma map_comp_map_point_eq_app_map_of_map_point_eq {E : Type} [Field E] [Algebra k E]
    {W : CommAlg E ⥤ Type 1} {A : EtaleChart d X} {v : W ⟶ restrictAlg k E ⋙ X} {B C : CommAlg E}
    {χ : A.coordRing ⟶ (restrictAlg k E).obj B} {y : W.obj B}
    (h_map : X.map χ A.point = v.app B y) (α : B ⟶ C) :
    X.map (χ ≫ (restrictAlg k E).map α) A.point = v.app C (W.map α y) := by sorry

omit [CharZero k] in

private lemma offPoints_whisker_le_preimage_scaledGraph [IsSeparatedFunctor X] {E : Type} [Field E]
    [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg k E ⋙ X)
    (s : Finset (W.obj (of E E))) (t : E)
    (h_field : ∀ K : CommAlg E, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ w ∈ s, x = W.map structureMap w) :
    (offPoints (s : Set (W.obj (of E E)))).whisker sqZeroExt ≤
      (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt).preimage
        (scaledGraph t u c) := by sorry

omit [CharZero k] in

private lemma apply_tangent_sub_sum_eq_zero {E : Type} [Field E] [Algebra k E]
    {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X} {t : E} {A : EtaleChart d X}
    {a : EtaleChart d W} {ζ : a.coordRing ⟶ of E E}
    {φ ψ : A.coordRing ⟶ (restrictAlg k E).obj a.coordRing}
    (hφ : X.map φ A.point = u.app a.coordRing a.point)
    (hψ : X.map ψ A.point = c.app a.coordRing a.point) {f : Fin d → a.coordRing}
    (hf : f = (φ ∘ A.coordinate : Fin d → a.coordRing) - (ψ ∘ A.coordinate : Fin d → a.coordRing))
    (ν : a.coordRing ⟶ sqZeroExt.obj (⟨a.coordRing, Fin d⟩ : HodgeTest E))
    (ν_fst : Function.LeftInverse TrivSqZeroExt.fst ν) {Q : Matrix (Fin d) (Fin d) E}
    (hQ_tan : ∀ (v : W.obj (of E (DualNumber E)))
      (α γ : A.coordRing ⟶ (restrictAlg k E).obj (of E (DualNumber E))),
      W.map SqZeroExt.fst v = W.map ζ a.point → X.map α A.point = u.app (of E (DualNumber E)) v →
        X.map γ A.point = c.app (of E (DualNumber E)) v →
          t • (fun i : Fin d ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin d ↦ (γ (A.coordinate i)).snd) =
            Q.mulVec ((fun i : Fin d ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin d ↦ (γ (A.coordinate i)).snd)))
    (i j : Fin d) :
    ζ (t • (ν (φ (A.coordinate i))).snd j - (ν (ψ (A.coordinate i))).snd j -
      ∑ l : Fin d, Q.map (algebraMap E a.coordRing) i l * (ν (f l)).snd j) = 0 := by sorry

private lemma map_pointMap_map_scaledGraph_eq_smul_symbolClass [IsSeparatedFunctor X] {E : Type}
    [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X}
    {s : Finset (W.obj (of E E))} {t m : E} {δ : HodgeH (relFreeAb (offDiagonal X)) d}
    {A : EtaleChart d X} {O : Subfunctor (X ⊗ X)} (hO : IsOpenSubfunctor O)
    (h_near : IsDiagonalSymbolOn δ A O)
    (off_le : (offPoints (s : Set (W.obj (of E E)))).whisker sqZeroExt ≤
      (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt).preimage (scaledGraph t u c))
    {a : EtaleChart d W} {ζ : a.coordRing ⟶ of E E}
    (ha_O : a.point ∈
      ((O.whisker (restrictAlg k E)).preimage (CartesianMonoidalCategory.lift u c)).obj a.coordRing)
    {φ ψ : A.coordRing ⟶ (restrictAlg k E).obj a.coordRing}
    (hφ : X.map φ A.point = u.app a.coordRing a.point)
    (hψ : X.map ψ A.point = c.app a.coordRing a.point) {f : Fin d → a.coordRing}
    (hf : f = (φ ∘ A.coordinate : Fin d → a.coordRing) - (ψ ∘ A.coordinate : Fin d → a.coordRing))
    (ker_le : ker ζ.hom ≤ span (.range f))
    (f_cut : CutsOutLocus W (ComesFromPoints {W.map ζ a.point}) a.point f)
    (V_le : (offPoints {W.map ζ a.point}).preimage (pointMap a.point) ≤
      (offPoints (s : Set (W.obj (of E E)))).preimage (pointMap a.point))
    (hJ : HasJacobianRatio u c d t m (W.map ζ a.point))
    (hc_mem_O : (c.app (of E E) (W.map ζ a.point), c.app (of E E) (W.map ζ a.point)) ∈
      O.obj ((restrictAlg k E).obj (of E E))) :
    HodgeH.map (relFreeAb.map (pointMap a.point) V_le)
        (H.map hodgeCoeff ((relFreeAb.map (scaledGraph t u c) off_le :) :
          sqZeroExt ⋙ relFreeAb (offPoints (s : Set (W.obj (of E E)))) ⟶
            sqZeroExt ⋙ restrictAlg k E ⋙ relFreeAb (offDiagonal X)) d δ.baseChange) =
      m • HodgeH.map (relFreeAb.map (U := unimodular) (pointMap (A := a.coordRing) ⟨f⟩)
        f_cut.preimage_fieldLocus_not.le) symbolClass := by sorry

lemma exists_diagonal_local_terms (hX : HasAtlas d X) :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d,
      ∀ {E : Type} [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1}
        [IsSeparatedFunctor W] [IsChartCovered d W] (u c : W ⟶ restrictAlg k E ⋙ X)
        (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E),
        IsCoincidenceSet u c s → (∀ w ∈ s, HasJacobianRatio u c d t (n w) w) →

          (∃ ξ : HodgeH (relFreeAb (offPoints s)) d, IsPointSum s n ξ) ∧

          H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d δ.baseChange =
            ∑ w ∈ s, n w • pointClass d w := by sorry

lemma exists_diagonal_map_scaledGraph_eq_sum_pointClass (hX : HasAtlas d X) :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d,
      ∀ {E : Type} [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1}
        [IsSeparatedFunctor W] [IsChartCovered d W] (u c : W ⟶ restrictAlg k E ⋙ X)
        (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E),
        IsCoincidenceSet u c s → (∀ w ∈ s, HasJacobianRatio u c d t (n w) w) →
          H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d δ.baseChange =
            ∑ w ∈ s, n w • pointClass d w := by sorry

lemma exists_diagonal_pointClass [hX : HasAtlas d X] :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d, ∀ z : X.obj (of k k),

      (∃ ξ : HodgeH (relFreeAb (offPoints {z})) d, IsPointSum {z} 1 ξ) ∧

      HodgeH.map (freeAb.map (lift (constMap z) (𝟙 X))) δ = pointClass d z ∧

      ∀ {W : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] (u : W ⟶ X)
        (s : Finset (W.obj (of k k))), IsCoincidenceSet (constMap z) u s →
          HodgeH.map (freeAb.map u) (pointClass d z) = ∑ w ∈ s, pointClass d w := by sorry

lemma exists_isPointSum_singleton [HasAtlas d X] (z : X.obj (of k k)) :
    ∃ ξ : HodgeH (relFreeAb (offPoints {z})) d, IsPointSum {z} 1 ξ := by sorry

private lemma exists_map_lift_constMap_eq_pointClass [HasAtlas d X] :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d, ∀ z : X.obj (of k k),
      HodgeH.map (freeAb.map (lift (constMap z) (𝟙 X))) δ = pointClass d z := by sorry

lemma map_pointClass_eq_sum_of_isCoincidenceSet [HasAtlas d X] {z : X.obj (of k k)}
    {W : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] (u : W ⟶ X)
    (s : Finset (W.obj (of k k))) (hs : IsCoincidenceSet (constMap z) u s) :
    HodgeH.map (freeAb.map u) (pointClass d z) = ∑ w ∈ s, pointClass d w := by sorry

omit [CharZero k] in

lemma map_constMap_eq_of_forall_affine_eq {z z' : X.obj (of k k)}
    (h_val : ∀ g : X ⟶ affineSpace k 1, (g (of k k) z).down 0 = (g (of k k) z').down 0)
    {a : ℕ} (x : HodgeH (freeAb.obj X) a) :
    H.map hodgeCoeff (freeAb.map
        (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) z))) a x =
      H.map hodgeCoeff (freeAb.map
        (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) z'))) a x := by sorry

lemma pointClass_eq_of_functions_eq [HasAtlas d X] {z z' : X.obj (of k k)}
    (h_val : ∀ g : X ⟶ affineSpace k 1, (g (of k k) z).down 0 = (g (of k k) z').down 0) :
    pointClass d z = pointClass d z' := by sorry

end FixedPointFormula

end New.Variety

section PointClassProduct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor New.Variety.relFreeAb

set_option backward.isDefEq.respectTransparency false

lemma New.Variety.pull_cup_along_pair {k : Type} [Field k] [CharZero k] {d : ℕ} {R : CommAlg k}
    {X Y : CommAlg k ⥤ Type 1} {U : Subfunctor X} {W : Subfunctor Y} {T S : Subfunctor (reprBy R)}
    (s : X.obj R) (t : Y.obj R) (hT : T ≤ U.preimage (pointMap s))
    (hS : S ≤ W.preimage (pointMap t)) (x : HodgeH (relFreeAb U) d) (y : HodgeH (relFreeAb W) 1) :
    HodgeH.map (relFreeAb.map (pointMap (Y := X ⊗ Y) (A := R) (s, t)) (sup_le_sup hT hS))
        (HodgeH.map (relFreeAb.prod U W) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)) =
      HodgeH.map (relFreeAb.map (lift (𝟙 (reprBy R)) (𝟙 (reprBy R))) le_rfl ≫ relFreeAb.prod T S)
        (cup exteriorAlg.mulPairing (x.map (relFreeAb.map (pointMap s) hT))
          (y.map (relFreeAb.map (pointMap t) hS)) (add_comm 1 d) :) := by sorry

lemma New.Variety.IsPointSum.cup_pointClass {k : Type} [Field k] [CharZero k] {d : ℕ}
    {X Y : CommAlg k ⥤ Type 1} [HasAtlas d X] [HasAtlas 1 Y] (z : (X ⊗ Y).obj (CommAlgCat.of k k)) :
    HodgeH.map (freeAb.prod X Y)
        (cup (exteriorAlg (k := k)).mulPairing (pointClass d z.1) (pointClass 1 z.2)
          (add_comm 1 d)) =
      pointClass (d + 1) z := by sorry

end PointClassProduct
