import Lib.Cohomology.Hodge.FixedPointFormula
import Lib.Cohomology.PointClass.ProjectiveSpace
import Lib.Cohomology.ProjectiveLine.TiltedLineFormula
import Lib.PadicComparison.HodgeTate.Map

noncomputable section

section KummerSymbol

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open CategoryTheory AddCommGrpCat TotalH thickeningOver

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

lemma isUnit_of_unimodular_one {A : CommAlg k} (v : (unimodular (d := 1)).toFunctor.obj A) :
    IsUnit (v.val.down 0) := by sorry

def Gm.ofCoord :
    freeAb (unimodular (k := k) (d := 1)).toFunctor ⟶ forget₂ (CommAlg k) CommRingCat ⋙ Gm :=
  freeAb.desc (fun _ v ↦ ⟨(isUnit_of_unimodular_one v).unit⟩) fun _ _ _ _ ↦ ext.2 rfl

def thickeningOver.oneSubMu :
    genericCoeff ⟶ thickeningOver ⋙ forget₂ (CommAlg k) CommRingCat ⋙ Gm where
  app c :=
    uliftFunctor.map <| ofHom <| MonoidHom.toAdditiveRight <| MonoidHom.toHomUnits
      { toFun t := 1 - mulMu c t.toAdd
        map_one' := by simp

        map_mul' := by simp [mul_sub, ← mulMu_proj_mul, proj_mulMu, sub_sub] }
  naturality c d f := by
    refine ext fun t ↦ Gm.ext.2 (.symm ?_)
    change thickeningOver.map f (1 - mulMu c t.1) = 1 - mulMu d (genericOver.map f t.1)
    rw [map_sub, map_one, map_mulMu]

lemma thickeningOver.shortExact_oneSubMu :
    ∃ w : oneSubMu ≫ Functor.whiskerRight proj (forget₂ (CommAlg k) CommRingCat ⋙ Gm) = 0,
      ShortComplex.ShortExact
        ⟨oneSubMu, Functor.whiskerRight proj (forget₂ (CommAlg k) CommRingCat ⋙ Gm), w⟩ := by sorry

private lemma pull_mk₀_comp_contractionPow_one_eq_pull_extClass_oneSubMu
    (ω : HodgeTest.sqZeroExt ⋙ freeAb.obj (unimodular (k := k) (d := 1)).toFunctor ⟶ hodgeCoeff)
    (hω : ∀ (c : HodgeTest k)
        (v : (unimodular (k := k) (d := 1)).toFunctor.obj (HodgeTest.sqZeroExt.obj c)),
      ∃ w : c.Index → c.baseAlg, (v.val.down 0).fst • w = (v.val.down 0).snd ∧
        ω.app c (FreeAbelianGroup.of v) = ⟨ExteriorAlgebra.ι c.baseAlg w⟩) :
    comp
        ((Comparison.restrict HodgeTatePair.toHodgeTest hodgeCoeff).pull
          (Functor.whiskerRight HodgeTatePair.toSqZero
            (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 0 (.mk₀ ω)).toTotalH
        (HodgeTatePair.contractionPow 1) =
      ((Comparison.restrict HodgeTatePair.toTest genericCoeff).pull
        (Functor.whiskerRight HodgeTatePair.toGeneric
          (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 1
        (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
          shortExact_oneSubMu.2.extClass)).toTotalH := by sorry

lemma hodgeTateMap_symbolClass :
    hodgeTateMap 1 symbolClass =
      restrictToPairs
        (relFreeAb.shortExact unimodular
          |>.2
          |>.map_of_exact (restrictAlong genericOver)
          |>.extClass.comp
            (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
              shortExact_oneSubMu.2.extClass)
            rfl) := by sorry

end New.Variety

end KummerSymbol

section LinePointClass

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open CategoryTheory MvPolynomial TotalH PadicTest Period PerfectLine thickeningOver CommAlgCat
  WittVector Functor freeAb NNRat

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

lemma thickeningOver.teichmullerLift_epsTilt (c : PadicTest) :
    teichmullerLift c (algebraMap OFlat (tilt.obj c) Period.epsTilt) = 1 + mulMu c 1 := by sorry

lemma pairRestrictBijective_relFreeAb_of_isOpenSubfunctor {V : CommAlg k ⥤ Type 1}
    {U : Subfunctor V} [hV : IsChartCovered 1 V] (hU : IsOpenSubfunctor U) :
    PairRestrictBijective (relFreeAb U) := by sorry

lemma projSpace.cutsOutLocus_stdChart_zero_X :
    CutsOutLocus (projSpace k 1) (ComesFromPoints {affinePoint 0 0}) (stdChart k 1 0).point X := by sorry

lemma projSpace.relFreeAb_mk_stdChart_one_eq_zero (A : CommAlg k)
    (ψ : (stdChart k 1 1).coordRing ⟶ A) :
    relFreeAb.mk (offPoints {affinePoint 0 0})
      ((projSpace k 1).map ψ (stdChart k 1 1).point) = 0 := by sorry

lemma projSpace.exists_relative_point_class :
    ∃ ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2,
      hodgeTateMap 1 (pointClass 1 (affinePoint (k := k) (d := 1) 0 0)) =
        restrictToPairs
          (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
            2 ξT) ∧
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2
          (relFreeAb.shortExact (unimodular (k := k) (d := 1))
            |>.2
            |>.map_of_exact (restrictAlong genericOver)
            |>.extClass.comp
              (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
                shortExact_oneSubMu.2.extClass)
              rfl) := by sorry

private lemma thickeningOver.teichmullerLift_map {c d : PadicTest} (f : c ⟶ d) (x : tilt.obj c) :
    teichmullerLift d (tilt.map f x) = thickeningOver.map f (teichmullerLift c x) := by sorry

def teichmullerCoordinate : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ thickeningOver ⋙ affineSpace k 1 :=
  ⟨fun c ↦ ↾fun t ↦ ⟨fun _ ↦ teichmullerLift c (t.down.hom (.single 1 1))⟩, fun c d f ↦ by
    ext t
    exact congrArg (fun b ↦ ULift.up fun (_ : Fin 1) ↦ b) (teichmullerLift_map f _)⟩

lemma teichmullerCoordinate_mul_inv (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt c) :
    (teichmullerCoordinate (k := k) c ⟨discToTorus coeHom ≫ t⟩).down 0 *
      (teichmullerCoordinate (k := k) c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1 := by sorry

lemma teichmullerCoordinate_comp_proj_charTwist (c : PadicTest) (i : Bool)
    (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c) :
    (teichmullerCoordinate ≫ whiskerRight proj (affineSpace k 1)) c
        ⟨charTwist epsPow (cond i coeHom (-coeHom)) ≫ t.down⟩ =
      (teichmullerCoordinate ≫ whiskerRight proj (affineSpace k 1)) c t := by sorry

lemma exists_teichmuller_coordinate :
    ∃ A : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ thickeningOver ⋙ affineSpace k 1,

      (∀ (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        A c t = ⟨fun (_ : Fin 1) ↦ teichmullerLift c (t.down.hom (AddMonoidAlgebra.single 1 1))⟩) ∧

      (∀ (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt c),
        (A c ⟨discToTorus coeHom ≫ t⟩).down 0 * (A c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1) ∧

      ∀ (c : PadicTest) (i : Bool) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        (A ≫ whiskerRight proj (affineSpace k 1)) c
            ⟨charTwist epsPow (cond i coeHom (-coeHom)) ≫ t.down⟩ =
          (A ≫ whiskerRight proj (affineSpace k 1)) c t := by sorry

lemma pullbackAlong_tensorPoint_comp_eq_self {N F : AbFunctor PadicTest} [HasFlatValues F]
    (x : TotalH N F) {one : freeAb (onePointFunctor PadicTest) ⟶ F} {mult : abTensor F F ⟶ F}
    (h_unit : tensorPoint one F ≫ mult = 𝟙 F) :
    pullbackAlong (tensorPoint one N)
      (TotalH.comp (TotalH.map (abTensor.flip F) x) (TotalH.homClass mult)) = x := by sorry

private def unitsExtClass :
    H (genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))) genericCoeff 2 :=
  ((relFreeAb.shortExact (unimodular (k := k) (d := 1))).2.map_of_exact
      (restrictAlong genericOver)).extClass.comp
    (H.map _ (genericOver.whiskerLeft Gm.ofCoord) 1 shortExact_oneSubMu.2.extClass) rfl

private lemma projSpace.map_unitsExtClass_eq_map_of_comp_eq {B : AbFunctor PadicTest}
    {s : relFreeAb (unimodular (k := k) (d := 1)) ⟶
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point))}
    (h_section : s ≫ relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le =
      𝟙 (relFreeAb (unimodular (d := 1))))
    {ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2}
    (h_compare :
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2 unitsExtClass)
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1)}
    (hj' : j' ≫ genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})) =
      j ≫ genericOver.whiskerLeft (s ≫ relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) :
    H.map genericCoeff j 2 unitsExtClass =
      H.map genericCoeff j' 2
        (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
          2 ξT) := by sorry

private lemma projSpace.exists_map_eq_map_of_isTodaCancellation
    (A : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ thickeningOver ⋙ affineSpace k 1)
    (hA_inv : ∀ (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt c),
      (A c ⟨discToTorus coeHom ≫ t⟩).down 0 * (A c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1)
    (hA_twist :
      ∀ (c : PadicTest) (i : ULift.{1} Bool) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        (A ≫ whiskerRight proj (affineSpace k 1)) c ⟨discTwist epsPow i ≫ t.down⟩ =
          (A ≫ whiskerRight proj (affineSpace k 1)) c t)
    {B K Z₀ : AbFunctor PadicTest} {ε : Z₀ ⟶ genericCoeff} {y : Z₀ ⟶ K} {ω : TotalH B K}
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    (h_toda : IsTodaCancellation gluing (oneSub (discTwist epsPow))
      ((projFirst ≫ freeAb.map (A ≫ whiskerRight proj (affineSpace k 1))) ≫
        genericOver.whiskerLeft (relFreeAb.π unimodular))
      unitsExtClass ε j y ω)
    (ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2)
    (h_compare :
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2 unitsExtClass) :
    ∃ j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1),
      H.map genericCoeff j 2 unitsExtClass =
        H.map genericCoeff j' 2
          (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
            2 ξT) := by sorry

private lemma eq_zero_of_cup_eq_zero_of_isTodaCancellation {B K : AbFunctor PadicTest}
    {q : freeAb twoDiscs ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {ε : freeAb (onePointFunctor PadicTest) ⟶ genericCoeff}
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {y : freeAb (onePointFunctor PadicTest) ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation gluing (oneSub (discTwist epsPow)) q unitsExtClass ε j y ω)
    (h_unit :
      tensorPoint ε genericCoeff ≫
          (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing =
        𝟙 genericCoeff)
    {η : H (genericOver ⋙ freeAb.obj (projSpace k 1)) genericCoeff 2}
    {j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1)}
    (h_pull : H.map genericCoeff j 2 unitsExtClass = H.map genericCoeff j' 2 η)
    {N : AbFunctor PadicTest} [HasFlatValues N] {n : ℕ} (x : H N genericCoeff n)
    (hx : cup (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing x η (add_comm 2 n) =
      0) :
    x = 0 := by sorry

lemma projSpace.exists_hodgeTateMap_pointClass_line :
    ∃ η : H (genericOver ⋙ freeAb.obj (projSpace k 1)) genericCoeff 2,

    hodgeTateMap 1 (pointClass 1 (affinePoint (k := k) (d := 1) 0 0)) = restrictToPairs η ∧

    ∀ {N : AbFunctor PadicTest} {n : ℕ} [HasFlatValues N] (x : H N genericCoeff n),
      cup (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing x η (add_comm 2 n) = 0 →
        x = 0 := by sorry

end New.Variety

end LinePointClass

section ProjectivePointClass

open CategoryTheory Finset CartesianMonoidalCategory CommAlgCat Fin Polynomial

set_option backward.isDefEq.respectTransparency false

lemma New.Variety.projSpace.pointClass_eq_pointClass_affinePoint {k : Type} [Field k] [CharZero k]
    {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    pointClass d z = pointClass d (affinePoint 0 0 : (projSpace k d).obj (of k k)) := by sorry

lemma New.Variety.hodgeTateMap_pointClass_eq_zero_of_ne {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {d l : ℕ}
    {X : CommAlg k ⥤ Type 1} [hX : HasAtlas d X] (z : X.obj (of k k)) (hl : l ≠ d) :
    hodgeTateMap l (pointClass (X := X) d z) = 0 := by sorry

lemma New.Variety.projSpace.exists_map_pointClass_eq_nsmul_map_cup {k : Type} [Field k] [CharZero k]
    {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    ∃ n ≠ (0 : ℕ),
      HodgeH.map (freeAb.map (lineProductMap k d)) (pointClass (d + 1) (affinePoint 0 0)) =
        n •
          HodgeH.map (freeAb.prod (projSpace k d) (projSpace k 1))
            (cup (exteriorAlg (k := k)).mulPairing (pointClass d z) (pointClass 1 (affinePoint 0 0))
              (add_comm 1 d)) := by sorry

seal CategoryTheory.Abelian.Ext in

lemma New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    hodgeTateMap d (pointClass d z) ≠ 0 := by sorry

end ProjectivePointClass

end
