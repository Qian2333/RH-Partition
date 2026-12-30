import Lib.Cohomology.Hodge.CupProduct
import Lib.General.Geometry.EtaleCharts

noncomputable section

open CategoryTheory Functor Function Module ExteriorAlgebra TrivSqZeroExt CommAlgCat Pi

namespace New.Variety

set_option backward.isDefEq.respectTransparency false

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

def exteriorMap : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=

  letI := Algebra.compHom (ExteriorAlgebra T' M') a
  (ExteriorAlgebra.lift T ⟨⟨(ι T' ∘ₛₗ m).toAddHom, (ι T' ∘ₛₗ m).map_smul'⟩, by simp⟩).toRingHom

@[simp]
lemma exteriorMap_iota (x : M) : exteriorMap m (ι T x) = ι T' (m x) := by sorry

@[simp]
lemma exteriorMap_smul (r : T) (x : ExteriorAlgebra T M) :
    exteriorMap m (r • x) = a r • exteriorMap m x := by sorry

lemma exteriorMap_iotaMulti {d : ℕ} (v : Fin d → M) :
    exteriorMap m (ιMulti T d v) = ιMulti T' d (m ∘ v) := by sorry

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

instance : Category (HodgeTest k) where
  Hom X Y :=
    Σ a : X.baseAlg ⟶ Y.baseAlg,
      (X.Index → X.baseAlg) →ₛₗ[(a.hom : X.baseAlg →+* Y.baseAlg)] Y.Index → Y.baseAlg
  id _ := ⟨𝟙 _, .id⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.toAddHom.comp f.2.toAddHom, by simp⟩

private lemma HodgeTest.id_fst (P : HodgeTest k) : (𝟙 P : P ⟶ P).1 = 𝟙 P.baseAlg := by sorry

private lemma HodgeTest.id_snd_apply (P : HodgeTest k) (x : P.Index → P.baseAlg) :
    (𝟙 P : P ⟶ P).2 x = x := by sorry

private lemma HodgeTest.comp_fst {P Q R : HodgeTest k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).1 = f.1 ≫ g.1 := by sorry

private lemma HodgeTest.comp_snd_apply {P Q R : HodgeTest k} (f : P ⟶ Q) (g : Q ⟶ R)
    (x : P.Index → P.baseAlg) : (f ≫ g).2 x = g.2 (f.2 x) := by sorry

abbrev HodgeTest.withIndex : CommAlg k ⥤ HodgeTest k where
  obj A := ⟨A, ι⟩
  map a := ⟨a, { toFun x := a ∘ x, map_add' := by simp, map_smul' := by aesop }⟩

variable {ι} {A B : CommAlg k} (f : A ⟶ B) (a) (v : ι → M')

def semilinearOfBasis : (ι → T) →ₛₗ[a] M' :=
  ∑ i : ι, LinearMap.toSpanSingleton T' M' (v i) ∘ₛₗ a.toSemilinearMap ∘ₛₗ LinearMap.proj i

@[simp]
lemma semilinearOfBasis_single (i : ι) : semilinearOfBasis a v (single i 1) = v i := by sorry

def HodgeTest.sqZeroExt : HodgeTest k ⥤ CommAlg k where
  obj X := CommAlgCat.of k (TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
  map f :=
    ofHom
      { toFun x := (f.1 x.fst, f.2 x.snd)
        map_one' := by simp [TrivSqZeroExt.ext_iff]
        map_mul' := by simp [TrivSqZeroExt.ext_iff]
        map_zero' := by simp [TrivSqZeroExt.ext_iff]
        map_add' := by simp [TrivSqZeroExt.ext_iff]
        commutes' := by simp [TrivSqZeroExt.ext_iff, Algebra.algebraMap_eq_smul_one] }

def exteriorAlg : HodgeTest k ⥤ AlgCat k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f :=
    AlgCat.ofHom <|
      AlgHom.mk' (exteriorMap f.2) fun r x ↦ by simpa using exteriorMap_smul f.2 (r • 1) x
  map_id X := by
    ext x
    induction x using induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, HodgeTest.id_fst]
    | ι v => simp [HodgeTest.id_snd_apply]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]
  map_comp f g := by
    ext x
    induction x using induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, HodgeTest.comp_fst]
    | ι v => simp [HodgeTest.comp_snd_apply]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]

abbrev hodgeCoeff : AbFunctor (HodgeTest k) :=
  moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat k) (ModuleCat k))

open HodgeTest Comparison H IsLocalization
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

def _root_.CategoryTheory.Functor.mulPairing (Φ : C ⥤ AlgCat k) :
    let F := moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k))
    abTensor F F ⟶ F :=
  { app c := AddCommGrpCat.ofHom (LinearMap.mul' ℤ (ULift (Φ c))).toAddMonoidHom
    naturality _ _ f :=
      addCommGrp_tensor_hom_ext fun _ _ ↦ congrArg ULift.up (map_mul (Φ.map f).1 ..).symm }

abbrev HodgeTest.formBasis {c : HodgeTest k} :
    Basis (Finset c.Index) c.baseAlg (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :=
  (basisFun c.baseAlg c.Index).ExteriorAlgebra

lemma exteriorMap_formBasis (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = single (j i) 1) (s : Finset P.Index) :
    exteriorMap f.2 (P.formBasis s) = Q.formBasis (s.map j.toEmbedding) := by sorry

private lemma HodgeTest.withIndex_map_snd_single (i : ι) :
    ((withIndex ι).map f).2 (single i 1) = single i 1 := by sorry

lemma HodgeTest.repr_withIndex_map (x :
    ExteriorAlgebra ((withIndex ι).obj A).baseAlg
      (((withIndex ι).obj A).Index → ((withIndex ι).obj A).baseAlg))
    (s : Finset ((withIndex ι).obj B).Index) :
    formBasis.repr (exteriorMap ((withIndex ι).map f).2 x) s = f (formBasis.repr x s) := by sorry

abbrev HodgeTest.baseProj (C : HodgeTest k) : sqZeroExt C ⟶ C.baseAlg :=
  ofHom (fstHom k C.baseAlg (C.Index → C.baseAlg))

lemma HodgeTest.hom_ext {f g : P ⟶ Q} (h_ring : f.1 = g.1)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = g.2 (single i 1)) :
    f = g := by sorry

private lemma HodgeTest.snd_sqZeroExt_map_apply (f : P ⟶ Q) (x : sqZeroExt.obj P) :
    (sqZeroExt.map f x).snd = f.2 x.snd := by sorry

private lemma HodgeTest.baseProj_apply (C : HodgeTest k) (x : sqZeroExt.obj C) :
    C.baseProj x = x.fst := by sorry

private lemma HodgeTest.sqZeroExt_map_comp_baseProj (f : P ⟶ Q) :
    sqZeroExt.map f ≫ Q.baseProj = P.baseProj ≫ f.1 := by sorry

abbrev HodgeH (N : CommAlg k ⥤ AddCommGrpCat) (q : ℕ) : Type 2 :=
  H (HodgeTest.sqZeroExt (k := k) ⋙ N) hodgeCoeff q

abbrev HodgeH.map (α : N' ⟶ N) : HodgeH N q →ₗ[k] HodgeH N' q :=
  mapₗ k hodgeCoeff (whiskerLeft HodgeTest.sqZeroExt α) q

def HodgeTest.scaleModule (F : HodgeTest k ⥤ C) : F ⟶ F :=
  whiskerRight
    ({ app _ := ⟨𝟙 _, t • LinearMap.id⟩
       naturality X Y f := by
         refine hom_ext rfl fun i ↦ ?_

         have h_smul : f.2 ((t • (1 : X.baseAlg)) • single i 1) = f.1 (t • 1) • f.2 (single i 1) :=
           f.2.map_smulₛₗ (t • 1) (single i 1)
         simpa [comp_snd_apply] using h_smul.symm } :
      𝟭 (HodgeTest k) ⟶ 𝟭 (HodgeTest k))
    F

abbrev HodgeH.scale : HodgeH N q →+ HodgeH N q :=
  H.map hodgeCoeff (HodgeTest.scaleModule t (HodgeTest.sqZeroExt ⋙ N)) q

lemma HodgeTest.existsUnique_lift_away (g : A) (h_loc : (Submonoid.powers g).IsLocalizationMap f)
    (Z : HodgeTest k) (φ : (withIndex ι).obj A ⟶ Z) (hg : IsUnit (φ.1 g)) :
    ∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ := by sorry

variable {E : Type} [CommRing E] [Algebra E k] {N N' : AbFunctor (CommAlg E)}

def HodgeTest.baseComparison : Comparison (hodgeCoeff (k := E)) (hodgeCoeff (k := k)) where
  functor :=
          { obj X := ⟨(restrictAlg E k).obj X.baseAlg, X.Index⟩
            map f := ⟨(restrictAlg E k).map f.1, f.2⟩ }
  coeffHom := by apply 𝟙

def HodgeH.baseChange : HodgeH N q →+ HodgeH (restrictAlg E k ⋙ N) q :=
  baseComparison.pull (whiskerRight (𝟙 (HodgeTest.sqZeroExt ⋙ restrictAlg E k)) N) q

@[simp]
lemma HodgeH.baseChange_map (α : N' ⟶ N) (x : HodgeH N q) :
    baseChange (k := k) (map α x) = map (whiskerLeft (restrictAlg E k) α) x.baseChange := by sorry

variable {k : Type} [Field k] {d : ℕ} {X : CommAlg k ⥤ Type 1} (a : EtaleChart (k := k) d X)

private lemma EtaleChart.existsUnique_univPoint :
    ∃! u : a.coordRing ⟶ HodgeTest.sqZeroExt.obj ⟨a.coordRing, Fin d⟩,
      u ≫ baseProj ⟨a.coordRing, Fin d⟩ = 𝟙 a.coordRing ∧
        ∀ i : Fin d, u (a.coordinate i) = (a.coordinate i, single i 1) := by sorry

def EtaleChart.univPoint : a.coordRing ⟶ HodgeTest.sqZeroExt.obj ⟨a.coordRing, Fin d⟩ :=
  (EtaleChart.existsUnique_univPoint a).exists.choose

private lemma EtaleChart.univPoint_comp_baseProj :
    a.univPoint ≫ baseProj ⟨a.coordRing, Fin d⟩ = 𝟙 a.coordRing := by sorry

private lemma EtaleChart.univPoint_coordinate (i : Fin d) :
    a.univPoint (a.coordinate i) = (a.coordinate i, single i 1) := by sorry

lemma EtaleChart.leftInverse_fst_univPoint : LeftInverse fst a.univPoint := by sorry

lemma EtaleChart.bijective_pointMap_univPoint (c : HodgeTest k) :
    Bijective (pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨a.univPoint⟩ c) := by sorry

lemma EtaleChart.exists_univPoint :
    ∃ u : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨a.coordRing, Fin d⟩,
      LeftInverse fst u ∧
        AllBijective fun c : HodgeTest k ↦
          pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨u⟩ c := by sorry

instance [CharZero k] (F : C ⥤ ModuleCat k) : HasFlatValues (moduleCoeff (k := k) (C := C) F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Hodge.Site.969805861._hygCtx._hyg.75", "k", "inst._@.Lib.Cohomology.Hodge.Site.969805861._hygCtx._hyg.101", "inst._@.Lib.Cohomology.Hodge.Site.969805861._hygCtx._hyg.117", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Variety

end
