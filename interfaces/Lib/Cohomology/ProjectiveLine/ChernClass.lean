import Lib.Cohomology.TorsionTheories

noncomputable section

theorem AddMonoidHom.nsmul_comp_mulRight_inv_natCast {G : Type*} [AddCommGroup G] (χ : ℚ →+ G)
    (n : ℕ) [NeZero n] : n • χ.comp (AddMonoidHom.mulRight (n : ℚ)⁻¹) = χ := by sorry

namespace New.Variety

section TateModule

open CategoryTheory AddCommGrpCat Polynomial Module TotalH Function TensorProduct NeZero
  AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

abbrev kummerSeq : ShortComplex (AbFunctor C) :=

  kerComplex
    (M :=
      CategoryTheory.Functor.mk (fun c ↦ of (ℚ →+ (ringOf g ⋙ Gm) c)) fun f ↦
        ofHom (AddMonoidHom.compHom ((ringOf g ⋙ Gm).map f).hom))
    (G := ringOf g ⋙ Gm) {app _ := ofHom (AddMonoidHom.eval 1)}

abbrev tateModule : AbFunctor C := (kummerSeq g).X₁

instance : HasFlatValues (tateModule g) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.ProjectiveLine.ChernClass.35996002._hygCtx._hyg.4", "A", "inst._@.Lib.Cohomology.ProjectiveLine.ChernClass.35996002._hygCtx._hyg.14", "g"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma shortExact_kummerSeq : (kummerSeq g).ShortExact := by sorry

variable [u : InvertsPrime A ℓ]

def compatibleRootsOfUnity :
    {χ : Multiplicative ℚ →* Aˣ //
      χ (Multiplicative.ofAdd 1) = 1 ∧
      (cyclotomic ℓ A).IsRoot (χ (Multiplicative.ofAdd (1 / ℓ)))} :=
  Nonempty.some <| by

    obtain ⟨ζ, hζ⟩ : ∃ ζ : A, (cyclotomic ℓ A).IsRoot ζ :=
      IsAbsIntegrallyClosed.exists_root _ (cyclotomic.monic ℓ A)
        (by simp [natDegree_cyclotomic, pos])
    have hζ_pow : ζ ^ ℓ = 1 := isRoot_of_unity_of_root_cyclotomic (by aesop) hζ
    obtain ⟨χ, hχ⟩ :
        ∃ χ : ℚ →+ Additive Aˣ, χ 1 = Additive.ofMul (Units.ofPowEqOne ζ ℓ hζ_pow (ne ℓ)) :=
      exists_compatible_roots _
    exact ⟨(ℓ • χ).toMultiplicativeLeft, by simp [hχ], by simpa [← map_nsmul, hχ] using hζ⟩

lemma compatibleRootsOfUnity_ofAdd_one :
    (compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd 1) = 1 := by sorry

lemma isRoot_cyclotomic_compatibleRootsOfUnity :
    (cyclotomic ℓ A).IsRoot
      ((compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd (1 / ℓ))) := by sorry

def tateGen : freeAb (onePointFunctor C) ⟶ tateModule g :=

  freeAb.desc
    (fun c _ ↦
      ⟨AddMonoidHom.comp (AddMonoidHom.mk' ULift.up fun _ _ ↦ rfl)
          ((Units.map (algebraMap A (g c).1).1).comp compatibleRootsOfUnity.1).toAdditiveRight,
        Gm.ext.2 ((congrArg (fun x : Aˣ ↦ algebraMap A (g c).1 x)
          compatibleRootsOfUnity_ofAdd_one).trans (map_one _))⟩)
    (by
      intros
      congr
      ext
      exact Gm.ext.2 ((g.map _).1.hom.2 _).symm)

end TateModule

section TateAction

open CategoryTheory AddCommGrpCat Polynomial Module TotalH Function TensorProduct NeZero
  AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S S' P F : AbFunctor C}

private lemma tateModule_apply_inv_mem_rootsOfUnity {c : C} (t : tateModule g c) :
    (t.val (1 / ℓ)).down ∈ rootsOfUnity ℓ ((ringOf g).obj c) := by sorry

private def tateRoot {c : C} {K : Type} [CommRing K] (ψ : (ringOf g).obj c →+* K) :
    tateModule g c →+ Additive (rootsOfUnity ℓ K) :=
  (restrictRootsOfUnity ψ ℓ).toAdditive.comp
    (.mk' (fun t ↦ ⟨(t.val (1 / ℓ)).down, tateModule_apply_inv_mem_rootsOfUnity t⟩) fun _ _ ↦ rfl)

private lemma isPrimitiveRoot_tateRoot_tateGen {c : C} {K : Type} [CommRing K] [IsDomain K]
    (ψ : (ringOf g).obj c →+* K) :
    IsPrimitiveRoot (tateRoot ψ (tateGen g c (.of ⟨⟩))).val ℓ := by sorry

lemma isCohomEquiv_tensorPoint_tateGen (hS : ∀ (c : C) (x : S c), ℓ • x = 0)
    (hF : HasZariskiDescent (ringOf g) F) :
    IsCohomEquiv F (tensorPoint (tateGen g) S) := by sorry

variable (M K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g))
  (T : TotalH (φ ⋙ K.functor) M'.functor)

def TorsionCoeff.tateAction : H ((abTensor.flip.obj (tateModule g)).obj M.functor) M.functor 0 :=
  surjInv (isCohomEquiv_tensorPoint_tateGen M.prime_smul_eq_zero M.zariski_descent 0).2
    (Abelian.Ext.mk₀ (𝟙 ((𝟭 (AbFunctor C)).obj M.functor)))

lemma TorsionCoeff.pullbackAlong_tensorPoint_tateAction :
    pullbackAlong (tensorPoint (tateGen g) M.functor) M.tateAction.toTotalH = homClass
      (𝟙 M.functor) := by sorry

lemma TorsionCoeff.pullbackAlong_tensorPoint_comp_tateAction (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint (tateGen g) S)
      (TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule g)) y)
        M.tateAction.toTotalH) = y := by sorry

lemma TorsionCoeff.tateAction_comm :
    mapThenComp (restrictAlong φ) T K.tateAction.toTotalH =
      TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) T)
        M'.tateAction.toTotalH := by sorry

def TorsionCoeff.mulClass [HasFlatValues S] (ξ : TotalH P (tateModule g)) :
    TotalH S M.functor →+ TotalH ((abTensor.obj S).obj P) M.functor :=
  (ξ.map (abTensor S)).comp.comp (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH)

lemma TorsionCoeff.mulClass_apply [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S M.functor) :
    M.mulClass ξ y = TotalH.comp (TotalH.map (abTensor S) ξ)
      (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y) := by sorry

lemma TorsionCoeff.mulClass_naturality [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S K.functor) :
    mapThenComp (restrictAlong φ) T (K.mulClass ξ y) =
      M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (TotalH.map (restrictAlong φ) ξ)
        (mapThenComp (restrictAlong φ) T y) := by sorry

lemma Theory.mulClass_congr_of_eq_on_zeros [HasFlatValues S] [HasFlatValues S'] (Θ : Theory g)
    (J : IdealFamily (ringOf g)) (ξ : H (relFreeAb J.topLocus) (tateModule g) 2)
    {a a' : S' ⟶ S} (h_agree : ∀ c : C, J.ideal c = ⊥ → a c = a' c) (y : TotalH S Θ.functor) :
    Θ.mulClass ξ.toTotalH (pullbackAlong a y) =
      pullbackAlong (abTensor.map a' (relFreeAb J.topLocus)) (Θ.mulClass ξ.toTotalH y) := by sorry

end TateAction

section LineChernClass

open CategoryTheory AddCommGrpCat Abelian TotalH FreeAbelianGroup Ideal

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

def projLineSetoid (B : Type) [CommRing.{0} B] : Setoid (B × B) where
  r (x y : B × B) := (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)
  iseqv := by grind [Equivalence.mk]

def projLine : PointFunctor where
  obj B := ULift (Quotient (projLineSetoid B))
  map f :=
    ↾fun q ↦ ⟨q.1.map (Prod.map f.hom f.hom) fun x y
      (h : (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)) ↦
        show (1 + f.hom x.1 * f.hom x.2) * f.hom y.2 = f.hom x.2 * (1 + f.hom y.1 * f.hom y.2) by
          simpa using congrArg f.hom h⟩
  map_id _ := by
    ext ⟨⟨⟩⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟨⟩⟩
    rfl

def projLinePow (ι : Type) : PointFunctor where
  obj B := ι → projLine B
  map f := ↾fun q i ↦ projLine.map f (q i)

abbrev testOfPoint (A : Type) [CommRing A] (X : CommRingCat ⥤ Type 1) :
    (ringOf (𝟭 (TestOver A)) ⋙ X).Elements ⥤ TestOver A :=
  elementsProj (ringOf (𝟭 (TestOver A)) ⋙ X) ⋙ 𝟭 (TestOver A)

abbrev projLineAlong : C ⥤ Type 1 := ringOf g ⋙ projLine

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

def unimodularRow : B × B := (1 + q.down.out.1 * q.down.out.2, q.down.out.2)

lemma exists_unit_smul_unimodularRow (x : B × B) :
    ∃ ε : Bˣ, (1 + x.fst * x.snd, x.snd) = ε.val • unimodularRow ⟨⟦x⟧⟩ := by sorry

lemma eq_and_eq_of_smul_unimodularRow_eq {q q' : projLine.obj B} {a b : Bˣ}
    (h_smul : a.val • unimodularRow (B := B) q = b.val • unimodularRow q') :
    a = b ∧ q = q' := by sorry

def rowUnit : FreeAbelianGroup (projLine B) →+ Gm B' :=
  lift fun q : projLine B ↦ ⟨(exists_unit_smul_unimodularRow (q.1.out.map f f)).choose⟩

lemma map_eq_mk_map_out (f : B ⟶ B') (q : projLine B) :
    projLine.map f q = ⟨⟦q.down.out.map f f⟧⟩ := by sorry

lemma unimodularRow_map :
    (unimodularRow q).map f f =
      (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val • unimodularRow (projLine.map f q) := by sorry

lemma add_rowUnit_eq {q' : projLine B'} {a : Bˣ} {b : B'ˣ}
    (h_row : (a.val • unimodularRow q).map f f = b.val • unimodularRow q') :
    Gm.map f ⟨a⟩ + rowUnit f (FreeAbelianGroup.of q) = ⟨b⟩ := by sorry

def affinePt (x : B) : projLine B := ⟨⟦(x - 1, 1)⟧⟩

lemma map_affinePt (x : B) : projLine.map f (affinePt x) = affinePt (f x) := by sorry

lemma isUnit_unimodularRow_affinePt_iff {x : B} :
    IsUnit (unimodularRow (affinePt x)).fst ↔ IsUnit x := by sorry

lemma affinePt_injective : Function.Injective (affinePt (B := B)) := by sorry

lemma affinePt_eq_map (x : B')
    (h_ratio : f (unimodularRow q).fst = f (unimodularRow q).snd * x) :
    affinePt x = projLine.map f q := by sorry

lemma isUnit_fst_unimodularRow_map (h_unit : IsUnit (f (unimodularRow q).fst)) :
    IsUnit (unimodularRow (projLine.map f q)).fst := by sorry

def affineChart : Subfunctor projLine where
  obj _ := {q | IsUnit (unimodularRow q).1}
  map f q h_unit := isUnit_fst_unimodularRow_map f q (IsUnit.map f.hom h_unit)

def basePt : (projLineAlong g).sections :=
  ⟨fun _ : C ↦ affinePt 1, fun {c d : C} (_ : c ⟶ d) ↦ by simp [map_affinePt]⟩

def cocycle : Cocycle (freeAb (projLineAlong g)) (ringOf g ⋙ Gm) where
  component f := ofHom (rowUnit ((ringOf g).map f))
  cocycle_comp _ _ := by

    ext : 2
    symm
    apply add_rowUnit_eq
    erw [← unimodularRow_map, ← unimodularRow_map]
    aesop

private def rowDet (p p' : projLine B) : B :=
  (unimodularRow p).fst * (unimodularRow p').snd - (unimodularRow p).snd * (unimodularRow p').fst

private lemma map_rowDet (p p' : projLine B) :
    f (rowDet p p') = (rowUnit f (.of p + .of p')).down.toMul.val *
      rowDet (projLine.map f p) (projLine.map f p') := by sorry

lemma eq_iff_unimodularRow_fst_mul_snd_eq {p p' : projLine B} :
    p = p' ↔ (unimodularRow p).fst * (unimodularRow p').snd =
      (unimodularRow p).snd * (unimodularRow p').fst := by sorry

end projLine

open projLine

@[irreducible]
def etaClass : H (freeAb (projLineAlong g)) (tateModule g) 2 :=
  (cocycle g).shortExact_extension.extClass.comp (shortExact_kummerSeq g).extClass rfl

abbrev TorsionCoeff.etaTensor (D : Type 1) [Category.{0} D] (φ : D ⥤ TestOver A) (S : AbFunctor D) :
    H (abTensor.flip (φ ⋙ freeAb (projLineAlong (𝟭 (TestOver A)))) S)
      (abTensor.flip (φ ⋙ tateModule (𝟭 (TestOver A))) S) 2 :=
  (exists_isTensorClass (etaClass (𝟭 (TestOver A)))).choose D φ S

lemma TorsionCoeff.isTensorClass_etaTensor :
    IsTensorClass (etaClass (𝟭 (TestOver A))) TorsionCoeff.etaTensor := by sorry

def etaTensorClass (S : AbFunctor C) :
    H (abTensor.flip (freeAb (projLineAlong g)) S) (abTensor.flip (tateModule g) S) 2 :=
  TorsionCoeff.etaTensor C g S

end LineChernClass

section EtaProduct

open CategoryTheory AddCommGrpCat Abelian TotalH FreeAbelianGroup Ideal projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)

lemma etaTensorClass_naturality {S' : AbFunctor C} (y : TotalH S S') :
    comp (map (abTensor.flip (freeAb (projLineAlong g))) y) (etaTensorClass g S').toTotalH =
      comp (etaTensorClass g S).toTotalH (map (abTensor.flip (tateModule g)) y) := by sorry

lemma map_restrictAlong_etaTensorClass :
    map (restrictAlong φ) (etaTensorClass g S).toTotalH =
      (etaTensorClass (φ ⋙ g) (φ ⋙ S)).toTotalH := by sorry

abbrev freeAbSectionMap (q : Y.sections) : freeAb (onePointFunctor C) ⟶ freeAb Y :=
  freeAb.map (sectionMap q)

lemma map_restrictAlong_etaClass :
    map (restrictAlong φ) (etaClass g).toTotalH = (etaClass (φ ⋙ g)).toTotalH := by sorry

lemma etaTensorClass_of_hasFlatValues [HasFlatValues S] :
    (etaTensorClass g S).toTotalH = map (abTensor S) (etaClass g).toTotalH := by sorry

lemma map_etaClass_eq_zero_of_coboundary (b : freeAb Y ⟶ freeAb (projLineAlong g))
    (u : ∀ c : C, Y c → (ringOf g ⋙ Gm) c)
    (h_coboundary : ∀ (c d : C) (f : c ⟶ d) (x : Y c), (ringOf g ⋙ Gm).map f (u c x) =
      (cocycle g).component f (b c (FreeAbelianGroup.of x)) + u d (Y.map f x)) :
    H.map (tateModule g) b 2 (etaClass g) = 0 := by sorry

lemma pullbackAlong_etaClass_eq_zero_of_isUnit (b : Y ⟶ projLineAlong g)
    (h_unit : ∀ (c : C) (x : Y c), IsUnit (unimodularRow (b c x)).fst) :
    pullbackAlong (freeAb.map b) (etaClass g).toTotalH = 0 := by sorry

lemma exists_etaClass_supported_diagonal (q q' : (projLineAlong g).sections) :
    ∃ J : IdealFamily (ringOf g), (∀ c : C, J.ideal c = ⊥ → q.val c = q'.val c) ∧
      ∃ ξ : H (relFreeAb J.topLocus) (tateModule g) 2,
        pullbackAlong (relFreeAb.π J.topLocus) ξ.toTotalH =
          pullbackAlong (freeAbSectionMap q + freeAbSectionMap q') (etaClass g).toTotalH := by sorry

private lemma mapThenComp_eq_comp_map {E E' : Type 1} [Category E] [Category E']
    (Φ : AbFunctor E ⥤ AbFunctor E') [IsExactFunctor Φ] {N F : AbFunctor E} {K : AbFunctor E'}
    (u : TotalH (Φ.obj F) K) (x : TotalH N F) :
    mapThenComp Φ u x = comp (map Φ x) u := by sorry

namespace TorsionCoeff

variable [InvertsPrime A ℓ]
  (M K : TorsionCoeff g) (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.functor) M'.functor)

@[irreducible]
def etaAt : (freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) →+ H M.functor M.functor 2 :=
  AddMonoidHom.mk'
    (fun b ↦ H.map M.functor (tensorPoint b M.functor) 2
      ((etaTensorClass g M.functor).comp M.tateAction rfl))
    fun a b ↦ by
      have h_add : tensorPoint (a + b) M.functor = tensorPoint a M.functor + tensorPoint b
        M.functor := by
        ext
        apply TensorProduct.tmul_add
      simp [H.map, h_add, Ext.mk₀_add]

lemma toTotalH_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b M.functor)
      (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH) := by sorry

lemma comp_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g))
    (y : TotalH S M.functor) :
    comp y (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b S)
      (comp (etaTensorClass g S).toTotalH
        (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y)) := by sorry

lemma etaAt_naturality (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    mapThenComp (restrictAlong φ) T (K.etaAt b).toTotalH =
      comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH := by sorry

private lemma pullbackAlong_tensorPoint_mulClass {S : AbFunctor C} [HasFlatValues S]
    {Q : AbFunctor C} (σ : freeAb (onePointFunctor C) ⟶ Q) (ζ : TotalH Q (tateModule g))
    (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint σ S) (M.mulClass ζ y) =
      pullbackAlong (tensorPoint (𝟙 (freeAb (onePointFunctor C))) S)
        (M.mulClass (pullbackAlong σ ζ) y) := by sorry

lemma mulClass_eq_comp_etaAt [HasFlatValues S] {P : AbFunctor C} (ξ : TotalH P (tateModule g))
    (ρ : freeAb (onePointFunctor C) ⟶ P) {b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)}
    (hξ : pullbackAlong ρ ξ = pullbackAlong b (etaClass g).toTotalH) (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint ρ S) (M.mulClass ξ y) = comp y (M.etaAt b).toTotalH := by sorry

lemma comp_etaAt_basePt [HasFlatValues S] (y : TotalH S M.functor) :
    comp y (M.etaAt (freeAbSectionMap (basePt g))).toTotalH = 0 := by sorry

abbrev cupClass :
    H (M.onElements (X := projLineAlong g)).functor (M.onElements (X := projLineAlong g)).functor
      2 :=
  M.onElements.etaAt (freeAb.map (tautologicalSection (X := projLineAlong g)))

abbrev lineDegree : Bool → ℕ
  | true => 0
  | false => 2

def lineBasis : ∀ i : Bool, H (restrictAlong (elementsProj (projLineAlong g)) M.functor)
    (elementsProj (projLineAlong g) ⋙ M.functor) (lineDegree i)
  | true => Ext.mk₀ (𝟙 (elementsProj (projLineAlong g) ⋙ M.functor))
  | false => M.cupClass

lemma lineBasis_true :
    M.lineBasis true = Ext.mk₀ (𝟙 (elementsProj (projLineAlong g) ⋙ M.functor)) := by sorry

lemma lineBasis_false : M.lineBasis false = M.cupClass := by sorry

def HasLineFormula : Prop := ∀ S : AbFunctor C, IsLerayHirschBasis M.lineBasis S

lemma map_etaAt_onElements (X : C ⥤ Type 1)
    (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    map (restrictAlong (elementsProj X)) (M.etaAt b).toTotalH =
      (M.onElements.etaAt ((elementsProj X).whiskerLeft b)).toTotalH := by sorry

end TorsionCoeff

end EtaProduct

end New.Variety

end
