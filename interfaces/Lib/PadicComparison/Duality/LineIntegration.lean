import Lib.Cohomology.ProjectiveLine.ChernClass

noncomputable section

namespace New.Variety

section MovingKernel

open CategoryTheory Fin TotalH

variable {C : Type 1} [Category C] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} {d : ℕ}

def projLinePow.component {ι : Type} (q : (ringOf g ⋙ projLinePow ι).sections) (i : ι) :
    (projLineAlong g).sections :=
  ⟨fun c ↦ q.val c i, fun f ↦ congrFun (q.property f) i⟩

section AtSection

variable (Θ : Theory g)

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))
  (q : (g ⋙ X).sections)

def topPoints : Subfunctor X where
  obj c := {x : X.obj c | I.ideal (X.elementsMk c x) = ⊤}
  map f _ := I.topLocus.map ⟨f, rfl⟩ (a := ⟨⟩)

def atSection : relFreeAb (I.whisker (sectionLift g q)).topLocus ⟶ g ⋙ relFreeAb I.topPoints :=
  relFreeAb.map (U := I.topPoints.whisker g) (sectionMap q) le_rfl

def atSectionMod :
    abCoker (ℓ • 𝟙 (relFreeAb (I.whisker (sectionLift g q)).topLocus)) ⟶
      abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)) :=
  abCoker.desc (I.atSection q ≫ abCoker.π (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)))
    (by simpa using I.atSection q ≫= shortExact_nsmul_abCoker.1)

def zerosEquiv :
    TotalH (sectionLift g q ⋙ zerosCoeff (locConstAlong (elementsProj X ⋙ 𝟭 (TestOver A))) I)
        Θ.functor ≃+
      TotalH (sectionLift g q ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topLocus))) Θ.functor :=
  AddEquiv.ofBijective (pullbackAlong ((sectionLift g q).whiskerLeft I.constToZeros))
    (I.isCohomEquiv_constToZeros (sectionLift g q) (Theory.onElements Theory.locallyConstant) rfl
      Θ.zariski_descent).bijective_pullbackAlong

def extendToZeros :
    TotalH (abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints))) Θ.functor →+
      TotalH (sectionLift g q ⋙ zerosCoeff (locConstAlong (elementsProj X ⋙ 𝟭 (TestOver A))) I)
        Θ.functor :=
  (I.zerosEquiv Θ q).symm.toAddMonoidHom.comp (pullbackAlong (I.atSectionMod q))

lemma zerosEquiv_extendToZeros (x : TotalH (abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)))
  Θ.functor) :
    I.zerosEquiv Θ q (I.extendToZeros Θ q x) = pullbackAlong (I.atSectionMod q) x := by sorry

lemma extendToZeros_naturality {C' : Type 1} [Category C'] (φ : C' ⥤ C) (K : Theory (φ ⋙ g))
    (b : TotalH (φ ⋙ Θ.functor) K.functor)
      (x : TotalH (g ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) Θ.functor) :
    mapThenComp (restrictAlong φ) b (I.extendToZeros Θ q x) =
      I.extendToZeros K (φ.sectionsPrecomp q) (mapThenComp (restrictAlong φ) b x) := by sorry

end IdealFamily

end AtSection

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))

lemma isZariskiLocallyTop_preimage_topLocus_inf_sup
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    {L L' J : IdealFamily (ringOf g)} (h_eq : ∀ c : C, J.ideal c = ⊥ → L.ideal c = L'.ideal c) :
    IsZariskiLocallyTop (ringOf g)
      ((L'.topLocus ⊓ (L.topLocus ⊔ J.topLocus)).preimage L'.topLocus.ι) := by sorry

seal TorsionCoeff.mulClass in

lemma exists_move_kernel_of_eq_imp_eq (K : TorsionCoeff g)
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    (x x' : (projLineAlong g).sections) (s s' : (g ⋙ X).sections)
    (h_agree : ∀ c : C, x.val c = x'.val c → s.val c = s'.val c)
    (δ : TotalH (relFreeAb (I.whisker (sectionLift g s)).topLocus) K.functor) :
    ∃ δ' : TotalH (relFreeAb (I.whisker (sectionLift g s')).topLocus) K.functor,
      ∀ (C' : Type 1) [Category C'] (φ : C' ⥤ C) (Θ : Theory (φ ⋙ g))
        (T : TotalH ((restrictAlong φ).obj K.functor) Θ.functor)
        (v : TotalH (φ ⋙ g ⋙ relFreeAb I.topPoints) Θ.functor),
        mapThenComp (restrictAlong φ) T δ = pullbackAlong (φ.whiskerLeft (I.atSection s)) v →
          mapThenComp (restrictAlong φ) T δ' =
            pullbackAlong (φ.whiskerLeft (I.atSection s'))
              (comp.flip (Θ.etaAt
                (φ.whiskerLeft (freeAbSectionMap x + freeAbSectionMap x'))).toTotalH v) := by sorry

lemma exists_move_kernel (K : TorsionCoeff g)
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    (t : (Fin d → (projLineAlong g).sections) → (g ⋙ X).sections)
    (t_congr : ∀ {r r' : Fin d → (projLineAlong g).sections} (c : C),
      (∀ j : Fin d, (r j).val c = (r' j).val c) → (t r).val c = (t r').val c) :
    ∀ (q q' : Fin d → (projLineAlong g).sections)
      (δ : TotalH (relFreeAb (I.whisker (sectionLift g (t q))).topLocus) K.functor),
      ∃ δ' : TotalH (relFreeAb (I.whisker (sectionLift g (t q'))).topLocus) K.functor,
        ∀ (C' : Type 1) [Category C'] (φ : C' ⥤ C) (Θ : Theory (φ ⋙ g))
          (T : TotalH ((restrictAlong φ).obj K.functor) Θ.functor)
          (w : TotalH (φ ⋙ g ⋙ relFreeAb I.topPoints) Θ.functor),
          mapThenComp (restrictAlong φ) T δ =
              pullbackAlong (φ.whiskerLeft (I.atSection (t q))) w →
            mapThenComp (restrictAlong φ) T δ' =
              pullbackAlong (φ.whiskerLeft (I.atSection (t q')))
                (foldr d (fun (j : Fin d) ↦ comp.flip (Θ.etaAt (φ.whiskerLeft
                  (freeAbSectionMap (q j) + freeAbSectionMap (q' j)))).toTotalH) w) := by sorry

end IdealFamily

end MovingKernel

section IntegrationOverLine

open CategoryTheory Fin TotalH Functor.Elements Finsupp
open Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1}
  {C' D : Type _} [Category C] [Category C'] [Category D] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {M : TorsionCoeff g} {S F : AbFunctor C} (φ : C' ⥤ C) (ψ : D ⥤ C')
  (x : TotalH S F)

lemma map_restrictAlong_restrictAlong :
    TotalH.map (restrictAlong ψ) (TotalH.map (restrictAlong φ) x) =
      TotalH.map (restrictAlong (ψ ⋙ φ)) x := by sorry

lemma map_foldr_etaAt {X : C ⥤ Type 1} {J : Type*}
    (b : J → (freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g))) (l : List J)
      (y : TotalH S M.functor) :
    TotalH.map (restrictAlong (elementsProj X))
        (l.foldr (fun j : J ↦ comp.flip (M.etaAt (b j)).toTotalH) y) =
      l.foldr
        (fun j : J ↦ comp.flip (M.onElements.etaAt ((elementsProj X).whiskerLeft (b j))).toTotalH)
        (TotalH.map (restrictAlong (elementsProj X)) y) := by sorry

variable (h : M.HasLineFormula) {φ} {M' : TorsionCoeff (φ ⋙ g)} (β : φ ⋙ M.functor ⟶ M'.functor)

seal CategoryTheory.Abelian.Ext in

lemma lineBasis_naturality (T : TotalH ((restrictAlong φ).obj M.functor) M'.functor) (i : Bool)
    (x : TotalH S M.functor) :
    mapThenComp (restrictAlong (elementsProj (projLineAlong (φ ⋙ g)))) (M'.lineBasis i).toTotalH
        (mapThenComp (restrictAlong φ) T x) =
      mapThenComp (F := elementsProj (projLineAlong g) ⋙ M.functor)
        (restrictAlong (precomp φ (projLineAlong g)))
        (TotalH.map (restrictAlong (elementsProj (φ ⋙ projLineAlong g))) T)
        (mapThenComp (restrictAlong (elementsProj (projLineAlong g))) (M.lineBasis i).toTotalH
          x) := by sorry

namespace TorsionCoeff.HasLineFormula

lemma bijective_iff_of_hasUniversalPoints {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} {u : Y' ⟶ φ ⋙ Y}
    (hu : (Comparison.of φ β).HasUniversalPoints u) :
    IsLerayHirschBasis M.lineBasis (freeAb Y) ↔ IsLerayHirschBasis M'.lineBasis (freeAb Y') := by sorry

protected lemma onElements (h : M.HasLineFormula) {X : C ⥤ Type 1} :
    (M.onElements (X := X)).HasLineFormula := by sorry

def integrate :
    TotalH (elementsProj (projLineAlong g) ⋙ S) (elementsProj (projLineAlong g) ⋙ M.functor) →+
      TotalH S M.functor :=
  (applyAddHom false).comp
    (LinearEquiv.ofBijective (lerayHirsch M.lineBasis S) (h S)).symm.toAddMonoidHom

lemma integrate_naturality (hM' : M'.HasLineFormula) {T : AbFunctor C'}
    {f : TotalH S M.functor →+ TotalH T M'.functor}
    {f' : TotalH ((restrictAlong (elementsProj (projLineAlong g))).obj S)
        (elementsProj (projLineAlong g) ⋙ M.functor) →+
      TotalH ((restrictAlong (elementsProj (projLineAlong (φ ⋙ g)))).obj T)
        (elementsProj (projLineAlong (φ ⋙ g)) ⋙ M'.functor)}
    (h_fam : ∀ w : Bool →₀ TotalH S M.functor,
      lerayHirsch M'.lineBasis T (w.mapRange f f.map_zero) = f' (lerayHirsch M.lineBasis S w)) :
    ∀ x : TotalH (elementsProj (projLineAlong g) ⋙ S) (elementsProj (projLineAlong g) ⋙ M.functor),
      f (h.integrate x) = hM'.integrate (f' x) := by sorry

lemma integrate_mul_cupClass (y : TotalH S M.functor) (ξ : TotalH M.functor M.functor) :
    h.integrate (S := S)
      (comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) y)
        (.of _ 2 M.cupClass +
          TotalH.map (restrictAlong (elementsProj (projLineAlong g))) ξ) :) = y := by sorry

end TorsionCoeff.HasLineFormula

end IntegrationOverLine

section ComparedTheories

open CategoryTheory Fin TotalH Functor.Elements Finsupp
open Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {N N' : AbFunctor (TestOver A)} {d : ℕ} {ι : Type*} [Fintype ι]

structure ComparedTheory (g : C ⥤ TestOver A) extends Theory g where

  Index : Type

  comparison : Index → H (restrictAlong g Theory.locallyConstant.functor) functor 0

  line_formula : toTorsionCoeff.HasLineFormula

  line_formula_const : (Theory.locallyConstant (A := A)).HasLineFormula

variable (A) in

structure LineStage (d : ℕ) where

  {Base : Type 1}

  [category : Category Base]

  {toTestOver : Base ⥤ TestOver A}

  theory : Theory toTestOver

  line_formula : theory.HasLineFormula

  points : (ringOf toTestOver ⋙ projLinePow (Fin d)).sections

attribute [instance] LineStage.category

structure NaturalOp (d : ℕ) (N N' : AbFunctor (TestOver A)) where

  app (t : LineStage A d) : TotalH (t.toTestOver ⋙ N) t.theory.functor →+ TotalH (t.toTestOver ⋙ N')
    t.theory.functor

  naturality :
      ∀ {C : Type 1} [Category C] (t : LineStage A d) (φ : C ⥤ t.Base)
        (Θ : Theory (φ ⋙ t.toTestOver))
          (l : Θ.HasLineFormula) (b : TotalH (φ ⋙ t.theory.functor) Θ.functor)
            (x : TotalH (t.toTestOver ⋙ N) t.theory.functor),
        mapThenComp (restrictAlong φ) b (app t x) =
          app ⟨Θ, l, φ.sectionsPrecomp t.points⟩ (mapThenComp (restrictAlong φ) b x)

def LineStage.consTautologicalPoint (t : LineStage A d) : LineStage A (d + 1) where
  theory := t.theory.onElements (X := projLineAlong t.toTestOver)
  line_formula := t.line_formula.onElements
  points :=
    ⟨fun x ↦ Fin.cons x.2 (t.points.1 ((elementsProj (projLineAlong t.toTestOver)).obj x)), fun f ↦
      funext (cases f.2 (congrFun (t.points.2
        ((elementsProj (projLineAlong t.toTestOver)).map f))))⟩

def NaturalOp.integrate (r : NaturalOp (d + 1) N N') : NaturalOp d N N' where
  app t :=
    t.line_formula.integrate.comp
      ((r.app t.consTautologicalPoint).comp
        (TotalH.map (restrictAlong (elementsProj (projLineAlong t.toTestOver)))))
  naturality t φ K l b x := by

    refine (t.line_formula.integrate_naturality _
        (lerayHirsch_naturality _ _ (lineBasis_naturality b)) _).trans (congrArg _ ?_)
    refine (r.naturality t.consTautologicalPoint (precomp ..) K.onElements ..).trans (congrArg _ ?_)

    exact (congrArg _ comp_id).symm.trans ((lineBasis_naturality b true x).symm.trans comp_id)

lemma finite_of_exact {K I P : Type*} [AddGroup I] [AddGroup P] {f : K → I} {g : I →+ P}
    (h : Exact f g) [Finite K] [Finite P] :
    Finite I := by sorry

namespace ComparedTheory

variable (D : ComparedTheory g) {m : ℕ}
  (I : IdealFamily (ringOf (testOfPoint A (projLinePow (Fin m)))))

def IsFiniteLerayHirsch (N : AbFunctor (TestOver A)) : Prop :=
  IsLerayHirschBasis D.comparison N ∧ Finite (TotalH N (locConstAlong (𝟭 (TestOver A))))

lemma isClosedClass_isFiniteLerayHirsch : IsClosedClass D.IsFiniteLerayHirsch := by sorry

lemma isFiniteLerayHirsch_of_shortExact {X : ShortComplex (AbFunctor (TestOver A))}
    (h : ShortComplex.ShortExact X) (h_good₂ : D.IsFiniteLerayHirsch X.X₂)
      (h_good₃ : D.IsFiniteLerayHirsch X.X₃) :
    D.IsFiniteLerayHirsch X.X₁ := by sorry

lemma isFiniteLerayHirsch_iff_of_isCohomEquiv (α : N ⟶ N')
    (h : ∀ {C : Type 1} [Category C] {F : AbFunctor C} (g : C ⥤ TestOver A),
      HasZariskiDescent (ringOf g) F → IsCohomEquiv F (g.whiskerLeft α)) :
    D.IsFiniteLerayHirsch N ↔ D.IsFiniteLerayHirsch N' := by sorry

seal Abelian.Ext in

lemma isFiniteLerayHirsch_of_retract [HasFlatValues N] (r : ι → NaturalOp 0 (abCoker (ℓ • 𝟙 N)) N')
    (ρ : ι → NaturalOp 0 N' N)
    (h_sum : ∀ (t : LineStage A 0) (x : TotalH (t.toTestOver ⋙ abCoker (ℓ • 𝟙 N)) t.theory.functor),
      ∑ i : ι, (ρ i).app t ((r i).app t x) =
        pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π (ℓ • 𝟙 N))) x)
    (hN' : D.IsFiniteLerayHirsch N') :
    D.IsFiniteLerayHirsch N := by sorry

seal Abelian.Ext in

lemma isFiniteLerayHirsch_of_integrate_params (β : ι → TotalH (relFreeAb I.topPoints) N)
    (hN : D.IsFiniteLerayHirsch N)
    (σ : Fin d → Fin m) (T : ι → NaturalOp d (abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) N)
    (h_sum_eq_foldr : ∀ (t : LineStage A d)
        (q' : (t.toTestOver ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)).sections)
        (w : TotalH (t.toTestOver ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) t.theory.functor),
      pullbackAlong (I.atSection q')
          (∑ i : ι, mapThenComp (restrictAlong t.toTestOver) ((T i).app t w) (β i)) =
        pullbackAlong (I.atSection q')
          (foldr d
            (fun j : Fin d ↦
              comp.flip
                (t.theory.etaAt
                  (freeAbSectionMap (projLinePow.component t.points j) +
                    freeAbSectionMap (projLinePow.component q' (σ j)))).toTotalH)
            (pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π (ℓ • 𝟙 (relFreeAb I.topPoints))))
              w))) :
    D.IsFiniteLerayHirsch (relFreeAb I.topPoints) := by sorry

seal Abelian.Ext in

lemma isFiniteLerayHirsch_topPoints_of_surjective {J : Type*} {d : J → ℕ}
    {θ : ∀ i : J,
      H (restrictAlong (elementsProj (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m))) N)
        (I.zerosCoeff
          (locConstAlong (elementsProj (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)))))
        (d i)}
    (h_surj : Surjective (lerayHirsch θ (relFreeAb I.topPoints)))
    (hN : D.IsFiniteLerayHirsch N) :
    D.IsFiniteLerayHirsch (relFreeAb I.topPoints) := by sorry

end ComparedTheory

end ComparedTheories

end New.Variety

end
