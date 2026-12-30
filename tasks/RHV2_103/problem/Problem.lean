import Lib.Cohomology.Etale.DenseSubfunctors

noncomputable section

namespace New.Variety

section FilteredColimits

open CategoryTheory Limits Function Functor AddCommGrpCat MorphismProperty colimit Arrow
  LongExactSeq H Comparison

variable {C : Type 1} [Category C] {F : AbFunctor C}
  {J : Type} [SmallCategory.{0} J] [IsFiltered J] {D : Jᵒᵖ ⥤ C ⥤ Type 1} {T : Type*} [Category* T]

def IsFilteredColimit {X : J ⥤ Ab} (c : Cocone X) : Prop :=
  (∀ (j : J) (x : X.obj j), c.ι j x = 0 → ∃ i : J, ∃ f : j ⟶ i, X.map f x = 0) ∧
  ∀ y : c.pt, ∃ (j : J) (x : X.obj j), c.ι j x = y

abbrev cohomologyFunctor (F : AbFunctor C) (n : ℕ) : (T ⥤ AbFunctor C)ᵒᵖ ⥤ Tᵒᵖ ⥤ AddCommGrpCat :=
  opHom T (AbFunctor C) ⋙ (whiskeringRight (Tᵒᵖ) ((AbFunctor C)ᵒᵖ) AddCommGrpCat).obj
    { obj N := .of (H N.unop F n)
      map α := ofHom (map F α.unop n)
      map_id := by aesop
      map_comp _ _ := ext (map_comp _ _) }

def ContinuousUpTo (F : AbFunctor C) (c : Cone D) : ℕ → Prop :=
  BijectiveUpTo fun n : ℕ ↦
    desc _ (((cohomologyFunctor F n).obj ⟨freeAb⟩).mapCocone (coconeRightOpOfCone c))

attribute [local instance] preservesSmallestFilteredColimits_of_preservesFilteredColimits

lemma isFilteredColimit_iff_bijective {X : J ⥤ Ab.{2}} {c : Cocone X} :
    IsFilteredColimit c ↔ Bijective (desc X c) := by sorry

lemma ContinuousUpTo.of_cech {A : Jᵒᵖ ⥤ Arrow (C ⥤ Type 1)} (a : Cone A)
    (hp : ∀ j : Jᵒᵖ, IsCover F (A j).hom) (hq : IsCover F a.pt.hom) {r : ℕ}
    (h_src : ContinuousUpTo F (leftFunc.mapCone a) r)
    (h_cech : ∀ m : ℕ, ContinuousUpTo F ((cechFunctor m).mapCone a) (r - 1)) :
    ContinuousUpTo F (rightFunc.mapCone a) r := by sorry

end FilteredColimits

section AcyclicTests

open CategoryTheory Limits colimit Concrete Function Abelian.Ext LocallyConstant PrimeSpectrum
  Comparison ULift IsFiltered

variable {Λ : Ab} {J : Type _}
  {B B' : CommRingCat} {T T' : TestRing ⥤ Type 1} (q : T ⟶ testIncl ⋙ reprBy B)
  {q' : T' ⟶ testIncl ⋙ reprBy B'} [SmallCategory J] [IsFiltered J] {L : J ⥤ CommRingCat}

lemma isFilteredColimit_locConstSpec {c : Cocone L}
    (h_surj : ∀ y : c.pt, ∃ (j : J) (x : L.obj j), c.ι j x = y)
    (h_zero : ∀ (j : J) (x : L.obj j), c.ι j x = 0 → ∃ (i : J) (f : j ⟶ i), L.map f x = 0) :
    IsFilteredColimit ((locConstSpec Λ).mapCocone c) := by sorry

noncomputable def locConstClass : ∀ n : ℕ, locConstSpec Λ B →+ H (freeAb T) (locConstCoeff Λ) n
  | 0 => (AddMonoidHom.mk' (mk₀ (X := freeAb T) (Y := locConstCoeff Λ)) mk₀_add).comp
      ((homOfValue ⟨testIncl, 𝟙 (testIncl ⋙ liftCoeff (locConstSpec Λ))⟩ q).comp
        (AddMonoidHom.mk' up (by tauto)))
  | _ => 0

def IsAcyclicOver (Λ : Ab) : Prop :=
  Function.Injective (locConstClass (Λ := Λ) q 0) ∧ ∀ n : ℕ, Surjective (locConstClass (Λ := Λ) q n)

variable {q}

lemma map_locConstClass {e : T' ⟶ T} {f : (locConstSpec Λ).obj B} {f' : (locConstSpec Λ).obj B'}
    (h_eq : ∀ (c : TestRing) (x : T'.obj c),
      (locConstSpec Λ).map (q c (e c x)).down f = (locConstSpec Λ).map (q' c x).down f') :
    ∀ n : ℕ,
      H.map (locConstCoeff Λ) (freeAb.map e) n (locConstClass q n f) = locConstClass q' n f' := by sorry

lemma bijective_const_of_isDomain {Λ : Type*} [IsDomain B] :
    Bijective fun a : Λ ↦ ULift.up.{1} (LocallyConstant.const (PrimeSpectrum B) a) := by sorry

lemma IsAcyclicOver.isCohomEquiv (hB : IsDomain B) (hB' : IsDomain B') (u : T' ⟶ T)
    (hT : IsAcyclicOver q Λ) (hT' : IsAcyclicOver q' Λ) :
    IsCohomEquiv (locConstCoeff Λ) (freeAb.map u) := by sorry

lemma IsTest.filtered_colimit (hL : ∀ j : J, IsTest (L.obj j)) : IsTest ↑(colimit L) := by sorry

lemma IsAcyclicOver.of_bijective (hB : IsTest B) (hq : ∀ {C : TestRing}, Bijective (q C)) :
    IsAcyclicOver q Λ := by sorry

abbrev onTests : (CommRingCat ⥤ Type 1) ⥤ TestRing ⥤ Type 1 := restrictAlong (D := Type 1) testIncl

lemma continuousUpTo_locConstCoeff (hL : ∀ j : J, IsTest (L j)) :
    ∀ r : ℕ, ContinuousUpTo (locConstCoeff Λ)
      ((reprFunctor ⋙ onTests).mapCone (colimit.cocone L).op) r := by sorry

end AcyclicTests

end New.Variety

section TestEnvelope

open CategoryTheory CommRingCat MvPolynomial Ideal.Quotient

variable (B : Type _) {W V J : Type} [CommRing B] [CommRing W] [CommRing V] (g : W →+* V)

namespace New.Variety.Envelope

def IsSolution (a : ℕ → V) (x : V) : ℕ → Prop
  | 0 => IsIdempotentElem x ∧ a 0 ∣ x * a 1 ∧ a 1 ∣ (1 - x) * a 0
  | 1 => ∀ n : ℕ, a 0 ^ n ∣ a (n + 1) - x
  | n + 2 => ∑ k ∈ Finset.range n, a k * x ^ k = 0

inductive SolutionName

  | op (o : ℕ) (n : ℕ → ℕ) (P : ∀ k : ℕ, MvPolynomial (Fin (n k)) B)
      (t : ∀ k : ℕ, Fin (n k) → SolutionName)

def IsSolutionClosed : Prop :=
  (⇑g).Injective ∧
  ∀ (o : ℕ) (a : ℕ → W), (∃ x : V, IsSolution (g ∘ a) x o) → ∃ x : W, IsSolution (g ∘ a) (g x) o

variable {B g}

lemma exists_isSolutionClosed (φ : B →+* V) :
    ∃ g : MvPolynomial (SolutionName B) B →+* V, g.comp C = φ ∧ IsSolutionClosed g.kerLift := by sorry

lemma IsSolutionClosed.map_dvd_iff (h : IsSolutionClosed g) {x y : W} : g x ∣ g y ↔ x ∣ y := by sorry

lemma IsSolutionClosed.isTest (h : IsSolutionClosed g) (hV : IsTest V) : IsTest W := by sorry

lemma exists_natTrans_isTest_and_factors (R : J → CommRingCat) :
    ∃ E : CommRingCat ⥤ CommRingCat, ∃ θ : 𝟭 CommRingCat ⟶ E,

      (∀ A : CommRingCat, IsTest (E A)) ∧

      ∀ (o : J) (A : TestRing) (φ : (𝟭 CommRingCat).obj (R o) ⟶ A.obj),
        ∃ ψ : E (R o) ⟶ A.obj, θ (R o) ≫ ψ = φ := by sorry

end New.Variety.Envelope

end TestEnvelope

namespace New.Variety

open CategoryTheory CommRingCat IsLocalization Ideal Quotient

variable {X Y W V : PointFunctor} {p : X ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W} {v : V ⟶ X} {R : CommRingCat}
  (s : X ⟶ reprBy R) (I : Set R)

abbrev IsRelAffine : MorphismProperty PointFunctor := reprFunctor.relativelyRepresentable

lemma IsRelAffine.baseChange (hp : IsRelAffine p) (h_sq : IsPullback v q p u) :
    IsRelAffine (X := V) (Y := W) q := by sorry

lemma IsRelAffine.comp {v : W ⟶ X} (hv : IsRelAffine (X := W) (Y := X) v) (hp : IsRelAffine p) :
    IsRelAffine (v ≫ p) := by sorry

lemma unitPoints_le_range_reprMap (L : Type) [CommRing L] [Algebra R L] (M : Submonoid R)
    [IsLocalization (R := R) M L] :
    unitPoints (𝟙 (reprBy (of R))) M ≤ .range (reprMap (ofHom (algebraMap R L))) := by sorry

lemma isRelAffine_ι_of_forall_map_mem_iff {U : Subfunctor Y}
    (h : ∀ {R : CommRingCat} (y : Y.obj R), ∃ A N : Set R, ∀ (B : CommRingCat) (f : R ⟶ B),
      Y.map f y ∈ U B ↔ (∀ a ∈ A, f a = 0) ∧ ∀ a ∈ N, IsUnit (f a)) :
    IsRelAffine (Subfunctor.ι U) := by sorry

lemma isRelAffine_zeroPoints : IsRelAffine (zeroPoints s I).ι := by sorry

end New.Variety

section ContinuityAtlas

open CategoryTheory Limits IsLimit colimit Functor essImage Over Comma Subfunctor Subalgebra Algebra
  CostructuredArrow.CreatesConnected Types FilteredColimit Preorder

namespace New.Variety

variable {X Y W : PointFunctor} (s : X ⟶ Y)

lemma TestCohomology.map_comp (u : W ⟶ X) (s : X ⟶ Y) {Λ : Ab} {n : ℕ}
    (x : H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n) :
    map Λ (u ≫ s) n x = map Λ u n (map Λ s n x) := by sorry

lemma baseChangeOf.ext {A R : CommRingCat} {s : X ⟶ reprBy R} {φ : R ⟶ A} {B : CommRingCat}
    {x y : baseChangeOf s φ B} (h_pt : x.val.fst = y.val.fst)
    (h_hom : ∀ a : A, x.val.snd.down.hom a = y.val.snd.down.hom a) :
    x = y := by sorry

set_option backward.isDefEq.respectTransparency false

def pullbackOver : Over Y ⥤ Over X where
  obj Z := Over.mk (fibreProd.fst s Z.hom)
  map f :=
    homMk
      { app B := ↾fun x ↦ ⟨(x.1.1, f.left.app B x.1.2), congr(($f.w) B _) ▸ x.2⟩
        naturality := by aesop_cat (add simp fibreProd) }

instance : (pullbackOver s).IsRightAdjoint := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "Y", "s"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def IsCohomContinuous (Λ : Ab) (X : PointFunctor) : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] [IsFiltered J] ⦃D : Jᵒᵖ ⥤ Over X⦄ ⦃c : Cone D⦄,
    IsLimit ((Over.forget X).mapCone c) →
    (∀ j : Jᵒᵖ, IsRelAffine (D j).hom) →
    ∀ r : ℕ, ContinuousUpTo (locConstCoeff Λ) ((Over.forget X ⋙ onTests).mapCone c) r

variable {Λ : Ab} {R : CommRingCat} {S : CommRingCat} (s : X ⟶ reprBy R) {T : CommRingCat}
  {α : Type*} [Preorder α] {V : α → Subfunctor Y} (hV : Antitone V)

lemma IsCohomContinuous.of_isRelAffine {q : X ⟶ Y} (h : IsRelAffine q)
    (hY : IsCohomContinuous Λ Y) :
    IsCohomContinuous Λ X := by sorry

noncomputable abbrev TestCohomology.antitoneFamily (Λ : Ab) (n : ℕ) : α ⥤ AddCommGrpCat :=
  CategoryTheory.Functor.mk (fun a ↦ Opposite.op (V a).toFunctor)
    (fun g ↦ (homOfLe (hV g.le)).op) ⋙ onTests.op ⋙ cohomologyFunctor (locConstCoeff Λ) n ⟨freeAb⟩

lemma IsCohomContinuous.isFilteredColimit_antitoneFamily (hV : Antitone V) {J : Type}
    [SmallCategory J] [IsFiltered J] {D : J ⥤ α} (h : IsCohomContinuous Λ Y)
    (h_rep : ∀ j : α, IsRelAffine (V j).ι) {m : Cocone D}
    (h_inter : ∀ {A : CommRingCat} {x : Y.obj A}, (∀ j : J, x ∈ V (D j) A) → x ∈ V m.pt A) {n : ℕ} :
    IsFilteredColimit ((TestCohomology.antitoneFamily hV Λ n).mapCocone m) := by sorry

def baseChangeFunctor : (Under R)ᵒᵖ ⥤ PointFunctor :=
  ((opEquivOpUnder R).inverse ⋙ Over.post uliftCoyoneda ⋙ pullbackOver s) ⋙ Over.forget X

abbrev baseChangeTransition {a : R ⟶ S} {b : R ⟶ T} (f : S ⟶ T) (h : a ≫ f = b) :
    baseChangeOf s b ⟶ baseChangeOf s a :=
  (baseChangeFunctor s).map (Under.homMk f h : Under.mk a ⟶ Under.mk b).op

lemma IsCohomContinuous.isFilteredColimit_adjoin (h : IsCohomContinuous Λ X) (T : Type) [CommRing T]
    [Algebra S T] (a : R ⟶ S) (n : ℕ) :
    IsFilteredColimit
      (((baseChangeFunctor s ⋙ onTests).rightOp ⋙ cohomologyFunctor (locConstCoeff Λ) n
        ⟨freeAb⟩).mapCocone
        ((Under.map a).mapCocone

          (J := Finset T)
          (F :=
            CategoryTheory.Functor.mk (fun t : Finset T ↦ S.mkUnder (adjoin S (A := T) t)) fun g ↦
              (Subalgebra.inclusion (adjoin_mono g.le)).toUnder)

          ⟨_, NatTrans.mk fun _ ↦ (val _).toUnder⟩)) := by sorry

lemma isCorepresentable_cech (m : ℕ) :
    (cech (D := Arrow (Type 1)) Arrow.leftToRight m).IsCorepresentable := by sorry

lemma IsCohomContinuous.of_hasCohomDenseImage {T : CommRingCat} {q : reprBy T ⟶ Y}
    (hq_rep : IsRelAffine (X := reprBy T) (Y := Y) q)
    (hq : HasCohomDenseImage Λ q) :
    IsCohomContinuous Λ Y := by sorry

end New.Variety

end ContinuityAtlas

end
