import Lib.Adelic.Unitary.Defs
import Lib.Cohomology.Etale.RelativeChains
import Lib.Cohomology.LerayHirsch
import Lib.General.Algebra.CohomologyBaseChange
import Lib.PadicComparison.HodgeTate.ExtCocycles

noncomputable section

namespace New.Variety

section TensoringClasses

open CategoryTheory Abelian TotalH AddCommGrpCat

variable {C : Type 1} [Category.{0} C] {N K : AbFunctor C}
set_option backward.isDefEq.respectTransparency false

abbrev onePointFunctor (C : Type*) [Category C] : C ⥤ Type 1 := Functor.const C PUnit.{2}

def tensorPoint (ρ : freeAb.obj (onePointFunctor C) ⟶ K) :
    𝟭 (AbFunctor C) ⟶ abTensor.flip.obj K where
  app S :=
    { app c :=
        ofHom ((TensorProduct.mk ℤ (S.obj c) (K.obj c)).flip
          (ρ.app c (FreeAbelianGroup.of ⟨⟩))).toAddMonoidHom
      naturality c c' f := by

        rw [show ρ.app c' (.of ⟨⟩) = K.map f (ρ.app c (.of ⟨⟩)) from ρ.naturality_apply f (.of ⟨⟩)]
        rfl }

abbrev TensorClassFamily (N K : AbFunctor C) : Type 2 :=
  ∀ (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D),
    H ((abTensor.flip.obj (φ ⋙ N)).obj S) ((abTensor.flip.obj (φ ⋙ K)).obj S) 2

structure IsTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2)
    (h : TensorClassFamily N K) : Prop where

  comm (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S S' : AbFunctor D) (y : TotalH S S') :
    comp (map (abTensor.flip.obj (φ ⋙ N)) y) (h D φ S').toTotalH =
      comp (h D φ S).toTotalH (map (abTensor.flip.obj (φ ⋙ K)) y)

  eq_of_flat (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D) [HasFlatValues S] :
    (h D φ S).toTotalH = map (abTensor.obj S) (map (restrictAlong φ) ξ.toTotalH)

  restrict (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D)
    (E : Type 1) [Category.{0} E] (ψ : E ⥤ D) :
    map (restrictAlong ψ) (h D φ S).toTotalH = (h E (ψ ⋙ φ) (ψ ⋙ S)).toTotalH

lemma exists_isTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2) :
    ∃ h : TensorClassFamily N K, IsTensorClass ξ h := by sorry

end TensoringClasses

section Theories

open CategoryTheory Function QuotientAddGroup AddCommGrpCat ObjectProperty Abelian.Ext
  CategoryOfElements Ideal CommAlgCat CartesianMonoidalCategory TotalH Comparison H Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

lemma surjective_restrict_of_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    [φ.Faithful] {b : C} (q : φ A ⟶ b)
    (h_factor : ∀ {d : C'} (f : A ⟶ d), ⟨f⟩ ∈ R d → ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) (h_onto : Surjective (F.map q)) (n : ℕ) :
    Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n) := by sorry

lemma map_eq_zero_of_dies_along_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    [φ.Faithful] {b : C} (q : φ A ⟶ b)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) (x : (φ ⋙ F).obj A)
    (h_dies : ∀ (d : C') (f : A ⟶ d), ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by sorry

lemma surjective_and_map_eq_zero_of_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    [φ.Faithful] {b : C} (q : φ A ⟶ b)
    (h_factor : ∀ {d : C'} (f : A ⟶ d), ⟨f⟩ ∈ R d → ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) :
    (Surjective (F.map q) → ∀ n : ℕ, Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n)) ∧
    ∀ x : (φ ⋙ F).obj A, (∀ (d : C') (f : A ⟶ d), ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) →
      F.map q x = 0 := by sorry

def sectionLift (q : (φ ⋙ X).sections) : C' ⥤ X.Elements where
  obj c := X.elementsMk (φ.obj c) (q.1 c)
  map f := ⟨φ.map f, q.2 f⟩

def sectionMap (q : X.sections) : onePointFunctor C ⟶ X := X.sectionsEquivHom PUnit.{2} q

abbrev elementsProj (X : C ⥤ Type 1) : X.Elements ⥤ C := Functor.Elements.π X

lemma Comparison.HasUniversalPoints.on_elements {E' : C' ⥤ Type 1} {u : E' ⟶ c.functor ⋙ E}
    (hu : c.HasUniversalPoints u) :
    HasUniversalPoints (F := elementsProj X ⋙ F)
      (.of (Functor.Elements.precomp c.functor X)
        ((elementsProj (c.functor ⋙ X)).whiskerLeft c.coeffHom))
      (Y := elementsProj X ⋙ E) ((elementsProj (c.functor ⋙ X)).whiskerLeft u) := by sorry

private lemma bijective_map_id (G : AbFunctor C) (b : C) :
    Bijective fun v : G.obj b ↦ G.map (𝟙 b) v := by sorry

lemma hasUniversalPoints_reprBy_elements (a : E.Elements) :
    HasUniversalPoints (Comparison.restrict (elementsProj E) G) (Y := reprBy a.obj) (Y' := reprBy a)
      { app _ := ↾fun f ↦ ⟨f.down.1⟩ } := by sorry

def tautologicalSection : onePointFunctor X.Elements ⟶ elementsProj X ⋙ X :=
  sectionMap ⟨fun a ↦ a.2, fun f ↦ f.2⟩

lemma hasUniversalPoints_elements :
    HasUniversalPoints (Comparison.restrict (elementsProj X) G) tautologicalSection := by sorry

lemma isBijective_relFreeAb_tautologicalSection (U : Subfunctor X) :
    IsBijective (Comparison.restrict (elementsProj X) G) (N := relFreeAb U)
      (relFreeAb.map (U := U.whisker (Comparison.restrict (elementsProj X) G).functor)
        tautologicalSection
        le_rfl) := by sorry

lemma bijective_totalH_iff_isBijective {α : N' ⟶ c.functor ⋙ N} :
    (Bijective fun x : TotalH N F ↦
        pullbackAlong α (TotalH.mapThenComp (restrictAlong c.functor) (TotalH.homClass c.coeffHom)
          x)) ↔
      c.IsBijective α := by sorry

alias ⟨_, Comparison.IsBijective.bijective_totalH⟩ := bijective_totalH_iff_isBijective

def sliceEquiv :
    TotalH (abTensor N (freeAb X)) F ≃+ TotalH (elementsProj X ⋙ N) (elementsProj X ⋙ F) :=

  AddEquiv.ofBijective ((TotalH.comp _).comp (TotalH.map (restrictAlong (elementsProj X)))) <| by

    have h_bij :=
      (devissage (.restrict _ F) (abTensor.flip (freeAb X))
          ((restrictAlong _).whiskerLeft
            (tensorPoint (freeAbMap
              tautologicalSection)))).allBijective_of_allBijective_sigma_reprBy (fun ι c ↦ ?_) N
    ·

      simpa [mapThenComp] using! IsBijective.bijective_totalH h_bij
    ·

      refine (IsCohomEquiv.of_isIso (freeAb.prod (sigma fun i ↦ reprBy (c i)) X)).bij.trans
        (hasUniversalPoints_elements.isBijective_of_isPullback
          (v := lift (𝟙 (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
            (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)) ≫ tautologicalSection))
          (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
          (snd (sigma fun i ↦ reprBy (c i)) X) ?_)
        (freeAb.hom_ext fun _ _ ↦ rfl)
      refine isPullback_iff.mpr ⟨fun B z ↦ rfl, fun B w x h_snd ↦ ?_⟩

      refine ⟨x.fst, ⟨rfl, Prod.ext rfl h_snd.symm⟩, ?_⟩
      rintro z' ⟨_, h_lift⟩
      exact congrArg Prod.fst h_lift

class InvertsPrime (A : Type) [CommRing A] (ℓ : outParam ℕ) extends ThePrime ℓ,
  IsAbsIntegrallyClosedLocal A where

  isUnit_prime : IsUnit (ℓ : A)

abbrev TestOver (A : Type) [CommRing A] : Type 1 := FullSubcategory (C := CommAlg A) (IsTest ·)

def TestOver.toTest (A : Type) [CommRing A] : TestOver A ⥤ TestRing :=
  ObjectProperty.lift _ (ι _ ⋙ forget₂ (CommAlg A) CommRingCat) (·.property)

section

variable {A : Type} [CommRing A] {ℓ : ℕ} (g : C ⥤ TestOver A)

abbrev ringOf : C ⥤ CommRingCat := g ⋙ TestOver.toTest A ⋙ testIncl

abbrev locConstAlong [InvertsPrime A ℓ] : C ⥤ AddCommGrpCat :=
  g ⋙ TestOver.toTest A ⋙ locConstCoeff ⟨ZMod ℓ⟩

structure TorsionCoeff [InvertsPrime A ℓ] where

  functor : AbFunctor C

  prime_smul_eq_zero (c : C) (x : functor.obj c) : ℓ • x = 0

  zariski_descent : HasZariskiDescent (ringOf g) functor

end

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

structure IdealFamily where

  ideal (c : C) : Ideal (ι.obj c)

  map_eq {a b : C} (f : a ⟶ b) : (ideal a).map (ι.map f).hom = ideal b

def killingMaps {c : C} (I : Ideal (ι.obj c)) : Subfunctor (reprFunctor.obj ⟨c⟩) where
  obj _ := {f | I.map (ι.map f.1).hom = ⊥}
  map := by simp_all [reprFunctor, ← Ideal.map_map]

structure Theory extends TorsionCoeff g where

  restrict_surjective (c : C) (I : Ideal ((ringOf g).obj c)) (n : ℕ) :
      Surjective (H.map functor (freeAb.map (killingMaps (ringOf g) I).ι) n)

  dies_near (c : C) (I : Ideal ((ringOf g).obj c)) (x : functor.obj c)
      (h_dies : ∀ (d : C) (f : c ⟶ d), ⟨f⟩ ∈ (killingMaps (ringOf g) I).obj d → functor.map f x = 0)
      (m : Ideal ((ringOf g).obj c)) (hm : m.IsMaximal) (hIm : I ≤ m) :
      ∃ a : (ringOf g).obj c, a ∉ m ∧
        ∀ (d : C) (f : c ⟶ d), IsUnit ((ringOf g).map f a) → functor.map f x = 0

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

def IdealFamily.whisker (φ : C' ⥤ C) : IdealFamily (φ ⋙ ι) where
  ideal c := I.ideal (φ.obj c)
  map_eq f := I.map_eq (φ.map f)

def IdealFamily.botLocus : Subfunctor (onePointFunctor C) where
  obj c := {_x : (onePointFunctor C).obj c | I.ideal c = ⊥}
  map f := by simp_all [← I.map_eq f]

def IdealFamily.topLocus : Subfunctor (onePointFunctor C) where
  obj c := {_x : (onePointFunctor C).obj c | I.ideal c = ⊤}
  map f := by grind [I.map_eq f, Ideal.map_top]

lemma IdealFamily.exists_notMem_eq_top {c : C} {m : Ideal (ι.obj c)} (h_not_le : ¬I.ideal c ≤ m) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map (X := c) (Y := d) f a) → I.ideal d = ⊤ := by sorry

def IdealFamily.zerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι) :
    AbFunctor C where
  obj c := .of (G c ⧸ AddSubgroup.ofSub
      {x : G.obj c | ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map (X := c) (Y := d) f x = 0}
      ⟨0, by simp⟩ (by simp_all))
  map f := AddCommGrpCat.ofHom
    (QuotientAddGroup.map _ _ (G.map f).hom fun x hx d g hd ↦ by simpa using hx d (f ≫ g) hd)

def IdealFamily.toZerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}}
    (I : IdealFamily ι) : G ⟶ I.zerosCoeff G where
  app _ := AddCommGrpCat.ofHom (mk' _)

lemma IdealFamily.bijective_toZerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}}
    (I : IdealFamily ι) (d : C) (h_bot : I.ideal d = ⊥) :
    Bijective (I.toZerosCoeff G d) := by sorry

lemma IsCohomDense.isCohomEquiv_of_bijective_on {F M N : AbFunctor C} {α : M ⟶ N}
    {V : Subfunctor (onePointFunctor C)} (h_dense : IsCohomDense F V)
    (h_bij : ∀ c : C, ⟨⟩ ∈ V c → Bijective (α c)) :
    IsCohomEquiv F α := by sorry

lemma TestOver.exists_quotient (B : TestOver A) (I : Ideal ((ringOf (𝟭 (TestOver A))).obj B)) :
    ∃ (D : TestOver A) (π : B ⟶ D),
      RingHom.ker ((ringOf (𝟭 (TestOver A))).map (π : B ⟶ D)).hom = radical I ∧
      Surjective π.hom.hom' ∧
      (∀ (E : TestOver A) (f : B ⟶ E),
        ⟨f⟩ ∈ killingMaps (ringOf (𝟭 (TestOver A))) I E → ∃! k : D ⟶ E, π ≫ k = f) ∧
      I.map π.hom.hom' = ⊥ := by sorry

lemma exists_locConst_eq_const {c : C} (s : locConstAlong g c)
    (P : PrimeSpectrum ((ringOf g).obj c)) :
    ∃ a : (ringOf g).obj c, a ∉ P.asIdeal ∧ ∀ (d : C) (f : c ⟶ d),
      IsUnit ((ringOf g).map (Y := d) f a) →
      (locConstAlong g).map f s = ⟨LocallyConstant.const _ (s.down.toFun P)⟩ := by sorry

def Theory.locallyConstant : Theory (𝟭 (TestOver A)) where
  functor := locConstAlong (𝟭 (TestOver A))

  prime_smul_eq_zero _ _ := congr(⟨⟨$(by aesop (add simp ZMod.natCast_self)), _⟩⟩)
  zariski_descent := by

    refine HasPartitions.hasZariskiDescent ⟨fun B e he _ ↦ ?_, fun _ _ ↦ by
      apply hasPartitions_locConstCoeff.bijective_prod⟩ (𝟙 _) (by simp) fun B ↦ B.2.isComparableRing

    obtain ⟨D, π, h_ker, h_surj, h_univ, h_kill⟩ := B.exists_quotient (span {e})
    refine ⟨D, π, ?_, ?_, h_surj, h_ker.le.trans (B.2.isRadical_span_idempotent he)⟩
    · simpa [killingMaps, map_span] using! h_kill
    · simpa [killingMaps, map_span] using h_univ
  restrict_surjective B I := by

    obtain ⟨D, π, -, h_surj, h_univ, h_kill⟩ := B.exists_quotient I
    refine surjective_restrict_of_quotient_sieve (F := locConstAlong (𝟭 _)) (𝟭 _) π @h_univ ?_
      (IsCohomEquiv.of_isIso _).bij ?_
    · rintro E _ k (rfl : π ≫ k = _)
      exact (killingMaps ..).map k h_kill
    · exact ULift.map_surjective.2 (comapAddMonoidHom_surjective_of_isComparableRing _
        (B.2.isComparableRing_of_associated (h_surj.forall.2 fun x ↦ ⟨x, .rfl⟩)))
  dies_near B I s hs (m : Ideal B.1) hm hIm := by

    let π : B ⟶ ⟨CommAlgCat.of A (B.1 ⧸ m), B.2.quotient hm.isPrime.isRadical⟩ :=
      ⟨ofHom (Quotient.mkₐ ..)⟩
    have h_zero : (locConstAlong (𝟭 (TestOver A))).map π s = 0 :=
      hs _ π (map_mk_eq_bot_of_le hIm)
    obtain ⟨a, ha, h_const⟩ := exists_locConst_eq_const s (.comap (Ideal.Quotient.mk m) ⊥)
    refine ⟨a, fun h ↦ ha (mk_ker.ge h), fun d f hf ↦ (h_const d f hf).trans ?_⟩
    exact congr(⟨.const _ (($h_zero).1.1 _)⟩)

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

def oneLocConst : freeAb (onePointFunctor C) ⟶ locConstAlong g :=
  freeAb.desc (fun _ _ ↦ ⟨LocallyConstant.const _ 1⟩) (by tauto)

protected def TorsionCoeff.onElements : TorsionCoeff (elementsProj X ⋙ g) where
  functor := elementsProj X ⋙ M.functor
  prime_smul_eq_zero a := M.prime_smul_eq_zero a.1
  zariski_descent Y U hU a y := by

    let V : Subfunctor (reprBy a.1) :=
      { obj d := {f | ⟨⟨f.1, rfl⟩⟩ ∈ (U.preimage (pointMap y)).obj ⟨X.map f.1 a.2⟩}
        map g f hf := (U.preimage (pointMap y)).map (Functor.Elements.homMk (x :=
          ⟨X.map f.1 a.2⟩) (y := ⟨X.map (f.1 ≫ g) a.2⟩) g (X.map_comp_apply ..).symm) hf }

    have hV : IsZariskiLocallyTop (ringOf g) V :=
      fun d f m hm ↦ by
        obtain ⟨r, hr, h_mem⟩ := hU ⟨X.map f.1 a.2⟩ (Y.map ⟨f.1, rfl⟩ y) m hm
        exact ⟨r, hr, fun e k hk ↦ by
          simpa only [← Y.map_comp_apply] using!
            h_mem ⟨X.map (f.1 ≫ k) a.2⟩ ⟨k, (X.map_comp_apply ..).symm⟩ hk⟩
    refine ((hasUniversalPoints_reprBy_elements a).isCohomEquiv_incl_iff V ?_).1
      (M.zariski_descent hV).isCohomEquiv

    ext @⟨d, x⟩ ⟨f : a.1 ⟶ d, rfl : X.map f a.2 = x⟩
    rfl

def Theory.onElements : Theory (elementsProj X ⋙ g) :=
  ⟨TorsionCoeff.onElements Θ.toTorsionCoeff,
    fun a I n ↦
      (((hasUniversalPoints_reprBy_elements a).isBijective_subfunctor
          (killingMaps (ringOf g) I) n).2.comp
        (Θ.restrict_surjective ((Variety.elementsProj X).obj a) I n)).forall.mpr
          (⟨Equiv.ofBijective _ ((hasUniversalPoints_reprBy_elements a).isBijective n) ·,
            map_pull_eq_pull_map (by exact freeAb.hom_ext fun _ _ ↦ rfl) ..⟩),
    fun a I x h m hm hI ↦ by
      obtain ⟨b, hb, h_dies⟩ := Θ.dies_near _ I x
        (fun d f ↦ h (X.elementsMk d (X.map f a.2)) ⟨f, rfl⟩) m hm hI
      exact ⟨b, hb, fun d f ↦ h_dies d.1 f.1⟩⟩

lemma Theory.isZariskiLocallyTop_ker_toZerosCoeff :
    IsZariskiLocallyTop (ringOf g)
      (zeroSection (kerComplex (I.toZerosCoeff Θ.functor)).X₁ ⊔ I.topLocus.preimage
        (toUnit _)) := by sorry

lemma Theory.isCohomDense_botLocus : IsCohomDense (I.zerosCoeff Θ.functor) I.botLocus := by sorry

def Theory.onZeros : TorsionCoeff g where
  functor := I.zerosCoeff Θ.functor
  prime_smul_eq_zero c := Quot.ind fun x ↦ congrArg _ (Θ.prime_smul_eq_zero c x)
  zariski_descent Y U hU := by

    refine ((Θ.isCohomDense_botLocus I).preimage (toUnit _)).trans fun d z n ↦ ?_

    have h_bij (e : C) (f : (reprBy d).obj e) : Bijective ((I.toZerosCoeff Θ.functor).app e) :=
      I.bijective_toZerosCoeff _ _ ((pointMap z).app e f).2
    exact (bijective_iff_of_comm_sq (map_push _ _) (push_bijective_of_points _ h_bij n)
        (push_bijective_of_points _ (fun e f ↦ h_bij e (Subtype.val f)) n)).1
      (Θ.zariski_descent hU ..)

lemma TorsionCoeff.nsmul_totalH_eq_zero (y : TotalH N M.functor) : ℓ • y = 0 := by sorry

variable [NeZero ℓ] [HasFlatValues N]

lemma shortExact_nsmul_abCoker :
    ∃ w : (ℓ • 𝟙 N) ≫ abCoker.π (ℓ • 𝟙 N) = 0,
      ShortComplex.ShortExact ⟨ℓ • 𝟙 N, abCoker.π (ℓ • 𝟙 N), w⟩ := by sorry

lemma TorsionCoeff.pullbackAlong_abCoker_pi_surjective :
    Surjective (pullbackAlong (G := M.functor) (abCoker.π (ℓ • 𝟙 N))) := by sorry

def IdealFamily.constToZeros :
    abCoker (ℓ • 𝟙 (relFreeAb I.topLocus)) ⟶ I.zerosCoeff (locConstAlong g) :=
  abCoker.desc
    (abCoker.desc (oneLocConst ≫ I.toZerosCoeff (locConstAlong g)) (by

      refine freeAb.hom_ext fun _ u ↦ (eq_zero_iff _).2 fun _ f h_bot ↦ ?_
      have h_triv : (⊥ : Ideal _) = ⊤ := h_bot.symm.trans (I.topLocus.map f u.2)
      exact congr(⟨⟨$(funext fun P ↦ P.2.1.elim (eq_top_mono bot_le h_triv)), _⟩⟩)))

    (relFreeAb.hom_ext fun _ _ ↦ congr(⟦$(by
      rw [map_nsmul, Theory.locallyConstant.prime_smul_eq_zero])⟧))

omit [NeZero ℓ] in

lemma IdealFamily.constToZeros_zsmul_mk (c : C) (n : ℤ) :
    I.constToZeros c ⟦n • relFreeAb.mk I.topLocus ⟨⟩⟧ = ⟦⟨.const _ n⟩⟧ := by sorry

omit [NeZero ℓ] in

lemma IdealFamily.isCohomEquiv_constToZeros (hΘ : Θ.functor = locConstAlong g)
    (hF : HasZariskiDescent (ringOf (φ ⋙ g)) F') :
    IsCohomEquiv F' (φ.whiskerLeft I.constToZeros) := by sorry

lemma TorsionCoeff.pullbackAlong_oneLocConst_surjective :
    Surjective (pullbackAlong (G := M.functor) (oneLocConst (g := g))) := by sorry

end Theories

end New.Variety

end
