import Lib.Cohomology.Etale.DenseSubfunctors

noncomputable section

section OpenSubfunctors

open CategoryTheory Function Set MonoidalCategory CommAlgCat RingHom Ideal Quotient

namespace New.Variety

section Definitions

variable {C : Type 1} [Category.{0} C] (k : Type) [CommRing k] (d : outParam ℕ)

structure HodgeTest where

  baseAlg : CommAlg k

  Index : Type

  [fintypeIndex : Fintype Index]

  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgeTest.fintypeIndex HodgeTest.linearOrderIndex

def affineSpace : CommAlg k ⥤ Type 1 where
  obj A := ULift (Fin d → A)
  map f := ↾fun v ↦ ⟨f ∘ v.down⟩

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k}
  (P : (K : CommAlg k) → X.obj K → Prop)

def unimodular {d : ℕ} : Subfunctor (affineSpace k d) where
  obj _ := {v | span (Set.range v.down) = ⊤}
  map := by
    delta affineSpace
    simp_all [range_comp, ← map_span, Ideal.map_top]

@[simp]
abbrev structureMap : of k k ⟶ A := ofHom (Algebra.ofId k A)

def fieldLocus : Subfunctor X where
  obj _ := {x | ∀ (K : CommAlg k) φ, IsField K.carrier → P K (X.map φ x)}
  map := by grind [=_ X.map_comp_apply]

def ComesFromPoints (s : Set (X.obj (of k k))) (K : CommAlg k) (x : X K) : Prop :=
  ∃ z ∈ s, x = X.map structureMap z

def offPoints (s : Set (X.obj (of k k))) : Subfunctor X :=
  fieldLocus (X := X) fun K x ↦ ¬ComesFromPoints s K x

def IsOpenSubfunctor : Prop :=
  ∀ (A : CommAlg k) (x : X.obj A), ∃ I : Ideal A, ∀ (B : CommAlg k) (φ : A ⟶ B),
    X.map (X := A) (Y := B) φ x ∈ V B ↔ Ideal.map φ.hom I = ⊤

variable (X) (ι : C ⥤ CommAlg k)

class IsSeparatedFunctor where

  exists_ideal (A : CommAlg k) (x y : X.obj A) : ∃ J : Ideal A, ∀ (B : CommAlg k) (φ : A ⟶ B),
    X.map (X := A) (Y := B) φ x = X.map φ y ↔ J ≤ ker φ.hom

def IsAffinelyCovered (X : CommAlg k ⥤ Type 1) : Prop :=
  IsSeparatedFunctor X ∧
  ∃ (B : CommAlg k) (y : X.obj B), IsPointwiseSurjective (ι.whiskerLeft (pointMap y))

class HasCoveringPoints where

  exists_surjective_point (B : CommAlg k) {c : C} (z : (ι ⋙ reprBy B).obj c) :
      ∃ (c' : C) (y : (ι ⋙ reprBy B).obj c'), IsPointwiseSurjective (pointMap y)

def offDiagonal : Subfunctor (X ⊗ X) := fieldLocus fun (_ : CommAlg k) x ↦ x.1 ≠ x.2

structure EtaleChart where

  coordRing : CommAlg k

  point : X.obj coordRing

  coordinate : Fin d → coordRing

  etale : (MvPolynomial.aeval (R := k) coordinate).1.Etale

  injective (A : CommAlg k) : Function.Injective (X.map (X := coordRing) (Y := A) · point)

  isOpenSubfunctor : IsOpenSubfunctor (Subfunctor.range (pointMap point))

variable {X d} (a : EtaleChart d X)

def IsSquareZero {A B : CommAlg k} (φ : A ⟶ B) : Prop := Surjective φ ∧ ker φ.hom ^ 2 = ⊥

abbrev EtaleChart.locus : Subfunctor X := Subfunctor.range (pointMap a.point)

instance EtaleChart.mono_pointMap : Mono (pointMap a.point) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.EtaleCharts.924998050._hygCtx._hyg.7", "d", "X", "a"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Definitions

section Properties

variable {k : Type} [CommRing k] {d : ℕ} {X Y : CommAlg k ⥤ Type 1} {V W : Subfunctor X}
  {A B : CommAlg k} (I : Ideal A)

lemma EtaleChart.mem_locus_iff (a : EtaleChart d X) {x : X.obj B} :
    x ∈ a.locus B ↔ ∃ φ : a.coordRing ⟶ B, X.map φ a.point = x := by sorry

lemma EtaleChart.eq_comp_of_map_point_eq (a : EtaleChart d X) (φ : A ⟶ B) {ψ : a.coordRing ⟶ A}
    {χ : a.coordRing ⟶ B} (h_map : X.map χ a.point = X.map φ (X.map ψ a.point)) : χ = ψ ≫ φ := by sorry

lemma projSpace.span_eq_top_of_isUnit {v : Fin d → A} (i : Fin d) (hi : IsUnit (v i)) :
    span (Set.range v) = ⊤ := by sorry

lemma map_eq_top_iff_forall_isField (φ : A ⟶ B) :
    I.map φ.hom = ⊤ ↔ ∀ (K : CommAlg k) (ψ : B ⟶ K), IsField K → ¬I ≤ ker (φ ≫ ψ).hom := by sorry

lemma IsOpenSubfunctor.fieldLocus_le (hV : IsOpenSubfunctor V) : fieldLocus V ≤ V := by sorry

lemma IsOpenSubfunctor.exists_basicOpen (φ : A ⟶ B) (hV : IsOpenSubfunctor V) (x : X.obj A)
    (hB : IsField B) (hx : X.map φ x ∈ V B) :
    ∃ f : A, φ f ≠ 0 ∧ ∀ (B' : CommAlg k) (ψ : A ⟶ B'), IsUnit (ψ f) → X.map ψ x ∈ V B' := by sorry

lemma isOpenSubfunctor_fieldLocus {P : (K : CommAlg k) → X.obj K → Prop}
    (h_ideal : ∀ (A : CommAlg k) (x : X.obj A), ∃ J : Ideal A, ∀ (K : CommAlg k) (φ : A ⟶ K),
      IsField K.carrier → (P K (X.map φ x) ↔ ¬J ≤ ker φ.hom)) :
    IsOpenSubfunctor (fieldLocus P) := by sorry

lemma IsOpenSubfunctor.mem_of_isSquareZero (φ : A ⟶ B) (hV : IsOpenSubfunctor V)
    (hφ : IsSquareZero φ) (x : X.obj A) (hx : X.map φ x ∈ V B) : x ∈ V A := by sorry

lemma IsOpenSubfunctor.inf (hV : IsOpenSubfunctor V) (hW : IsOpenSubfunctor W) :
    IsOpenSubfunctor (V ⊓ W) := by sorry

lemma IsOpenSubfunctor.preimage (hV : IsOpenSubfunctor V) (u : Y ⟶ X) :
    IsOpenSubfunctor (V.preimage u) := by sorry

lemma IsOpenSubfunctor.whisker_restrictAlg {E : Type} [CommRing E] [Algebra k E]
    (hV : IsOpenSubfunctor V) :
    IsOpenSubfunctor (X := restrictAlg k E ⋙ X) (V.whisker (restrictAlg k E)) := by sorry

@[simp]
lemma map_map_structureMap (φ : A ⟶ B) (z : X.obj (of k k)) :
    X.map φ (X.map structureMap z) = X.map structureMap z := by sorry

lemma isOpenSubfunctor_offPoints [IsSeparatedFunctor X] {s : Set (X.obj (of k k))} [Finite s] :
    IsOpenSubfunctor (offPoints s) := by sorry

lemma isOpenSubfunctor_offDiagonal [IsSeparatedFunctor X] : IsOpenSubfunctor (offDiagonal X) := by sorry

lemma mem_offDiagonal_of_ne [IsSeparatedFunctor X] (hA : IsField A) {x y : X.obj A} (hxy : x ≠ y) :
    (x, y) ∈ offDiagonal X A := by sorry

lemma isZariskiLocallyTop_of_open_cover {C : Type 1} [Category.{0} C] {k : Type} [CommRing k]
    {X : CommAlg k ⥤ Type 1} {Θ : C ⥤ CommAlg k} {T : Subfunctor (Θ ⋙ X)}
    (h_cover : ∀ K : CommAlg k, IsField K.carrier → ∀ x : X K, ∃ O : Subfunctor X,
      IsOpenSubfunctor O ∧ x ∈ O K ∧ O.whisker Θ ≤ T) :
    IsZariskiLocallyTop (Θ ⋙ forget₂ (CommAlg k) CommRingCat) T := by sorry

end Properties

variable {k : Type} [CommRing k] (d : outParam ℕ) (X : CommAlg k ⥤ Type 1)

class IsChartCovered where

  exists_chart (K : CommAlg k) :
      IsField K.carrier → ∀ x : X.obj K, ∃ a : EtaleChart d X, x ∈ a.locus.obj K

class HasAtlas extends IsSeparatedFunctor X where

  exists_finite_charts : ∃ (n : ℕ) (a : Fin n → EtaleChart d X),
    ∀ K : CommAlg k, IsField K.carrier → ∀ x : X.obj K, ∃ i : Fin n, x ∈ (a i).locus.obj K

end New.Variety

end OpenSubfunctors

namespace New.Variety

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Algebra TensorProduct EtaleChart
  CommAlgCat MvPolynomial Ideal IsLocalization.Away KaehlerDifferential Set Functor Fin Quotient
  AlgHom FormallyUnramified

variable {k : Type} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n : ℕ}
  (x : Fin d → R) (a : EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

instance [IsSeparatedFunctor X] [IsSeparatedFunctor Y] : IsSeparatedFunctor (X ⊗ Y) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.EtaleCharts.3058772509._hygCtx._hyg.3", "X", "Y", "inst._@.Lib.General.Geometry.EtaleCharts.3058772509._hygCtx._hyg.48", "inst._@.Lib.General.Geometry.EtaleCharts.3058772509._hygCtx._hyg.51"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev CommAlg.toAway (g : A) : CommAlgCat.of k A ⟶ CommAlgCat.of k (Localization.Away g) :=
  ofHom (IsScalarTower.toAlgHom k A (Localization.Away g))

lemma CommAlg.exists_toAway_comp_iff (g : A) (φ : A ⟶ B) :
    (∃ χ : CommAlgCat.of k (Localization.Away g) ⟶ B, toAway g ≫ χ = φ) ↔ IsUnit (φ g) := by sorry

lemma EtaleChart.point_mem_locus : a.point ∈ a.locus a.coordRing := by sorry

lemma EtaleChart.fieldLocus_eq_of_le_locus {V : Subfunctor X} (h_le : V ≤ a.locus)
    (hV : IsOpenSubfunctor (V.preimage a.locus.ι)) : fieldLocus V = V := by sorry

lemma EtaleChart.isOpenSubfunctor_of_le_locus {V : Subfunctor X} (h_le : V ≤ a.locus)
    (hV : IsOpenSubfunctor (V.preimage a.locus.ι)) : IsOpenSubfunctor V := by sorry

abbrev polyEval : MvPolynomial (Fin d) k →+* R := (aeval (R := k) x).toRingHom

abbrev EtaleChart.polyAlgebra : Algebra (MvPolynomial (Fin d) k) a.coordRing :=
  (polyEval a.coordinate).toAlgebra

attribute [local instance] EtaleChart.polyAlgebra

instance : Smooth k a.coordRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.EtaleCharts.167954567._hygCtx._hyg.3", "X", "d", "a"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma map_aeval_of_forall_eq {x : Fin d → R} {b : Fin d → A} (φ : R ⟶ A)
    (hφ : ∀ i : Fin d, φ (x i) = b i) (p : MvPolynomial (Fin d) k) :
    φ (aeval x p) = aeval b p := by sorry

variable {x} [IsNoetherianRing k]

omit [IsNoetherianRing k] in

lemma existsUnique_lift_of_etale_polyEval (h_et : (polyEval x).Etale) {π : B ⟶ A}
    (hπ : IsSquareZero π) (ζ : R ⟶ A) (b : Fin d → B) (hb : ∀ i : Fin d, π (b i) = ζ (x i)) :
    ∃! s : R ⟶ B, s ≫ π = ζ ∧ ∀ i : Fin d, s (x i) = b i := by sorry

lemma etale_polyEval_of_existsUnique_lift [FiniteType k R]
    (h_lift : ∀ ⦃A B : CommAlg k⦄ (π : B ⟶ A), IsSquareZero π → ∀ (ζ : R ⟶ A) (b : Fin d → B),
      (∀ i : Fin d, π (b i) = ζ (x i)) →
        ∃! s : R ⟶ B, s ≫ π = ζ ∧ ∀ i : Fin d, s (x i) = b i) :
    (polyEval x).Etale := by sorry

lemma etale_polyEval_iff [FiniteType k R] :
    (polyEval x).Etale ↔
      ∀ ⦃A B : CommAlg k⦄ (π : B ⟶ A), IsSquareZero π → ∀ (ζ : R ⟶ A) (b : Fin d → B),
        (∀ i : Fin d, π (b i) = ζ (x i)) →
          ∃! s : R ⟶ B, s ≫ π = ζ ∧ ∀ i : Fin d, s (x i) = b i := by sorry

lemma EtaleChart.lift_unique (a : EtaleChart d X) {π : B ⟶ A} (hπ : IsSquareZero π)
    {s t : a.coordRing ⟶ B} (h_comp : s ≫ π = t ≫ π)
    (h_coord : ∀ i : Fin d, s (a.coordinate i) = t (a.coordinate i)) :
    s = t := by sorry

def EtaleChart.restrict [FiniteType k R] {φ : a.coordRing ⟶ R} {y : X.obj R}
    (e : X.map φ a.point = y)
    (i : ∀ A : CommAlg k, Function.Injective (X.map (X := R) (Y := A) · y))
    (h : IsOpenSubfunctor (Subfunctor.range (pointMap y))) :
    EtaleChart d X where
  coordRing := R
  point := y
  coordinate := φ ∘ a.coordinate
  etale := by

    subst e
    refine etale_polyEval_iff.2 fun A B π hπ ζ v hv ↦ ?_
    obtain ⟨s, hs, h_unique⟩ := etale_polyEval_iff.1 a.etale π hπ (φ ≫ ζ) v hv

    have h_mem : X.map π (X.map s a.point) ∈ Subfunctor.range (pointMap (X.map φ a.point)) A := by
      rw [← X.map_comp_apply, hs.1, X.map_comp_apply]
      exact ⟨⟨ζ⟩, rfl⟩
    obtain ⟨⟨t : R ⟶ B⟩, ht⟩ := h.mem_of_isSquareZero π hπ _ h_mem
    obtain rfl : s = φ ≫ t := a.eq_comp_of_map_point_eq _ ht.symm

    refine ⟨t, ?_⟩
    simp_rw [← (i _).eq_iff, ← map_comp_apply, (a.injective _).eq_iff]
    exact ⟨⟨(Category.assoc φ t π).symm.trans hs.1, hs.2⟩,
      fun t' ⟨ht', ht'_coord⟩ ↦ h_unique (φ ≫ t') ⟨(Category.assoc φ t' π).trans ht', ht'_coord⟩⟩
  injective := i
  isOpenSubfunctor := h

def EtaleChart.away (g : a.coordRing) : EtaleChart d X :=
  a.restrict (φ := CommAlg.toAway g) rfl
    (i := by

      intro A φ ψ e
      have h_agree : a.coordRing.toAway g ≫ φ = a.coordRing.toAway g ≫ ψ :=
        a.eq_comp_of_map_point_eq _ ((map_comp_apply ..).trans e)
      exact hom_ext (IsLocalization.algHom_ext (Submonoid.powers g) (congrArg Hom.hom h_agree)))
    (h := by

      refine a.isOpenSubfunctor_of_le_locus ?_ ?_
      · rintro A _ ⟨χ, rfl⟩
        exact a.locus.map _ (a.mem_locus_iff.2 ⟨_, rfl⟩)
      ·

        rintro A ⟨z, ⟨ψ : a.coordRing ⟶ A⟩, rfl⟩
        refine ⟨span {ψ g}, fun B φ ↦ ULift.exists.trans ?_⟩

        simpa [← (injective ..).eq_iff, map_span]
          using! CommAlg.exists_toAway_comp_iff g (ψ ≫ φ))

lemma EtaleChart.mem_locus_away (a : EtaleChart d X) (g : a.coordRing) {B : CommAlg k}
    (φ : a.coordRing ⟶ B) :
    X.map φ a.point ∈ (a.away g).locus B ↔ IsUnit (φ g) := by sorry

lemma IsOpenSubfunctor.exists_mem_locus_and_point_mem [IsChartCovered d X] {U : Subfunctor X}
    {A : CommAlg k} {x : X.obj A} (hU : IsOpenSubfunctor U) (hA : IsField A) (hx : x ∈ U A) :
    ∃ a : EtaleChart d X, x ∈ a.locus A ∧ a.point ∈ U a.coordRing := by sorry

abbrev tensorInl : A ⟶ CommAlgCat.of k (A ⊗[k] B) := ofHom includeLeft

abbrev tensorInr : B ⟶ CommAlgCat.of k (A ⊗[k] B) := ofHom includeRight

omit [IsNoetherianRing k] in

lemma existsUnique_tensor_desc (φ : A ⟶ R) (ψ : B ⟶ R) :
    ∃! χ : CommAlgCat.of k (A ⊗[k] B) ⟶ R, tensorInl ≫ χ = φ ∧ tensorInr ≫ χ = ψ := by sorry

omit [IsNoetherianRing k] in

lemma range_pointMap_prod (a : EtaleChart d X) (b : EtaleChart n Y) :
    Subfunctor.range (pointMap (X.map tensorInl a.point, Y.map tensorInr b.point)) =
      a.locus.preimage (SemiCartesianMonoidalCategory.fst X Y) ⊓
        b.locus.preimage (SemiCartesianMonoidalCategory.snd X Y) := by sorry

def EtaleChart.prod : EtaleChart (d + n) (X ⊗ Y) :=

  mk (coordRing := CommAlgCat.of k (a.coordRing ⊗[k] b.coordRing))
    (point := (X.map tensorInl a.point, Y.map tensorInr b.point))
    (coordinate := append (fun i ↦ a.coordinate i ⊗ₜ 1) fun j ↦ 1 ⊗ₜ b.coordinate j)
    (etale := by

      have h_smooth : Smooth k (a.coordRing ⊗[k] b.coordRing) := .comp k a.coordRing _
      refine etale_polyEval_iff.2 fun A B π hπ ζ v hv ↦ ?_
      simp only [forall_fin_add, append_left, append_right] at hv ⊢
      obtain ⟨hv_left, hv_right⟩ := hv
      obtain ⟨s, ⟨hs, hs_coord⟩, hs_unique⟩ :=
        etale_polyEval_iff.1 a.etale π hπ (tensorInl ≫ ζ) _ hv_left
      obtain ⟨t, ⟨ht, ht_coord⟩, ht_unique⟩ :=
        etale_polyEval_iff.1 b.etale π hπ (tensorInr ≫ ζ) _ hv_right
      obtain ⟨χ, ⟨rfl, rfl⟩, hχ_unique⟩ := existsUnique_tensor_desc s t
      refine ⟨χ, ⟨(existsUnique_tensor_desc (tensorInl ≫ ζ) (tensorInr ≫ ζ)).unique ⟨hs, ht⟩
        ⟨rfl, rfl⟩, hs_coord, ht_coord⟩, ?_⟩

      rintro χ' ⟨rfl, h_left, h_right⟩
      exact hχ_unique χ' ⟨hs_unique _ ⟨rfl, h_left⟩, ht_unique _ ⟨rfl, h_right⟩⟩)
    (injective :=
      fun A φ ψ e ↦ by

        have h_comp : tensorInl ≫ φ = tensorInl ≫ ψ ∧ tensorInr ≫ φ = tensorInr ≫ ψ := by
          simpa [← (injective ..).eq_iff] using! Prod.ext_iff.1 e
        exact (existsUnique_tensor_desc (tensorInl ≫ ψ) (tensorInr ≫ ψ)).unique h_comp ⟨rfl, rfl⟩)

    (isOpenSubfunctor := by
      rw [range_pointMap_prod]
      exact (a.isOpenSubfunctor.preimage (SemiCartesianMonoidalCategory.fst X Y)).inf
        (b.isOpenSubfunctor.preimage (SemiCartesianMonoidalCategory.snd X Y)))

lemma EtaleChart.mem_locus_prod_iff (a : EtaleChart d X) (b : EtaleChart n Y) {x : X.obj A}
    {y : Y.obj A} : (x, y) ∈ (a.prod b).locus.obj A ↔ x ∈ a.locus.obj A ∧ y ∈ b.locus.obj A := by sorry

instance HasAtlas.isChartCovered [h : HasAtlas d X] : IsChartCovered d X := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.EtaleCharts.3172921980._hygCtx._hyg.3", "X", "d", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance IsChartCovered.prod [IsChartCovered d X] [IsChartCovered n Y] :
    IsChartCovered (d + n) (X ⊗ Y) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.EtaleCharts.1557692326._hygCtx._hyg.3", "X", "Y", "d", "n", "inst._@.Lib.General.Geometry.EtaleCharts.1557692326._hygCtx._hyg.48", "inst._@.Lib.General.Geometry.EtaleCharts.1557692326._hygCtx._hyg.51", "inst._@.Lib.General.Geometry.EtaleCharts.1557692326._hygCtx._hyg.55"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma EtaleChart.exists_locus_eq_inf (a : EtaleChart d X) [IsSeparatedFunctor X]
    (b : EtaleChart n X) : ∃ c : EtaleChart n X, c.locus = a.locus ⊓ b.locus := by sorry

section

omit [IsNoetherianRing k]

lemma EtaleChart.nonempty_basis_kaehler (a : EtaleChart d X) :
    Nonempty (Module.Basis (Fin d) a.coordRing Ω[a.coordRing⁄k]) := by sorry

lemma EtaleChart.exists_eq_iff_coordinate_eq (a : EtaleChart d X) :
    ∃ e : ↑(a.coordRing ⊗ a.coordRing), ∀ (C : CommAlg k) (χ : a.coordRing ⊗ a.coordRing ⟶ C),
      X.map χ (X.map tensorInl a.point) = X.map χ (X.map tensorInr a.point) ↔
        IsUnit (χ e) ∧ ∀ i : Fin d, χ (a.coordinate i ⊗ₜ 1 - 1 ⊗ₜ a.coordinate i) = 0 := by sorry

lemma EtaleChart.range_pointMap_eq_preimage_locus {y : Y.obj a.coordRing}
    (h : u.app a.coordRing y = a.point) :
    Subfunctor.range (pointMap y) = a.locus.preimage u := by sorry

end

def EtaleChart.comap (y : Y.obj a.coordRing) (h : u.app a.coordRing y = a.point) :
    EtaleChart d Y where
  coordRing := a.coordRing
  point := y
  coordinate := a.coordinate
  etale := a.etale

  injective A φ ψ e := a.injective A (by simpa [h] using congrArg (u.app A) e)
  isOpenSubfunctor := by
    rw [a.range_pointMap_eq_preimage_locus u h]
    exact a.isOpenSubfunctor.preimage u

lemma IsChartCovered.comap [IsChartCovered d X] (hu : IsOpenSubfunctor (Subfunctor.range u)) :
    IsChartCovered d Y := by sorry

def IsCharting (V : Subfunctor X) : Prop :=
  IsZariskiLocallyTop (forget₂ (CommAlg k) CommRingCat) V ∧
  ∀ P : CommAlg k ⥤ Ab → Prop, IsClosedClass P →
    (∀ {d : ℕ} (b : EtaleChart d X),
      (∀ j : Fin d, IsUnit (b.coordinate j)) → P (freeAb (reprBy b.coordRing))) →
    P (freeAb V.toFunctor)

open Classical in

lemma EtaleChart.etale_polyEval_coordinate_add_ite (a : EtaleChart d X) (S : Set (Fin d)) :
    (polyEval (k := k) fun j : Fin d ↦ a.coordinate j + if j ∈ S then 1 else 0).Etale := by sorry

lemma IsClosedClass.freeAb_iSup_locus [IsSeparatedFunctor X] {P : CommAlg k ⥤ Ab → Prop}
    (hP : IsClosedClass P)
    (h_unit : ∀ b : EtaleChart d X, (∀ j : Fin d, IsUnit (b.coordinate j)) →
      P (freeAb (reprBy b.coordRing)))
    {ι : Type} [Finite ι] (u : ι → EtaleChart d X)
    (hu : ∀ (p : ι) (j : Fin d), IsUnit ((u p).coordinate j)) :
    P (freeAb (⨆ p : ι, (u p).locus).toFunctor) := by sorry

lemma HasAtlas.exists_isCharting (hX : HasAtlas d X) : ∃ V : Subfunctor X, IsCharting V := by sorry

end New.Variety

section ChartedSchemes

open CategoryTheory Functor AlgebraicGeometry

namespace New.Variety

variable {C C' : Type 1} {D : Type*} [Category C] [Category C'] [Category D]
  {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {ψ : C ⥤ D} {ψ' : C' ⥤ D}
  (η : ψ' ⟶ c.functor ⋙ ψ)

lemma Comparison.isClosedClass :
    IsClosedClass fun N : D ⥤ Ab ↦ c.IsBijective (N := ψ ⋙ N) (whiskerRight η N) := by sorry

abbrev Comparison.IsBijectiveOn (P : D ⥤ Type 1) : Prop :=
  c.IsBijective (freeAbMap (Y := ψ ⋙ P) (whiskerRight η P))

class IsCharted {R : CommRingCat} (Y : Over (Spec R)) (k : Type) [CommRing k] [Algebra R k] :
    Prop where

  exists_isCharting : ∃ V : Subfunctor (algPointsOf k R Y), IsCharting V

end New.Variety

end ChartedSchemes

end
