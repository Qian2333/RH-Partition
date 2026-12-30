import Lib.General.Algebra.LongExactSequences

noncomputable section

namespace New.Variety

section WitnessCocycles

open CategoryTheory MonoidalCategory Abelian.Ext FreeAbelianGroup QuotientAddGroup Fin ShortComplex
  abCoker H freeAb

variable {C : Type _} [Category C] {m n : ℕ} {V L : C ⥤ Type _} (R : Subfunctor (V ⊗ L))

set_option backward.isDefEq.respectTransparency false

def witnessed (m : ℕ) : C ⥤ Type _ where
  obj A := {t : V.obj A × (Fin m → L.obj A) // ∀ i : Fin m, (t.fst, t.snd i) ∈ R.obj A}
  map f := ↾fun t ↦
    ⟨(V.map f t.val.fst, fun i ↦ L.map f (t.val.snd i)), fun i ↦ R.map f (t.property i)⟩

namespace witnessed

def reindexWitness (g : Fin m → Fin n) : witnessed R n ⟶ witnessed R m where
  app _ := ↾fun t ↦ ⟨(t.val.fst, t.val.snd ∘ g), fun i ↦ t.property (g i)⟩

def boundary (m : ℕ) : freeAb.obj (witnessed R (m + 1)) ⟶ freeAb.obj (witnessed R m) :=
  ∑ j : Fin (m + 1), (-1) ^ j.val • freeAb.map (reindexWitness R j.succAbove)

lemma boundary_comp_boundary (m : ℕ) : boundary R (m + 1) ≫ boundary R m = 0 := by sorry

def boundaryFromCoker (m : ℕ) : abCoker (boundary R (m + 1)) ⟶ freeAb.obj (witnessed R m) :=
  desc (α := boundary R (m + 1)) (boundary R m) (boundary_comp_boundary R m)

lemma proj_comp_boundaryFromCoker (m : ℕ) :
    π (boundary R (m + 1)) ≫ boundaryFromCoker R m = boundary R m := by sorry

def noWitness : witnessed R 0 ≅ V :=
  NatIso.ofComponents fun A ↦
    ((Equiv.subtypeUnivEquiv fun _ ↦ nofun).trans
      (Equiv.prodUnique (V.obj A) (Fin 0 → L.obj A))).toIso

variable {R}

lemma proj_boundary_of_eq_zero {A : C} {t : (witnessed R 0).obj A}
    (h_wit : ∃ l : L.obj A, (t.val.fst, l) ∈ R.obj A) :
    (π (boundary R 0)).app A (of t) = 0 := by sorry

lemma shortExact_boundaryFromCoker :
    ∃ w : boundaryFromCoker R m ≫ π (boundary R m) = 0,
      (ShortComplex.mk (boundaryFromCoker R m) (π (boundary R m)) w).ShortExact := by sorry

lemma boundaryFromCoker_comp_π : boundaryFromCoker R m ≫ π (boundary R m) = 0 := by sorry

lemma shortExact_boundaryFromCoker_π :
    ShortExact (ShortComplex.mk (boundaryFromCoker R m) (π (boundary R m))
      boundaryFromCoker_comp_π) := by sorry

variable {U : Subfunctor V} (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
  {F : AbFunctor C} {C' : Type 1} [Category C'] {F' : AbFunctor C'} {V' L' : C' ⥤ Type _}
  {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
  (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)

def fromRel : relFreeAb U ⟶ abCoker (boundary R 0) :=
  desc (freeAb.map (noWitness R).inv ≫ π (boundary R 0))
    (freeAb.hom_ext fun A x ↦ proj_boundary_of_eq_zero (hU A x.val x.property))

def universalClass : ∀ n : ℕ, H (relFreeAb U) (abCoker (boundary R n)) n
  | 0 => mk₀ (fromRel hU)
  | n + 1 => (universalClass n).comp shortExact_boundaryFromCoker_π.extClass rfl

lemma universalClass_zero : universalClass hU 0 = mk₀ (fromRel hU) := by sorry

lemma universalClass_succ (n : ℕ) :
    universalClass hU (n + 1) =
      (universalClass hU n).comp shortExact_boundaryFromCoker_π.extClass rfl := by sorry

def cocycleClass : (abCoker (boundary R n) ⟶ F) →+ H (relFreeAb U) F n :=
  AddMonoidHom.mk' (fun y ↦ H.push (relFreeAb U) y n (universalClass hU n))
    (by simp [H.push, mk₀_add])

lemma cocycleClass_apply (y : abCoker (boundary R n) ⟶ F) :
    cocycleClass hU y = push (relFreeAb U) y n (universalClass hU n) := by sorry

lemma exists_map_extClass_comp {S T : ShortComplex (AbFunctor C)} (hS : S.ShortExact)
    (hT : T.ShortExact) (β : T.X₁ ⟶ F) {N : AbFunctor C} (x : H N S.X₃ n) (γ : S.X₂ ⟶ T.X₂)
    (y : S.X₃ ⟶ T.X₃) (h_comm : S.g ≫ y = γ ≫ T.g) :
    ∃ z : S.X₁ ⟶ F,
      (∀ (A : C) (s : S.X₁.obj A) (w : F.obj A),
        (∃ t : T.X₁.obj A, T.f.app A t = γ.app A (S.f.app A s) ∧ β.app A t = w) →
          w = z.app A s) ∧
      (H.push N y n x).comp (hT.extClass.comp (mk₀ β) rfl) rfl =
        H.push N z (n + 1) (x.comp hS.extClass rfl) := by sorry

lemma map_cocycleClass (Φ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] (β : Φ.obj F ⟶ F')
    {α : relFreeAb U' ⟶ Φ.obj (relFreeAb U)}
    (q : ∀ m : ℕ, freeAb.obj (witnessed R' m) ⟶ Φ.obj (freeAb.obj (witnessed R m)))
    (h_deg_zero : ∀ (A : C') (x : V'.obj A),
      (α ≫ Φ.map (fromRel hU)).app A (relFreeAb.mk U' x) =
        (q 0 ≫ Φ.map (π (boundary R 0))).app A (of ((noWitness R').inv.app A x)))
    (h_reindex : ∀ (m n : ℕ) (g : Fin m → Fin n),
      freeAb.map (reindexWitness R' g) ≫ q m = q n ≫ Φ.map (freeAb.map (reindexWitness R g)))
    (y : abCoker (boundary R n) ⟶ F) :
    ∃ y' : abCoker (boundary R' n) ⟶ F',
      π (boundary R' n) ≫ y' = q n ≫ Φ.map (π (boundary R n) ≫ y) ≫ β ∧
      H.map F' α n (H.push (Φ.obj (relFreeAb U)) β n ((cocycleClass hU y).mapExactFunctor Φ)) =
        cocycleClass hU' y' := by sorry

lemma pull_cocycleClass (c : Comparison F F') (u : V' ⟶ c.functor ⋙ V) (v : V' ⊗ L' ⟶ c.functor ⋙ L)
    (hR : ∀ A : C', ∀ x ∈ R'.obj A, (u.app A x.1, v.app A x) ∈ R.obj (c.functor.obj A))
    {y : abCoker (boundary R n) ⟶ F} {y' : abCoker (boundary R' n) ⟶ F'}
    (hy : ∀ (A : C') (t : (witnessed R' n).obj A),
      c.coeffHom.app A ((π (boundary R n) ≫ y).app (c.functor.obj A)
          (of ⟨(u.app A t.1.1, fun i : Fin n ↦ v.app A (t.1.1, t.1.2 i)),
            fun i : Fin n ↦ hR A _ (t.2 i)⟩)) =
        (π (boundary R' n) ≫ y').app A (of t))
    {α : relFreeAb U' ⟶ c.functor ⋙ relFreeAb U}
    (hα : ∀ (A : C') (x : V'.obj A),
      α.app A (relFreeAb.mk U' x) = relFreeAb.mk U (u.app A x)) :
    c.pull α n (cocycleClass hU y) = cocycleClass hU' y' := by sorry

end witnessed

end WitnessCocycles

section CechDescent

open CategoryTheory MonoidalCategory Subfunctor ShortComplex CartesianMonoidalCategory witnessed
  abCoker cech Function Limits

variable {C C' D : Type _} [Category C] [Category C'] [Category D] {Y E : D ⥤ Type 1}
  (F) (p : E ⟶ Y) {P : D ⥤ Ab → Prop} {A B : (D ⥤ Ab.{1}) → ℕ → Type*}
  (f : ∀ (N : D ⥤ Ab) (n : ℕ), A N n → B N n)

def IsClosedClass (P : (D ⥤ Ab.{1}) → Prop) : Prop :=
  (∀ N : D ⥤ Ab, 𝟙 N = 0 → P N) ∧
  ∀ S : ShortComplex (CategoryTheory.Functor.{_, 1, _, 2} D Ab),
    ShortExact S → P S.X₁ → (P S.X₂ ↔ P S.X₃)

lemma IsClosedClass.iff_of_isIso (hP : IsClosedClass P) {M N : D ⥤ Ab} (g : M ⟶ N) [IsIso g] :
    P M ↔ P N := by sorry

lemma H.subsingleton_of_id_eq_zero {N : AbFunctor C} (h_id : 𝟙 N = 0) (F : AbFunctor C) (n : ℕ) :
    Subsingleton (H N F n) := by sorry

structure StepwiseFourLemma where

  bijectiveUpTo_quotient {X : ShortComplex (CategoryTheory.Functor.{_, 1, _, 2} D Ab)} {r : ℕ} :
      ShortExact X → BijectiveUpTo (f X.X₂) r → BijectiveUpTo (f X.X₁) (r - 1) →
        BijectiveUpTo (f X.X₃) r

structure Devissage extends StepwiseFourLemma f where

  isClosedClass : IsClosedClass (AllBijective <| f ·)

lemma Comparison.devissage {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F')
    (Φ : (D ⥤ Ab) ⥤ C ⥤ AddCommGrpCat) {Φ' : (D ⥤ Ab) ⥤ C' ⥤ AddCommGrpCat}
    (η : Φ' ⟶ Φ ⋙ restrictAlong c.functor) [IsExactFunctor Φ] [IsExactFunctor Φ'] :
    Devissage fun (N : D ⥤ Ab) (n : ℕ) ↦ c.pull (η N) n := by sorry

variable {f}

instance : IsIso (proj p 0 0) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["D", "inst._@.Lib.Cohomology.Etale.BijectiveComparisons.1363137888._hygCtx._hyg.11", "Y", "E", "p"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

theorem cech_descent_step (h_four : StepwiseFourLemma f) {r : ℕ}
    (hE : BijectiveUpTo (f (freeAb E)) r)
    (h_cech : ∀ m : ℕ, BijectiveUpTo (f (freeAb (cech p m))) (r - 1)) :
    BijectiveUpTo (f (freeAb (range p).toFunctor)) r := by sorry

lemma Devissage.allBijective_freeAb_range_of_cech (h_dev : Devissage f)
    (h_cech : ∀ m : ℕ, AllBijective (f (freeAb (cech p m)))) :
    AllBijective (f (freeAb (range p).toFunctor)) := by sorry

def IsCover : Prop := IsCohomEquiv F (freeAb.map (Subfunctor.range p).ι)

lemma IsPointwiseSurjective.isCover {F : AbFunctor D} (hp : IsPointwiseSurjective p) :
    IsCover F p := by sorry

end CechDescent

section BijectiveEquivalence

open CategoryTheory Limits cech fibreProd Fin

variable {C : Type _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W}
  {v : V ⟶ E}

lemma IsCohomEquiv.of_bijective {F : AbFunctor C} (hp_bij : AllBijective fun B : C ↦ p B) :
    IsCohomEquiv F (freeAb.map p) := by sorry

@[local simp]
lemma isPullback_iff :
    IsPullback v q p u ↔
      (∀ (B : C) (z : V.obj B), p B (v B z) = u B (q B z)) ∧
      ∀ (B : C) (w : W.obj B) (x : E.obj B),
        p B x = u B w → ∃! z : V.obj B, q B z = w ∧ v B z = x := by sorry

lemma isPullback_fibreProd : IsPullback (snd u p) (fst u p) p u := by sorry

lemma isPullback_cech {m : ℕ} :
    IsPullback (Y := cech p m) (proj p (m + 1) 0)
      { app _ := ↾fun e ↦ ⟨fun j : Fin (m + 1) ↦ e.val j.succ, by grind⟩ } p (proj p m 0 ≫ p) := by sorry

end BijectiveEquivalence

section BijectiveComparisons

open CategoryTheory Abelian Function Functor Subfunctor Ext H IsCohomEquiv ConcreteCategory cech
  Arrow BijectiveUpTo sigma IsPointwiseSurjective fibreProd Iso

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

def Comparison.IsBijective {N : AbFunctor C} {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) : Prop :=
  ∀ n : ℕ, Bijective (c.pull (N := N) (N' := N') α n)

lemma isCohomEquiv_iff_isBijective {α : N ⟶ G} :
    IsCohomEquiv F α ↔ (Comparison.id F).IsBijective α := by sorry

alias ⟨IsCohomEquiv.bij, Comparison.IsBijective.eqv⟩ := isCohomEquiv_iff_isBijective

lemma H.push_bijective_of_isIso {γ : F ⟶ G} (hγ : IsIso γ) (n : ℕ) : Bijective (push N γ n) := by sorry

lemma pointMap_comp (y : E.obj A) (p : E ⟶ Y) : pointMap y ≫ p = pointMap (p A y) := by sorry

lemma projective_and_eval_bijective (F : C ⥤ Ab) {B : C} (z : Y.obj B)
    (hz : AllBijective fun A : C ↦ pointMap z A) :
    Projective (freeAb Y) ∧ Bijective fun s : freeAb Y ⟶ F ↦ s B (FreeAbelianGroup.of z) := by sorry

lemma pointMap_id_bijective_of_fullyFaithful (ψ : C ⥤ C') [ψ.Full] [ψ.Faithful] (c : C) :
    AllBijective fun d : C ↦
      pointMap (Y := ψ ⋙ reprBy (ψ.obj c)) (A := c) ⟨𝟙 (ψ.obj c)⟩ d := by sorry

namespace Comparison

noncomputable def homOfValue : F.obj A →+ (freeAb.obj Y' ⟶ F') :=
  AddMonoidHom.mk' (fun x ↦ freeAbMap u ≫ whiskerLeft c.functor ((homReprEquiv A F).symm x) ≫
    c.coeffHom)
    (by bound)

variable {c} {c' : Comparison F' F''} {α : N' ⟶ c.functor ⋙ N} {α' : N'' ⟶ c'.functor ⋙ N'}

lemma IsBijective.trans_iff (h_bij' : c'.IsBijective α') {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N}
    (hγ : α' ≫ whiskerLeft c'.functor α = γ) :
    (c.trans c').IsBijective γ ↔ c.IsBijective α := by sorry

lemma IsBijective.trans (h_bij : c.IsBijective α) (h_bij' : c'.IsBijective α')
    {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N} (hγ : α' ≫ whiskerLeft c'.functor α = γ) :
    (c.trans c').IsBijective γ := by sorry

lemma isBijective_iff_of_coeff_iso {β : c.functor ⋙ G ⟶ G'} (γ : F ⟶ G) (γ' : F' ⟶ G') [IsIso γ]
    [IsIso γ'] (w : whiskerLeft c.functor γ ≫ β = c.coeffHom ≫ γ') :
    c.IsBijective α ↔ IsBijective ⟨c.functor, β⟩ α := by sorry

lemma homOfValue_app (x : F.obj A) (B : C') (y : Y'.obj B) :
    c.homOfValue u x B (FreeAbelianGroup.of y) = c.coeffHom B (F.map (u B y).down x) := by sorry

attribute [instance] subsingleton_of_projective

variable {u}

lemma isBijective_reprBy_iff :
    c.IsBijective (freeAbMap u) ↔
      Bijective (c.homOfValue u) ∧ ∀ n : ℕ, Subsingleton (H (freeAb Y') F' (n + 1)) := by sorry

lemma isBijective_of_repr (z : Y'.obj B) (hz : AllBijective fun D : C' ↦ pointMap z D)
    (h_coeff : Bijective fun x : F.obj A ↦ c.coeffHom B (F.map (u B z).down x)) :
    c.IsBijective (freeAbMap u) := by sorry

end Comparison

end BijectiveComparisons

section ComparisonDescent

open CategoryTheory Abelian Function Functor Subfunctor Ext H IsCohomEquiv ConcreteCategory cech
  Arrow BijectiveUpTo sigma IsPointwiseSurjective fibreProd Iso

variable {C C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {Y E : C ⥤ Type 1} {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} {c : Comparison F F'}
  {u : Y' ⟶ c.functor ⋙ Y} {v : E' ⟶ c.functor ⋙ E} {p : E ⟶ Y} {p' : E' ⟶ Y'}

namespace Comparison

lemma IsBijective.precomp_of_bijective (h_bij : c.IsBijective (freeAbMap u))
    {v : E' ⟶ c.functor ⋙ Y}
    (p' : E' ⟶ Y') (w : p' ≫ u = v) (hp' : AllBijective fun B : C' ↦ p' B) :
    c.IsBijective (freeAbMap v) := by sorry

lemma bijectiveUpTo_of_cech_pred (w : p' ≫ u = v ≫ c.functor.whiskerLeft p) (hp : IsCover F p)
    (hp' : IsCover F' p') (hv : c.IsBijective (freeAbMap v))
    (h_cech : ∀ m : ℕ, BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap (Y := cech p m)
      (Y' := cech p' m) ((cechFunctor m).map (homMk' v u w.symm))) n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r := by sorry

lemma isBijective_of_fibres (t : E ⟶ Y) (h_pb : IsPullback v p' (c.functor.whiskerLeft t) u)
    (h_fibre : ∀ (A : C) (x : E.obj A),
      c.IsBijective (freeAbMap (snd u (whiskerLeft c.functor (pointMap (t A x)))))) :
    c.IsBijective (freeAbMap v) := by sorry

variable (c u) in

structure IsUnivPoint {A : C} (y : Y.obj A) {B : C'} (x : Y'.obj B) (s : A ⟶ c.functor.obj B) :
  Prop where

  apply_eq_map : u B x = Y.map s y

  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ c.functor.obj D) (hz : u D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ c.functor.map g = f

  coeff_bijective : Bijective fun a : F.obj A ↦ c.coeffHom B (F.map s a)

variable (c u) in

def HasUniversalPoints : Prop :=
  ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ c.functor.obj B),
    c.IsUnivPoint u y x s

lemma HasUniversalPoints.isBijective_of_isPullback (h_points : c.HasUniversalPoints u)
    (p' : E' ⟶ Y') (t : E ⟶ Y) (h_pb : IsPullback v p' (c.functor.whiskerLeft t) u) :
    c.IsBijective (freeAbMap v) := by sorry

lemma HasUniversalPoints.isBijective (h_points : c.HasUniversalPoints u) :
    c.IsBijective (freeAbMap u) := by sorry

lemma HasUniversalPoints.isBijective_subfunctor (h_points : c.HasUniversalPoints u)
    (U : Subfunctor Y) :
    c.IsBijective (freeAbMap (Y := toFunctor U) ((U.whisker c.functor).fromPreimage u)) := by sorry

lemma HasUniversalPoints.isCohomEquiv_incl_iff (h_points : c.HasUniversalPoints u)
    (U : Subfunctor Y) {S : Subfunctor Y'} (hS : S = (U.whisker c.functor).preimage u) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ IsCohomEquiv F' (freeAb.map S.ι) := by sorry

lemma isBijective_of_adj {U : C ⥤ C'} (a : φ ⊣ U) :
    IsBijective (F := φ ⋙ F) ⟨U, whiskerRight a.counit F⟩ (freeAbMap (𝟙 (U ⋙ Y'))) := by sorry

lemma bijectiveUpTo_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp_equiv : IsCohomEquiv F (freeAb.map p)) (hp'_equiv : IsCohomEquiv F' (freeAb.map p')) :
    BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r ↔
      BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap v) n) r := by sorry

lemma isBijective_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp_equiv : IsCohomEquiv F (freeAb.map p)) (hp'_equiv : IsCohomEquiv F' (freeAb.map p')) :
    c.IsBijective (freeAbMap u) ↔ c.IsBijective (freeAbMap v) := by sorry

end Comparison

end ComparisonDescent

end New.Variety

end
