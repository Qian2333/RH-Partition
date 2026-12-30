import Lib.Cohomology.Etale.DenseSubfunctors
import Lib.Cohomology.Hodge.CupProduct

section RelativeChains

open CategoryTheory ShortComplex Function MonoidalCategory AddCommGrpCat QuotientAddGroup
  AddMonoidHom FreeAbelianGroup Fintype

namespace New.Variety

variable {C : Type 1} [Category C]
  {V V' V'' : C ⥤ Type 1} {F M N : AbFunctor C} {U : Subfunctor V} {U' : Subfunctor V'}
  {U'' : Subfunctor V''} {α : M ⟶ N}

lemma relFreeAb.shortExact (U : Subfunctor V) :
    ∃ w : freeAb.map U.ι ≫ π U = 0, ShortExact ⟨freeAb.map U.ι, π U, w⟩ := by sorry

lemma relFreeAb.isCohomEquiv_iff_subsingleton_rel (U : Subfunctor V) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ ∀ n : ℕ, Subsingleton (H (relFreeAb U) F n) := by sorry

variable (v : V'' ⟶ V') (u : V' ⟶ V) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

lemma relFreeAb.mk_eq_zero {A : C} {x : V.obj A} (hx : x ∈ U A) : mk U x = 0 := by sorry

instance : HasFlatValues (freeAb V) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.RelativeChains.1485396495._hygCtx._hyg.3", "V"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma relFreeAb.mem_of_mk_mem {A : C} (S : AddSubgroup (relFreeAb U A))
    (h_gen : ∀ y : V.obj A, mk U y ∈ S) :
    ∀ s : (relFreeAb U).obj A, s ∈ S := by sorry

instance : HasFlatValues (relFreeAb U) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.RelativeChains.1594427224._hygCtx._hyg.3", "V", "U"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def freeAb.prod (X Y : C ⥤ Type 1) : freeAb (X ⊗ Y : C ⥤ Type 1) ⟶ abTensor (freeAb X) (freeAb Y) :=
  desc (fun _ x ↦ FreeAbelianGroup.of x.1 ⊗ₜ FreeAbelianGroup.of x.2) fun _ _ _ _ ↦ rfl

instance : IsIso (freeAb.prod V V') := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Etale.RelativeChains.1775861972._hygCtx._hyg.3", "V", "V'"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma relFreeAb.mem_of_map_eq_zero (φ : freeAb V' ⟶ N) {A : C} (S : AddSubgroup (N.obj A))
    (h_fib : ∀ x y : V'.obj A,
      u A x = u A y → φ A (FreeAbelianGroup.of x) - φ A (FreeAbelianGroup.of y) ∈ S)
    (h_over : ∀ x : V'.obj A, u A x ∈ U A → φ A (FreeAbelianGroup.of x) ∈ S)
    (t : (freeAb.obj V').obj A) (ht : (freeAb.map u ≫ π U) A t = 0) :
    φ A t ∈ S := by sorry

def zeroSection (N : C ⥤ Ab) : Subfunctor (N ⋙ forget Ab) where
  obj _ := {0}
  map _ := OrderBot.bot_le (ker _)

def locallyZero (F N : AbFunctor C) (A : C) : AddSubgroup (N.obj A) :=
  AddSubgroup.ofSub {s : N.obj A | IsCohomDense F ((zeroSection N).preimage (pointMap s))}

    ⟨0, IsCohomDense.of_top_le fun _ _ _ ↦ map_zero (N.map _).hom⟩

    fun _ hs _ ht ↦ (hs.inf ht).mono fun _ _ h_both ↦ (N.map _).hom.ker.add_mem h_both.1 (by aesop)

theorem cohomology_eq_zero_of_locallyZero {N : AbFunctor C}
    (h_zero : ∀ (A : C) (s : N.obj A), s ∈ locallyZero F N A) (n : ℕ) (x : H N F n) :
    x = 0 := by sorry

lemma isCohomEquiv_of_locallyZero
    (h_ker : ∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c)
    (h_coker : ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α := by sorry

lemma LocalIso.isCohomEquiv
    (h :
      (∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c) ∧
      ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α := by sorry

abbrev permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) : Subfunctor (cech p 1) where
  obj (A : C) :=
    {x : (cech p 1).obj A | ∃ e : ι ≃ ι, ∀ i : ι, f i A (x.val 1) = f (e i) A (x.val 0)}

  map := by
    delta cech
    aesop

lemma exists_transfer_map {ι : Type*} [Fintype ι] {f : ι → (V' ⟶ V'')} {p : V' ⟶ V} {p' : V'' ⟶ V}
    (h : ∀ i : ι, f i ≫ p' = p) :
    ∃ (Q : AbFunctor C) (m : freeAb.obj V' ⟶ Q) (l : Q ⟶ freeAb.obj V) (ν : Q ⟶ freeAb.obj V''),
      m ≫ l = freeAb.map p ∧
      m ≫ ν = ∑ i : ι, freeAb.map (f i) ∧
      ν ≫ freeAb.map p' = card ι • l ∧
      ∀ F : AbFunctor C, IsCohomDense F (Subfunctor.range p) →
        IsCohomDense F (permutedPairs f p) → IsCohomEquiv F (N' := Q) l := by sorry

namespace relFreeAb

def map : relFreeAb U' ⟶ relFreeAb U :=
  abCoker.desc (freeAb.map u ≫ π U) (freeAb.hom_ext fun A x ↦ mk_eq_zero (U := U) (h' A x.2))

lemma π_map : π U' ≫ map u h' = freeAb.map u ≫ π U := by sorry

@[simp]
lemma map_comp_map : map v h ≫ map u h' = map (v ≫ u) (by tauto) := by sorry

lemma shortExact_triple (U : Subfunctor V) [Mono u] :
    ∃ w : map (U' := U.preimage u) u le_rfl ≫
        map (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V) le_sup_right =
      (0 : relFreeAb (U.preimage u) ⟶ relFreeAb (Subfunctor.range u ⊔ U)),
      ShortExact ⟨map u le_rfl, map (𝟙 V) (U := Subfunctor.range u ⊔ U) le_sup_right, w⟩ := by sorry

lemma isCohomEquiv_of_le {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_dense : IsCohomDense F (U'.preimage U.ι)) :
    IsCohomEquiv F (map (𝟙 V) h_le) := by sorry

lemma excision (h : IsCohomDense F (Subfunctor.range u ⊔ U)) [m : Mono u]
    (h_pre : U' = U.preimage u) :
    IsCohomEquiv F (map u h_pre.le) := by sorry

end relFreeAb

end New.Variety

end RelativeChains

namespace New.Variety

open CategoryTheory Subfunctor CartesianMonoidalCategory Fin Comparison LongExactSeq

variable {C : Type _} [Category C]
  {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  map (homOfLe h) (id le_rfl)

lemma relFreeAb.shortExact_restrict_of_inf_eq {A B D : Subfunctor V} (hD : A ⊓ B = D) :
    ∃ w, ShortComplex.ShortExact ⟨restrict U (hD.ge.trans inf_le_right),
      map (𝟙 B.toFunctor) (U := A.preimage B.ι ⊔ U.preimage B.ι) le_sup_right, w⟩ := by sorry

private lemma homOfLe_comp_homOfLe {A B D : Subfunctor V} (h₁ : A ≤ B) (h₂ : B ≤ D) :
    homOfLe h₁ ≫ homOfLe h₂ = homOfLe (h₁.trans h₂) := by sorry

lemma relFreeAb.eq_zero_and_exists_glued_of_iSup {F : AbFunctor C} {d : ℕ}
    (S : Set (Subfunctor V)) (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n)) {r : ℕ}
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S)
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    (∀ n ≤ d, ∀ {z : H (relFreeAb (U.preimage (iSup W).ι)) F n},
      (∀ i : Fin r, H.map F (restrict U (le_iSup W i)) n z = 0) → z = 0) ∧
    ∃ y : H (relFreeAb (U.preimage (iSup W).ι)) F d,
      ∀ i : Fin r, H.map F (restrict U (le_iSup W i)) d y = x i := by sorry

lemma relFreeAb.exists_glued_class {r : ℕ} {F : AbFunctor C} {d : ℕ} (S : Set (Subfunctor V))
    (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n))
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S) (hd : IsCohomDense F (iSup W ⊔ U))
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    ∃ y : H (relFreeAb U) F d, ∀ i : Fin r, H.map F (map (W i).ι le_rfl) d y = x i := by sorry

def relFreeAb.prod (W : Subfunctor X) :
    relFreeAb (U.preimage (fst V X) ⊔ Subfunctor.preimage W (snd V X)) ⟶
      (abTensor.obj (relFreeAb U)).obj (relFreeAb W) :=
  abCoker.desc
      (freeAb.prod V X ≫
        (abTensor.map (π U)).app (freeAb.obj X) ≫ (abTensor.obj (relFreeAb U)).map (π W)) <| by

    refine freeAb.hom_ext fun A ⟨⟨v, w⟩, hx⟩ ↦ ?_
    change mk U v ⊗ₜ mk W w = 0
    obtain h | h : v ∈ U.obj A ∨ w ∈ W.obj A := hx <;> simp [mk_eq_zero h]

end New.Variety
