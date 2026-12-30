import Lib.Cohomology.Etale.BijectiveComparisons

noncomputable section

namespace New.Variety

open CategoryTheory Abelian Ext TensorProduct Functor DirectSum Function H LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

@[ext high]
lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g := by sorry

abbrev abTensorMap {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B') :
    AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ AddCommGrpCat.of (A' ⊗[ℤ] B') :=
  AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom

def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C :=
  curryObj
    { obj p :=
        { obj c := AddCommGrpCat.of (p.1.obj c ⊗[ℤ] p.2.obj c)
          map f := abTensorMap (p.1.map f) (p.2.map f) }
      map f := { app c := abTensorMap (f.1.app c) (f.2.app c) }
      map_id _ := by
        ext
        rfl
      map_comp _ _ := by
        ext
        rfl }

lemma abTensor_hom_ext {f g : abTensor F G ⟶ G'}
    (h_tmul : ∀ (c : C) (a : F.obj c) (b : G.obj c), f c (a ⊗ₜ b) = g c (a ⊗ₜ b)) : f = g := by sorry

class HasFlatValues (F : AbFunctor C) where

  flat (c : C) : Module.Flat ℤ (F.obj c)

instance (φ : C' ⥤ C) [HasFlatValues F] : HasFlatValues (C := C') (φ ⋙ F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "C'", "inst._@.Lib.Cohomology.Hodge.CupProduct.2954562177._hygCtx._hyg.4", "inst._@.Lib.Cohomology.Hodge.CupProduct.2954562177._hygCtx._hyg.7", "F", "φ", "inst._@.Lib.Cohomology.Hodge.CupProduct.2954562177._hygCtx._hyg.83"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : (abTensor F).Additive := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Hodge.CupProduct.3192028835._hygCtx._hyg.4", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : (abTensor.flip F).Additive := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Hodge.CupProduct.484681811._hygCtx._hyg.4", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasFlatValues F] : IsExactFunctor (abTensor F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Hodge.CupProduct.1521742533._hygCtx._hyg.4", "F", "inst._@.Lib.Cohomology.Hodge.CupProduct.1521742533._hygCtx._hyg.78"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [HasFlatValues F] : IsExactFunctor (abTensor.flip F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["C", "inst._@.Lib.Cohomology.Hodge.CupProduct.2447754543._hygCtx._hyg.4", "F", "inst._@.Lib.Cohomology.Hodge.CupProduct.2447754543._hygCtx._hyg.78"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[reducible]
def H.add (x y : H N F a) : H N F a := x + y

instance addCommGroupH : AddCommGroup (H N F a) := { Ext.instAddCommGroup with add := .add }

abbrev TotalH (N F : AbFunctor C) : Type 2 := DirectSum ℕ (H (C := C) N F)

@[irreducible]
def TotalH.comp : TotalH M N →+ TotalH N F →+ TotalH M F :=
  (@exists_eq (TotalH M N →+ TotalH N F →+ TotalH M F)
    (toAddMonoid fun a ↦
      (toAddMonoid fun b ↦
        ((bilinearComp M N F a b (a + b) rfl).compr₂
          (DirectSum.of (H M F) (a + b))).flip).flip)).choose

lemma TotalH.comp_def :
    (comp : TotalH M N →+ TotalH N F →+ TotalH M F) =
      toAddMonoid fun a : ℕ ↦ (toAddMonoid fun b : ℕ ↦
        ((bilinearComp M N F a b (a + b) rfl).compr₂
          (DirectSum.of (H M F) (a + b))).flip).flip := by sorry

@[local simp]
lemma TotalH.comp_of (x : H M N a) (y : H N F b) (h : a + b = n) :
    comp (DirectSum.of (H M N) a x) (DirectSum.of (H N F) b y) =
      DirectSum.of (H M F) n (x.comp y h) := by sorry

abbrev _root_.CategoryTheory.Abelian.Ext.toTotalH (x : H N F n) : TotalH N F :=
  DirectSum.of (H N F) n x

namespace TotalH

@[irreducible]
def map : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F) :=
  (@exists_eq (TotalH N F →+ TotalH (Φ N) (Φ F)) (DirectSum.map (Φ.mapExtAddHom N F))).choose

@[local simp]
lemma map_def :
    map Φ =
      (DirectSum.map (Φ.mapExtAddHom N F) : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F)) := by sorry

lemma map_map (Θ : (C' ⥤ Ab) ⥤ AbFunctor A) [IsExactFunctor (C' := A) Θ] (x : TotalH N F) :
    map Θ (map Φ x) = map (Φ ⋙ Θ) x := by sorry

def mapThenComp {K : AbFunctor C'} (u : TotalH (Φ F) K) : TotalH N F →+ TotalH (Φ.obj N) K :=
  (comp.flip u).comp (map (N := N) Φ)

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

lemma comp_assoc (y : TotalH N F) (z : TotalH F G) : comp (comp x y) z = comp x (comp y z) := by sorry

abbrev homClass (f : N ⟶ F) : TotalH N F := DirectSum.of (H N F) 0 (mk₀ f)

abbrev pullbackAlong (f : N ⟶ F) : TotalH F G →+ TotalH N G := comp (homClass f)

@[simp]
lemma map_of (x : H N F a) :
    map Φ (DirectSum.of (H N F) a x) =
      DirectSum.of (H (Φ.obj N) (Φ.obj F)) a (x.mapExactFunctor Φ) := by sorry

lemma map_homClass : map Φ (homClass f) = homClass (Φ.map f) := by sorry

lemma map_comp : map Φ (comp x y) = comp (map Φ x) (map Φ y) := by sorry

lemma map_pullbackAlong {f : G ⟶ M} :
    map Φ (pullbackAlong f x) = pullbackAlong (Φ.map f) (map Φ x) := by sorry

lemma homClass_comp (g : F ⟶ G) : homClass (f ≫ g) = comp (F := G) (homClass f) (homClass g) := by sorry

lemma map_extClass {S : ShortComplex (AbFunctor C)} (h : S.ShortExact) :
    map Φ h.extClass.toTotalH = (h.map_of_exact Φ).extClass.toTotalH := by sorry

lemma pullbackAlong_of (x : H F G n) :
    pullbackAlong f (DirectSum.of (H F G) n x) = DirectSum.of (H N G) n (H.map G f n x) := by sorry

lemma of_comp_homClass (x : H M N n) :
    comp (DirectSum.of (H M N) n x) (homClass f) = DirectSum.of (H M F) n (push M f n x) := by sorry

@[simp]
lemma comp_id : comp x (homClass (𝟙 N)) = x := by sorry

lemma pullbackAlong_eq_map : pullbackAlong f = DirectSum.map (H.map G f) := by sorry

lemma pullbackAlong_id : pullbackAlong (𝟙 M) x = x := by sorry

lemma map_id : map (𝟭 (AbFunctor C)) x = x := by sorry

lemma naturality (η : Φ ⟶ Ψ) (x : TotalH N F) :
    comp (map Φ x) (homClass (η F)) = pullbackAlong (η N) (map Ψ x) := by sorry

lemma smul_eq_comp : r • y = comp y (homClass (End.asHom (CoeffAction.act r))) := by sorry

lemma comp_smul : comp x (r • y) = r • comp x y := by sorry

variable {y}

lemma comp_assoc_of_eq {z : TotalH M F} (h : comp x y = z) (u : TotalH F G) :
    comp x (comp y u) = comp (F := G) z u := by sorry

lemma pullbackAlong_pullbackAlong (g : F ⟶ G) (u : TotalH G G') :
    pullbackAlong f (pullbackAlong g u) = pullbackAlong (f ≫ g) u := by sorry

variable (Φ) in

lemma map_comp_assoc {K : AbFunctor C'} (u : TotalH (Φ.obj F) K) :
    comp (map Φ (comp x y)) u = comp (map Φ x) (comp (map Φ y) u) := by sorry

lemma mapThenComp_comp {K : AbFunctor C'} {z : TotalH (Φ.obj M) (Φ.obj N)} {u : TotalH (Φ.obj F) K}
    (h : map Φ x = z) :
    mapThenComp Φ u (comp x y) = comp z (mapThenComp Φ u y) := by sorry

lemma comp_assoc_of_sq {z : TotalH M N'} {w : TotalH N' F} (h : comp x y = comp (N := N') z w)
    (u : TotalH F G) :
    comp x (comp y u) = comp z (comp w u) := by sorry

lemma exact_precomp {ξ : H M N e} {ζ : H G M b}
    (h_ker : ∀ {n : ℕ} {y : H M F n}, (∀ (m : ℕ) (hm : b + n = m), ζ.comp (c := m) y hm = 0) →
      y = 0 ∨ ∃ (a : ℕ) (ha : e + a = n) (x : Abelian.Ext N F a), ξ.comp (b := a) x ha = y)
    (h_comp : ζ.comp ξ rfl = 0) :
    Exact (comp (F := F) ξ.toTotalH) (comp ζ.toTotalH) := by sorry

lemma exact_triangle (h : S.ShortExact) (F : AbFunctor C) :

    Exact (pullbackAlong (G := F) S.g) (pullbackAlong S.f) ∧

    Exact (pullbackAlong (G := F) S.f) (comp h.extClass.toTotalH) ∧

    Exact (comp (F := F) h.extClass.toTotalH) (pullbackAlong S.g) := by sorry

lemma bijective_directSum_of_zero_reprBy (G : AbFunctor C) (c : C) :
    Bijective (DirectSum.of (H (freeAb (reprBy c)) G) 0) := by sorry

def sectionEquiv (G : AbFunctor C) (c : C) : G c ≃+ TotalH (freeAb (reprBy c)) G :=

  (homReprEquiv c G).symm.trans
    ((addEquiv₀ (C := AbFunctor C)).symm.trans
      (AddEquiv.ofBijective _ (bijective_directSum_of_zero_reprBy G c)))

end TotalH

lemma IsCohomEquiv.bijective_pullbackAlong (h : IsCohomEquiv G f) :
    Bijective (TotalH.pullbackAlong (G := G) f) := by sorry

variable [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) [HasFlatValues G']

def TotalH.cup : TotalH ((abTensor.obj M).obj N) ((abTensor.obj F).obj G) :=
  (y.map (abTensor M)).comp (F := abTensor F G) (x.map (abTensor.flip G))

lemma TotalH.cup_comp_homClass_left (β : F ⟶ F') :
    cup (comp x (homClass (F := F') β)) y = comp (cup x y) (homClass (abTensor.map β G)) := by sorry

lemma TotalH.cup_comp_homClass_right (γ : G ⟶ G') :
    cup x (comp y (homClass (F := G') γ)) = comp (cup x y) (homClass ((abTensor F).map γ)) := by sorry

variable {K : AbFunctor C} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

def cup {n : ℕ} (h : b + a = n) : H ((abTensor.obj M).obj N) K n :=
  push ((abTensor.obj M).obj N) μ n
    ((y.mapExactFunctor (abTensor M)).comp (x.mapExactFunctor (abTensor.flip G)) h)

lemma TotalH.cup_of (h : b + a = n) :
    comp (cup (DirectSum.of (H M F) a x) (DirectSum.of (H N G) b y)) (homClass μ) =
      DirectSum.of (H ((abTensor.obj M).obj N) K) n (Variety.cup μ x y h) := by sorry

lemma cup_map {M N N' F G : AbFunctor C} {a b n : ℕ} [HasFlatValues M] [HasFlatValues G]
    {K : AbFunctor C} (μ : (abTensor.obj F).obj G ⟶ K) (x : H M F a) (y : H N G b)
    {M' : AbFunctor C} [HasFlatValues M'] (hn : b + a = n) (α : M' ⟶ M) (β : N' ⟶ N)
    {L : AbFunctor C} {γ : L ⟶ (abTensor.obj M).obj N} {γ' : L ⟶ (abTensor.obj M').obj N'}
    (h : γ' ≫ (abTensor.map α).app N' ≫ (abTensor.obj M).map β = γ) :
    H.map K γ n (cup μ x y hn) =
      H.map K γ' n (cup μ (H.map F α a x) (H.map G β b y) hn) := by sorry

variable {F' : AbFunctor C'} {c : Comparison F F'}

lemma TotalH.pull_twist {N : C ⥤ AddCommGrpCat} {N' : AbFunctor C'} {φ : C' ⥤ C'} {x : H N F n}
    {y : H N' F' n} {A : N' ⟶ c.functor ⋙ N} {s : F' ⟶ φ ⋙ F'} (h : y = c.pull A n x)
      (σ : c.functor ⟶ φ ⋙ c.functor)
    (α : N' ⟶ φ ⋙ N') (h_coeff : whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom = c.coeffHom ≫ s)
    (h_space : α ≫ φ.whiskerLeft A = A ≫ whiskerRight σ N) :
    pullbackAlong α (map (restrictAlong φ) y.toTotalH) = comp y.toTotalH (homClass s) := by sorry

lemma Comparison.pull_comp_restrictAlong {F : AbFunctor C} {a b n : ℕ} {A : Type _} [Category A]
    {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'} {c : Comparison F F'}
    {η : Θ' ⟶ c.functor ⋙ Θ} (ξ : H N' N a) (x : H ((restrictAlong Θ).obj N) F b) (h : a + b = n) :
    TotalH.comp (ξ.mapExactFunctor (restrictAlong Θ')).toTotalH
        (c.pull (whiskerRight η N) b x).toTotalH =
      (c.pull (whiskerRight η N') n ((ξ.mapExactFunctor (restrictAlong Θ)).comp x h)).toTotalH := by sorry

lemma Comparison.pull_cup {F : AbFunctor C} {a b n : ℕ} {A : Type _} [Category A]
    {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'} {c : Comparison F F'}
    {η : Θ' ⟶ c.functor ⋙ Θ} [HasFlatValues F] [HasFlatValues F'] [HasFlatValues N]
    {μ : (abTensor.obj F).obj F ⟶ F} {μ' : (abTensor.obj F').obj F' ⟶ F'} (hμ :
      (abTensor.map c.coeffHom).app (c.functor ⋙ F) ≫ (abTensor.obj F').map c.coeffHom ≫ μ' =
        c.functor.whiskerLeft μ ≫ c.coeffHom)
    (x : H (Θ ⋙ N) F a) (y : H (Θ ⋙ N') F b) (h : b + a = n) :
    c.pull (whiskerRight η ((abTensor.obj N).obj N')) n (cup μ x y h :) =
      cup μ' (c.pull (whiskerRight η N) a x) (c.pull (whiskerRight η N') b y) h := by sorry

end New.Variety

end
