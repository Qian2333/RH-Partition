import Lib.General.Algebra.CohomologyBaseChange

noncomputable section

section Completion

namespace New.Variety

open CoeffAction CategoryTheory Function Ideal TensorProduct Functor ModuleCat ULift H Finset Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

variable (π X) in

abbrev IsDerivedComplete : Prop := Bijective (shiftDiff X π)

lemma IsDerivedComplete.of_isAdicComplete (h_complete : IsAdicComplete (span {π}) X) :
    IsDerivedComplete π X := by sorry

lemma IsDerivedComplete.exists_apply_eq_of_approx (hX : IsDerivedComplete π X)
    (hE : IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X)
    (h_approx : ∀ x : F, ∃ (e : E) (y : F), g x = f e + π • g y) (x : F) :
    ∃ e : E, f e = g x := by sorry

lemma IsDerivedComplete.pi {ι : Type*} (h : IsDerivedComplete π X) :
    IsDerivedComplete π (ι → X) := by sorry

lemma IsDerivedComplete.of_retract (hE : IsDerivedComplete π E) (m : ℕ) (a : E →ₗ[W] X)
    (b : X →ₗ[W] E) (hab : ∀ x : X, a (b x) = π ^ m • x) :
    IsDerivedComplete π X := by sorry

lemma IsDerivedComplete.congr (e : E ≃ₗ[W] X) (hE : IsDerivedComplete π E) :
    IsDerivedComplete π X := by sorry

private def partialSums (π : W) (y : ℕ → X → X) : ℕ → X
  | 0 => 0
  | j + 1 => partialSums π y j + π ^ j • y j (partialSums π y j)

lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W] (hπ : Irreducible π)
    (hX : IsDerivedComplete π X) (hW : IsDerivedComplete π W)
    (hS : IsDerivedComplete (algebraMap W S π) S)
    (h_rank : Module.rank W X < Cardinal.aleph0) :
    IsDerivedComplete (algebraMap W S π) (S ⊗[W] X) := by sorry

lemma IsDerivedComplete.cohomology (h_complete : ∀ A : C, IsDerivedComplete a (Φ.obj A))
    (N : AbFunctor C) (n : ℕ) : IsDerivedComplete a (H N (moduleCoeff Φ) n) := by sorry

abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) : Prop :=
  ∃ zero_comp : End.asHom (act a) ≫ q = 0,
    (ShortComplex.mk (End.asHom (act a)) q zero_comp).ShortExact

lemma modShortExact_of_isSMulRegular_of_isReductionMod {F : C ⥤ Ab}
    {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ} (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) m)
    (h_reduction : ∀ A : C, IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) := by sorry

lemma modShortExact_of_isReductionMod {F : C ⥤ Ab} {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ}
    (h : ∀ A : C,
      IsSMulRegular (Φ.obj A) m ∧ IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) := by sorry

lemma ModShortExact.exists_smul_eq_of_push_eq_zero (h_exact : ModShortExact a q) {n : ℕ}
    (x : H N (moduleCoeff Φ) n) (hx : push N q n x = 0) :
    ∃ y : H N (moduleCoeff Φ) n, a • y = x := by sorry

def IsSMulDivisible {R : Type*} (M : Type*) [SMul R M] (c : R) : Prop :=
  Surjective (c • · : M → M)

lemma IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible (hX : IsDerivedComplete π X)
    {K : Submodule W X} (hK : IsSMulDivisible K π) {x : X} (hx : x ∈ K) : x = 0 := by sorry

lemma Comparison.IsBijective.of_mod {q' : moduleCoeff Φ' ⟶ G'} {γ : φ ⋙ G ⟶ G'}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : coeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (h_source : ∀ n : ℕ,
      IsSMulDivisible (pullₗ β α n).ker a → IsDerivedComplete a (H N (moduleCoeff Φ) n))
    (h_target : ∀ n : ℕ, IsDerivedComplete a (H N' (moduleCoeff Φ') n))
    (hγ : (of φ γ).IsBijective α) :
    (ofModuleHom φ β).IsBijective α := by sorry

lemma IsCompleteTorsionFree.isDerivedComplete [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsDerivedComplete (p : S) B := by sorry

lemma IsCompleteTorsionFree.isSMulRegular_natCast [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsSMulRegular B (p : S) := by sorry

open AdicCompletion Adic Submodule.Quotient LinearMap IsScalarTower Comparison LinearEquiv

abbrev IsCompletionBijective (p : ℕ) (j : X →ₗ[W] E) : Prop :=
  Bijective (AdicCompletion.map (span {(p : W)}) j)

lemma IsCompletionBijective.of_dvd_sub_of_pow_dvd {B' : Type*} [CommRing B'] [Algebra S B']
    (κ : B →ₐ[S] B') (h_approx : ∀ y : B', ∃ x : B, (p : B') ∣ y - κ x)
    (h_dvd : ∀ (n : ℕ) (x : B), (p : B') ^ n ∣ κ x → (p : B) ^ n ∣ x) :
    IsCompletionBijective p κ.toLinearMap := by sorry

private lemma exists_dvd_sub_algebraMap (y : PrincipalCompletion B p) :
    ∃ x : B, (p : PrincipalCompletion B p) ∣ y - algebraMap B (PrincipalCompletion B p) x := by sorry

lemma isCompletionBijective_completion :
    IsCompletionBijective p (toAlgHom S B (PrincipalCompletion B p)).toLinearMap := by sorry

lemma IsCompletionBijective.linearMap_comp_bijective {j : X →ₗ[W] E}
    (h_bij : IsCompletionBijective p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
    Bijective fun f : E →ₗ[W] Y ↦ f ∘ₗ j := by sorry

lemma IsReductionMod.comp_algebraMap {q : PrincipalCompletion B p →+ X}
    (h_red : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B (PrincipalCompletion B p)).toAddMonoidHom) := by sorry

lemma HasFlatBaseChange.isBijective_of_isReductionMod [ThePrime p]
    [IsDomain W] [IsDiscreteValuationRing W]
    [Module.Flat W S] {Θ : C ⥤ CommAlg W} {X : C ⥤ CommAlg S} (hN : HasFlatBaseChange N)
    (hW : IsCompleteTorsionFree W) (hS : IsCompleteTorsionFree S)
    (hΘ : ∀ A : C, IsCompleteTorsionFree (Θ.obj A)) (hp : Irreducible (p : W))
    (j : 𝟭 C ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X)
    (h_rank : ∀ n : ℕ, IsSMulDivisible (pullₗ j (𝟙 N) n).ker (p : S) →
      Module.rank W (H N (moduleCoeff (asModules Θ)) n) < Cardinal.aleph0)
    (hX : ∀ A : C, IsCompleteTorsionFree (X.obj A))

    (hj : ∀ (A : C) {Y : Type} [AddCommGroup Y] (q : X.obj A →+ Y),
      IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) :
    (ofModuleHom (𝟭 C) j).IsBijective (𝟙 N) := by sorry

variable (S p)

def algCompletion.of : 𝟭 (CommAlg S) ⟶ algCompletion S p where
  app B := CommAlgCat.ofHom (toAlgHom S B (PrincipalCompletion B p))
  naturality := by
    delta algCompletion
    aesop

def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  CategoryTheory.Functor.mk _ fun f ↦
    ofHom (LinearMap.restrictScalars S (AdicCompletion.map (span {↑p}) f.1))

instance : (moduleCompletion S p).Additive := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "inst._@.Lib.PadicComparison.Completion.502639004._hygCtx._hyg.11", "p"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def moduleCompletionIso :
    asModules (𝟭 (CommAlg S)) ⋙ moduleCompletion S p ≅ asModules (algCompletion S p) :=

  isoOfAppBijective (whiskerRight (whiskerRight (algCompletion.of S p) _) (moduleCompletion S p))
    (fun B ↦ isCompletionBijective_completion (B := B)) ≪≫

    Iso.symm
    (NatIso.ofComponents fun _ ↦
      (@ofLinearEquiv S _ _ _ _ _ (isAdicComplete_over_base Adic.isAdicComplete)).toModuleIso)

end New.Variety

end Completion

section CoefficientComparison

open CategoryTheory Functor

lemma New.Variety.Comparison.coeffCompBijective_id_iff_restrict {C C' : Type 1} {D : Type*}
    {S : Type} [Category C] [Category C'] [Category D] [CommRing S] {φ : C' ⥤ C}
    {N : C ⥤ AddCommGrpCat}
    {N' : AbFunctor C'} {α : N' ⟶ φ ⋙ N} {Ψ : C ⥤ D} {G : D ⥤ ModuleCat S} {M : C ⥤ ModuleCat S}
    (θ : Ψ ⋙ G ≅ M) :
    CoeffCompBijective (S := S) (𝟙 (φ ⋙ Ψ)) α G ↔ (restrict φ (moduleCoeff M)).IsBijective α := by sorry

end CoefficientComparison

end
