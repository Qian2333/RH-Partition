import Lib.Cohomology.Etale.BijectiveComparisons
import Lib.PadicComparison.Descent.TestCategory

namespace New.Variety

section TensorCohomology

open CategoryTheory TensorProduct Function Module Flat Abelian.Ext H Comparison LongExactSeq Functor

variable {C C' : Type 1} [Category C] [Category C']
  {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
  [Module T M] [IsScalarTower S T M]
  {Φ : C ⥤ ModuleCat S} {Φ' : C' ⥤ ModuleCat S} {φ : C' ⥤ C} {N K : AbFunctor C} {N' : AbFunctor C'}
  {n : ℕ} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

@[simp]
lemma baseChangeMap_tmul (m : M) (x : H N (moduleCoeff Φ) n) :
    baseChangeMap T M N Φ n (m ⊗ₜ x) = push N (tensorWith.mk T m Φ) n x := by sorry

noncomputable def Comparison.pullₗ (n : ℕ) :
    H N (moduleCoeff Φ) n →ₗ[S] H N' (moduleCoeff Φ') n where
  __ := (ofModuleHom φ β).pull α n
  map_smul' s := by

    apply pull_push ⟨φ, _⟩
    ext
    apply_rules [ULift.ext, LinearMap.map_smul]

lemma Comparison.pullₗ_apply (x : H N (moduleCoeff Φ) n) :
    pullₗ β α n x = (ofModuleHom φ β).pull α n x := by sorry

lemma tensorWith.whiskerLeft_mk_comp_coeffHom (m : M) :
    whiskerLeft φ (tensorWith.mk T m Φ) ≫
        (ofModuleHom (Φ := Φ ⋙ tensorWith T M) φ (whiskerRight β (tensorWith T M))).coeffHom =
      (ofModuleHom φ β).coeffHom ≫ tensorWith.mk T m Φ' := by sorry

lemma baseChangeMap_pull (x : M ⊗[S] H N (moduleCoeff Φ) n) :
    baseChangeMap T M N' Φ' n ((pullₗ β α n).lTensor M x) =
      pullₗ (Φ := Φ ⋙ tensorWith T M) (Φ' := Φ' ⋙ tensorWith T M)
        (whiskerRight β (tensorWith T M)) α n (baseChangeMap T M N Φ n x) := by sorry

lemma push_homReprEquiv_symm (γ : K ⟶ N) (A : C) (x : (K.obj A)) :
    push (freeAb (reprBy A)) γ 0 (mk₀ ((homReprEquiv A K).symm x)) =
      mk₀ ((homReprEquiv A N).symm (γ A x)) := by sorry

noncomputable def HasBaseChange.yonedaEquiv₀ (Φ : C ⥤ ModuleCat S) (A : C) :
    Φ.obj A ≃ₗ[S] H (freeAb.obj (reprBy A)) (moduleCoeff Φ) 0 :=
  AddEquiv.toLinearEquiv
    (show Φ.obj A ≃+ H (freeAb.obj (reprBy A)) (moduleCoeff Φ) 0 from
      (addEquiv₀.trans ((homReprEquiv A (moduleCoeff Φ)).trans .ulift)).symm) fun s x ↦ by

    rw [smul_eq_push]
    exact (push_homReprEquiv_symm (CoeffAction.act s : End (moduleCoeff Φ)).asHom A (.up x)).symm

lemma HasBaseChange.yonedaEquiv₀_apply (Φ : C ⥤ ModuleCat S) (A : C) (x : Φ.obj A) :
    yonedaEquiv₀ Φ A x = mk₀ ((homReprEquiv A (moduleCoeff Φ)).symm (ULift.up x)) := by sorry

lemma HasBaseChange.baseChangeMap_bijective_freeAb_reprBy (A : C) :
    AllBijective fun n : ℕ ↦ baseChangeMap T M (freeAb (reprBy A)) Φ n := by sorry

lemma hasFlatBaseChange_freeAb_reprBy (A : C) : HasFlatBaseChange (freeAb (reprBy A)) := by sorry

noncomputable def HasBaseChange.precompₗ (Φ : C ⥤ ModuleCat S) {N N' : AbFunctor C} {a n n' : ℕ}
    (e : H N' N a) (h : a + n = n') : H N (moduleCoeff Φ) n →ₗ[S] H N' (moduleCoeff Φ) n' where
  toFun := e.precomp _ h
  map_add' := map_add _
  map_smul' := by simp [smul_eq_push, push]

lemma HasBaseChange.baseChangeMap_lTensor_precompₗ {N N' : AbFunctor C} {a n n' : ℕ}
    (e : H N' N a) (h : a + n = n') (x : M ⊗[S] H N (moduleCoeff Φ) n) :
    baseChangeMap T M N' Φ n' ((precompₗ Φ e h).lTensor M x) =
      e.comp (baseChangeMap T M N Φ n x) h := by sorry

noncomputable def HasBaseChange.tensoredSeq (M : Type) [AddCommGroup M] [Module S M] [Flat S M]
    (Φ : C ⥤ ModuleCat S) {X : ShortComplex (AbFunctor C)} (hX : X.ShortExact) : LongExactSeq where
  A n := .of (M ⊗[S] H X.X₃ (moduleCoeff Φ) n)
  B n := .of (M ⊗[S] H X.X₂ (moduleCoeff Φ) n)
  C n := .of (M ⊗[S] H X.X₁ (moduleCoeff Φ) n)
  f n := ((precompₗ Φ (mk₀ X.g) n.zero_add).lTensor M).toAddMonoidHom
  g n := ((precompₗ Φ (mk₀ X.f) n.zero_add).lTensor M).toAddMonoidHom
  δ n := ((precompₗ Φ hX.extClass n.one_add).lTensor M).toAddMonoidHom
  injective_f :=
    lTensor_preserves_injective_linearMap (precompₗ Φ (mk₀ X.g) _)
      (contravariant hX (moduleCoeff Φ)).injective_f
  exact_f_g n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_f_g n)
  exact_g_delta n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_g_delta n)
  exact_delta_f n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_delta_f n)

lemma HasBaseChange.devissage [Flat S M] :
    Devissage fun (N : C ⥤ Ab) (n : ℕ) ↦ baseChangeMap T M N Φ n := by sorry

abbrev IsAcyclicAt (φ : C' ⥤ C) (F : AbFunctor C) (B : C) : Prop :=
  IsBijective (Comparison.restrict φ F) (freeAbMap (𝟙 (φ ⋙ reprBy B)))

variable {D : Type*} [Category D] {Ψ : C ⥤ D}

abbrev CoeffCompBijective {Ψ' : C' ⥤ D} (β : φ ⋙ Ψ ⟶ Ψ') (α : N' ⟶ φ ⋙ N) (F : D ⥤ ModuleCat S) :
    Prop :=
  (ofModuleHom (S := S) φ (Φ := Ψ ⋙ F) (whiskerRight β F)).IsBijective α

lemma Comparison.IsBijective.baseChangeMap_bijective_iff {β : φ ⋙ Φ ⟶ Φ'} {α : N' ⟶ φ ⋙ N}
    (hβ : (ofModuleHom φ β).IsBijective α) [Flat S M] (hN : HasFlatBaseChange N) :
    (AllBijective fun n : ℕ ↦ baseChangeMap T M N' Φ' n) ↔ CoeffCompBijective β α
      (tensorWith T M) := by sorry

end TensorCohomology

section BaseChangeAdjunction

open CategoryTheory ConcreteCategory

variable {C k S : Type _} [Category C] [CommRing k] [CommRing S] [Algebra k S]

def algBaseChangeAdj : algBaseChange S ⊣ restrictAlg k S :=
  Adjunction.mkOfHomEquiv
    {

      homEquiv A B :=
        homEquiv.trans (Equiv.symm (homEquiv.trans
          (@AlgHom.liftEquiv k S A B _ _ _ _ _ _ _ (_) (IsScalarTower.of_compHom k S B))))

      homEquiv_naturality_left_symm _ _ := ext (tmul_ext fun _ _ ↦ by rfl) }

abbrev baseChangeTranspose :
    (X : C ⥤ CommAlg k) → (Y : C ⥤ CommAlg S) →
      (((Functor.whiskeringRight C (CommAlg k) (CommAlg S)).obj (algBaseChange S)).obj X ⟶ Y) ≃
        (X ⟶ ((Functor.whiskeringRight C (CommAlg S) (CommAlg k)).obj (restrictAlg k S)).obj Y) :=
  ((algBaseChangeAdj (k := k) (S := S)).whiskerRight C).homEquiv

lemma pointMap_algBaseChange_unit_bijective (B : CommAlg k) :
    AllBijective fun A : CommAlg S ↦
      pointMap (Y := restrictAlg k S ⋙ reprBy B) ⟨algBaseChangeAdj.unit B⟩ A := by sorry

end BaseChangeAdjunction

end New.Variety

lemma New.Variety.powers_le_comap_powers (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) :
    Submonoid.powers (p : A) ≤ (Submonoid.powers (p : B)).comap f := by sorry

