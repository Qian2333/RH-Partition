import Lib.Cohomology.ProjectiveLine.PerfectLine
import Lib.Cohomology.ProperBaseChange.Theorem

namespace New.Variety

open CategoryTheory IsLocalRing TotalH ObjectProperty Finsupp CommAlgCat Ideal NatIso
open Function hiding comp

variable {D : Type 1} [Category D] {ℓ : ℕ} {A : Type} [CommRing A] {g : D ⥤ TestOver A}

noncomputable def IdealFamily.ofMaximalIdeal [IsLocalRing A] :
    IdealFamily (ringOf (𝟭 (TestOver A))) where
  ideal c := (maximalIdeal A).map (algebraMap A c.1)
  map_eq f := (Ideal.map_map _ _).trans (congrArg (maximalIdeal A).map f.1.1.comp_algebraMap)

lemma IsDetectedAtPoints.isOpen_setOf_map_eq_zero {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n) :
    IsOpen {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0} := by sorry

lemma IsDetectedAtPoints.eq_zero_of_setOf_map_eq_zero_eq_univ {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n)
    (h_univ : {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0} = Set.univ) :
    x = 0 := by sorry

lemma IsDetectedAtPoints.isCohomEquiv_of_isField {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (V k : TestOver A) (φ : V ⟶ k) (hV : IsField V.obj)
    (hk : IsField k.obj) :
    IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ))) := by sorry

lemma TotalH.comp_homClass_sectionEquiv (G : AbFunctor D) {e e' : D} (φ : e ⟶ e') (t : G e) :
    comp (homClass (freeAb.map (reprMap φ))) (sectionEquiv G e t) =
      sectionEquiv G e' (G.map φ t) := by sorry

lemma isLerayHirschBasis_of_forall_isField [InvertsPrime A ℓ] {F : AbFunctor D} {I : Type*}
    {d : I → ℕ} (h_detect : IsDetectedAtPoints g F)
    {θ : (i : I) → H ((restrictAlong g).obj (locConstAlong (𝟭 (TestOver A)))) F (d i)}
    {c : TestOver A}
    (h_field : ∀ k : TestOver A, (c ⟶ k) → IsField k.obj →
      IsLerayHirschBasis θ (freeAb (reprBy k))) :
    IsLerayHirschBasis θ (freeAb (reprBy c)) := by sorry

seal addCommGroupH in

lemma exists_isLerayHirschBasis_of_isCohomDense [InvertsPrime A ℓ] (M : TorsionCoeff g)
    (h_detect : IsDetectedAtPoints g M.functor)
    (h_dense : IsCohomDense M.functor (IdealFamily.ofMaximalIdeal.botLocus.whisker g))
    (j : (n : ℕ) × H ((restrictAlong g).obj (locConstAlong (𝟭 (TestOver A)))) M.functor n) :
    ∃ b : Set (Σ n : ℕ, H (restrictAlong g (locConstAlong (𝟭 (TestOver A)))) M.functor n),

      (pullbackAlong oneLocConst j.snd.toTotalH ≠ 0 → j ∈ b) ∧

      ∀ c : TestOver A,
        ⟨⟩ ∈ IdealFamily.ofMaximalIdeal.botLocus c →
        IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb (reprBy c)) := by sorry

instance TestOver.hasCoveringPoints : HasCoveringPoints (ι _ : TestOver A ⥤ CommAlg A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.Cohomology.ProjectiveLine.TiltedLineFormula.2181716933._hygCtx._hyg.10"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isAffinelyCovered_projLinePow {J : Type} :
    IsAffinelyCovered (ι _ : TestOver A ⥤ CommAlg A)
      (forget₂ (CommAlg A) CommRingCat ⋙ projLinePow J) := by sorry

lemma isDetectedAtPoints_projLine [InvertsPrime A ℓ] :
    IsDetectedAtPoints (testOfPoint A projLine) (locConstAlong (testOfPoint A projLine)) := by sorry

end New.Variety

section TiltedLineFormula

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open CategoryTheory Limits Abelian TotalH PerfectLine projLine Finsupp
open ShortComplex (exact_cokernel ShortExact)
open Function hiding comp comp_id comp_assoc

variable {C : Type 1} [Category.{0} C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

lemma TotalH.bijective_of_two_triangles {K P I W B : Type*} [AddGroup K] [AddGroup P]
    [AddGroup I] [AddGroup W] [AddGroup B] {a : B → W} {b : W →+ I} {c : I →+ B} {d : I →+ P}
    {e : P → K} {f : K →+ I} (h_first : Exact a b ∧ Exact b c ∧ Exact c a)
    (h_second : Exact d e ∧ Exact e f ∧ Exact f d) (h_bij : Bijective (d.comp b)) :
    Bijective (c.comp f) := by sorry

structure IsTodaCancellation {X Y B K : AbFunctor C} (i : W' ⟶ W) (δ : W ⟶ W) (q : W ⟶ X)
    (η : H X Y 2) (ε : Z₀ ⟶ Y) (j : B ⟶ X) (y : Z₀ ⟶ K) (ω : TotalH B K) : Prop where

  exists_lift {Q R : AbFunctor C} (g : W ⟶ Q) (r : Q ⟶ R) (s : X ⟶ R) (hi : i ≫ g = 0)
    (hδ : δ ≫ g = 0) (hr : g ≫ r = q ≫ s) : ∃ t : B ⟶ Q, t ≫ r = j ≫ s

  pullback_eq {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n))
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (Φ.map ε) m = pullbackAlong (Φ.map y) s

  surjective {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    Surjective (comp (F := F) (TotalH.map Φ ω))

lemma IsTodaCancellation.pullbackAlong_comp_map_eq {X Y B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ X} {η : H X Y 2} {ε : Z₀ ⟶ Y} {j : B ⟶ X} {y : Z₀ ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q η ε j y ω) {E : Type 1} [Category.{0} E]
    (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ] {F N : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) (τ : N ⟶ Φ Z₀)
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (τ ≫ Φ.map ε) m = pullbackAlong (τ ≫ Φ.map y) s := by sorry

lemma isCohomEquiv_pushout_desc {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E)
    [IsExactFunctor Φ] {F : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    IsCohomEquiv F (Φ.map (pushout.desc i δ h_comm)) := by sorry

seal addCommGroupH in

lemma exists_isTodaCancellation {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) (z : Z₀ ⟶ W) (hz : z ≫ δ = 0) (hS : S.ShortExact) (hT : T.ShortExact)
    (f : W ⟶ S.X₂) (α : W' ⟶ T.X₂) (κ : W ⟶ T.X₁) (n : S.X₁ ⟶ T.X₃) (α₁ : W' ⟶ S.X₁)
    (hα₁ : α₁ ≫ S.f = i ≫ f) (hδf : δ ≫ f = 0) (hα : δ' ≫ α = i ≫ κ ≫ T.f) (hn : α₁ ≫ n = α ≫ T.g) :
    ∃ (B K : AbFunctor C) (j : B ⟶ S.X₃) (y : Z₀ ⟶ K) (ω : TotalH B K),
      IsTodaCancellation i δ (f ≫ S.g) (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl)
        (z ≫ κ) j y ω := by sorry

variable {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ : Theory g)
  {S : AbFunctor C} [HasFlatValues S]

seal CategoryTheory.Abelian.Ext addCommGroupH in

lemma TorsionCoeff.sliceEquiv_mulClass (v : TotalH S M.functor) :
    sliceEquiv (M.mulClass (etaClass g).toTotalH v) =
      comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) v) M.cupClass.toTotalH := by sorry

lemma etaAt_swap (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor)
    (h_inf : pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S) x = 0)
    (q r : (projLineAlong g).sections) :
    comp (pullbackAlong (tensorPoint (freeAbSectionMap q) S) x)
        (Θ.etaAt (freeAbSectionMap r)).toTotalH =
      comp (pullbackAlong (tensorPoint (freeAbSectionMap r) S) x)
        (Θ.etaAt (freeAbSectionMap q)).toTotalH := by sorry

seal addCommGroupH in

lemma isLerayHirschBasis_lineBasis_of_injective
    (h_inj : Injective (Θ.mulClass (S := S) (etaClass g).toTotalH))
    (h_image : ∀ x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor,
      Θ.onElements.mulClass (S := elementsProj (projLineAlong g) ⋙ S)
          (etaClass (elementsProj (projLineAlong g) ⋙ g)).toTotalH (sliceEquiv x) =
        comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) Θ.cupClass.toTotalH →
      x ∈ (Θ.mulClass (etaClass g).toTotalH).range) :
    IsLerayHirschBasis Θ.lineBasis S := by sorry

seal addCommGroupH in
open TensorProduct in

lemma hasLineFormula_of_isTodaCancellation {B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ freeAb (projLineAlong g)} {j : B ⟶ freeAb (projLineAlong g)}
    {y : freeAb (onePointFunctor C) ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q (etaClass g) (tateGen g) j y ω)
    (h_acyclic : ∀ (S : AbFunctor C) [HasFlatValues S] (n : ℕ),
      Subsingleton (H (abTensor S (cokernel i)) Θ.functor n)) :
    Θ.HasLineFormula := by sorry

open Period in

private lemma exists_tilt_lift_compatibleRootsOfUnity [Algebra A ℂ_[ℓ]] :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ,
      ((χ s).untilt : ℂ_[ℓ]) = algebraMap A ℂ_[ℓ]
        ((compatibleRootsOfUnity (A := A)).val s : A) := by sorry

open AddMonoidAlgebra Period freeAb in

private lemma exists_isTodaCancellation_etaClass_of_squares [Algebra A ℂ_[ℓ]]
    (χ : Multiplicative ℚ →* OFlat)
    (f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂)
    (α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂)
    (κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁)
    (h_torus : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f)
    (h_disc : oneSub (discTwist χ) ≫ f = 0)
    (h_kummer : oneSub (pointOrTorusTwist χ) ≫ α = gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f)
    (h_gen : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A)) :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by sorry

open AddMonoidAlgebra Period freeAb in

lemma exists_isTodaCancellation_etaClass [Algebra A ℂ_[ℓ]] :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by sorry

open Period in

lemma hasLineFormula_tiltTheory (M : ModuleCat OFlat) [Algebra A ℂ_[ℓ]]
    (h_acyclic_perfect : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    (tiltTheory A M h_acyclic_perfect).HasLineFormula := by sorry

end New.Variety

end TiltedLineFormula
