import Lib.Cohomology.Etale.FilteredLimits
import Lib.General.Algebra.CohomologyBaseChange
import Lib.General.Geometry.EtaleCharts

noncomputable section

namespace New.Variety

section TestProperties

open CategoryTheory TensorProduct Function Ideal Period ConcreteCategory Perfection WittVector
  RingHom

variable {p : ℕ} [ThePrime p] (c : PadicTest)

def cellPoint (B : CommAlg OC) {I : Type} [n : Nonempty I] {W : I → Type} [∀ i, CommRing (W i)]
    [∀ i, IsCell p (W i)] (y : ∀ i : I, B.1 →+* W i) :
    Sigma (PadicTest.algFunctor ⋙ reprBy B) where
  fst := { Index := I, Cell := W, structureMap := (RingHom.pi y).comp (algebraMap OC B) }
  snd := ⟨ofHom { toRingHom := RingHom.pi y, commutes' := fun _ ↦ rfl }⟩

namespace PadicTest

lemma isTest : IsTest c.ProdRing := by sorry

instance : IsAbsIntegrallyClosed c.ProdRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.999337413._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isLeftRegular_p : IsLeftRegular (p : c.ProdRing) := by sorry

def tiltPiEquiv :
    Perfection (((i : c.Index) → c.Cell i) ⧸ span {(p : (i : c.Index) → c.Cell i)}) p ≃+*
      ((a : c.Index) → Perfection (c.Cell a ⧸ span {(p : c.Cell a)}) p) :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ tiltMap (p := p) (Pi.evalRingHom c.Cell i)) <|

    ((quotientMulEquiv ..).bijective_comp _).1 <|
      let split : Perfection (∀ i : c.Index, c.Cell i) p ≃ ∀ i : c.Index, Perfection (c.Cell i) p :=
        ((Equiv.piComm fun _ ↦ c.Cell).subtypeEquiv
            (by simp [funext_iff, forall_comm (α := ℕ)])).trans Equiv.subtypePiEquivPi
      (split.trans (Equiv.piCongrRight fun _ ↦ (quotientMulEquiv ..).1)).bijective

lemma dvd_of_untilt_dvd {x y : c.TiltRing} (h : x.untilt ∣ y.untilt) : x ∣ y := by sorry

lemma isPerfectTorsionFree_tilt : IsPerfectTorsionFree (tilt c) := by sorry

@[simp]
lemma ker_theta :
    ker (fontaineTheta c.ProdRing p) = span {xi.map (algebraMap OFlat (PreTilt c.ProdRing p))} := by sorry

lemma exists_isQuotientByElem (e : c.ProdRing) (he : IsIdempotentElem e) (he_ne : e ≠ 1) :
    ∃ (d : PadicTest) (f : c ⟶ d), IsQuotientByElem (B := d) ringFunctor e f := by sorry

def thetaIso : tilt ⋙ wittFunctor ⋙ algBaseChange OC ≅ algFunctor :=
  isoOfAppBijective
    ((baseChangeTranspose (tilt ⋙ wittFunctor) algFunctor).invFun
      { app c :=
          ofHom
            { toRingHom := fontaineTheta c.ProdRing p,
              commutes' := fontaineTheta_map_tiltMap c.structureMap }
        naturality _ _ f := ext_apply (fontaineTheta_map_tiltMap f.toRingHom) })
    fun c ↦ by
      constructor
      ·

        refine (injective_iff_map_eq_zero _).mpr
          ((mk_surjective _ _ _ theta_surjective).forall.mpr ?_)
        intro x hx
        obtain ⟨y, rfl⟩ : xi.map (algebraMap OFlat (PreTilt c.ProdRing p)) ∣ x :=
          mem_span_singleton.mp (c.ker_theta.le ((one_smul OC _).symm.trans hx))

        erw [map_smul _ xi, ← algebraMap_smul OC, theta_xi, zero_smul]
        rfl
      ·
        intro z
        obtain ⟨x, hx⟩ :=
          fontaineTheta_surjective_of_isAbsIntegrallyClosed (p := p) (R := c.ProdRing) z
        exact ⟨1 ⊗ₜ x, (one_smul OC _).trans hx⟩

lemma thetaIso_hom_one_tmul (x : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)) :
    thetaIso.hom c (1 ⊗ₜ x) = x.fontaineTheta c.ProdRing p := by sorry

end PadicTest

end TestProperties

section TiltAdjunction

open NeZero CategoryTheory Functor Function ConcreteCategory WittVector Perfection PadicTest Period
  CharP

variable {p : ℕ} [ThePrime p]

lemma theta_comp_bijective {R : Type*} {c : PadicTest} [CommRing R] [CharP R p] [PerfectRing R p] :
    Bijective fun f : R →+* PreTilt c.ProdRing p ↦
      (fontaineTheta c.ProdRing p).comp (WittVector.map f) := by sorry

noncomputable def homTiltIso {b : CommAlg OFlat} [PerfectRing b p] :
    tilt ⋙ reprBy b ≅ algFunctor ⋙ reprBy ((wittFunctor ⋙ algBaseChange OC) b) :=
  isoOfAppBijective
    (whiskerLeft tilt
        (pointMap (Y := wittFunctor (WittVector p OFlat) ⋙ algBaseChange OC ⋙ reprBy _) ⟨𝟙 _⟩) ≫
      whiskerRight thetaIso.hom (reprBy _))
    fun c ↦ by

      erw [← (Equiv.ulift.trans (algBaseChangeAdj.homEquiv ..)).comp_bijective,
        bijective_iff_existsUnique]
      rintro ⟨g : WittVector p b →+* c.ProdRing, hg⟩

      have h_nontrivial : Nontrivial b :=
        domain_nontrivial (fun x ↦ g (teichmuller p x)) (by simp) (by simp)
      have h_charP : CharP b p := of_ringHom_of_ne_zero (algebraMap OFlat b) p out
      obtain ⟨f, rfl, h_unique⟩ := theta_comp_bijective.existsUnique g

      have h_alg : f.comp (algebraMap OFlat b) = tiltMap c.structureMap :=
        theta_comp_bijective.injective
          (RingHom.ext fun x ↦ (hg x).trans (fontaineTheta_map_tiltMap c.structureMap x).symm)
      refine ⟨⟨ofHom ⟨f, (f.comp _).congr_fun h_alg⟩⟩, ?_, fun ⟨f'⟩ hf' ↦ ?_⟩
      · exact ext_apply fun _ ↦ c.thetaIso_hom_one_tmul _
      ·
        have h_eq : f'.hom.toRingHom = f := h_unique _ <| RingHom.ext fun x ↦
          (c.thetaIso_hom_one_tmul _).symm.trans (congrArg (fun φ ↦ φ.hom x) hf')
        exact congrArg _ (ext_apply (RingHom.congr_fun h_eq))

instance : tilt.Full := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.527347445._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : algFunctor.Faithful := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.1806012493._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : tilt.Faithful := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.3855863545._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end TiltAdjunction

section TestCover

open CategoryTheory Ideal ValuationRing Pi Filter Germ Envelope Quot Adic IsLocalization Function
  HasBaseChange PadicTest

variable {p : ℕ}

lemma preValuationRing_hyperfilter_germ {R : Type} [CommRing R] [PreValuationRing R] :
    PreValuationRing ((hyperfilter ℕ).Germ R) := by sorry

lemma surjective_shiftDiff_hyperfilter_germ {R : Type} [CommRing R] (a : ℕ) :
    Surjective (shiftDiff ((hyperfilter ℕ).Germ R) (a : (hyperfilter ℕ).Germ R)) := by sorry

lemma exists_cell_over {B : Type} [CommRing.{0} B] {m : Ideal B} (hm_prime : IsPrime m)
    (hp_reg : IsSMulRegular B p) (hp : ↑p ∈ m) :
    ∃ W : Type, ∃ (_ : CommRing W) (_ : IsCell p W) (y : B →+* W), ∀ z ∈ m, ¬IsUnit (y z) := by sorry

lemma isCell_of_isSolutionClosed {W V : Type} [CommRing W] [CommRing V] {g : W →+* V}
    (hg : Envelope.IsSolutionClosed g) [hV : IsCell p V] :
    IsCell p W := by sorry

variable [ThePrime p]

instance hasCoveringPoints_padic : HasCoveringPoints algFunctor := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.3800075636._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : algFunctor.Full := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.Descent.TestCovers.3205759562._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {C : Type _} [Category C] {A : Type} [CommRing A] {ι : C ⥤ CommAlg A}

lemma HasFlatBaseChange.isClosedClass : IsClosedClass (D := C) HasFlatBaseChange := by sorry

lemma isAffinelyCovered_reprBy (B : CommAlg A) : IsAffinelyCovered ι (reprBy B) := by sorry

variable [ι.Full] [ι.Faithful] [HasCoveringPoints ι] {Y : CommAlg A ⥤ Type 1}

open Limits CommAlgCat Quotient Subfunctor ShortComplex

omit [ι.Full] [ι.Faithful] [HasCoveringPoints ι] in

lemma isAffinelyCovered_cech {X : CommAlg A ⥤ Type 1} (hX : IsSeparatedFunctor X) {T B : CommAlg A}
    (η : B ⟶ T) (y : X.obj B) (m : ℕ) :
    IsAffinelyCovered ι (cech (reprMap η ≫ pointMap y) m) := by sorry

lemma IsAffinelyCovered.devissage_bijective {M N : C ⥤ Ab → ℕ → Type _}
    {f : (N' : C ⥤ Ab) → (n : ℕ) → M N' n → N N' n} (h : Devissage (D := C) (A := M) (B := N) f)
    (h_rep : ∀ c : C, AllBijective (f (freeAb.obj (reprBy c)))) (hY : IsAffinelyCovered ι Y) :
    AllBijective (f (freeAb.obj (ι ⋙ Y))) := by sorry

lemma IsAffinelyCovered.hasFlatBaseChange (hY : IsAffinelyCovered ι Y) :
    HasFlatBaseChange (freeAb (ι ⋙ Y)) := by sorry

lemma hasFlatBaseChange_of_iso_reprBy {B : CommAlg OC} {Y : PadicTest ⥤ Type 1}
    (e : algFunctor ⋙ reprBy B ≅ Y) :
    HasFlatBaseChange (freeAb Y) := by sorry

end TestCover

end New.Variety

end
