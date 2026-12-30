import Lib.PadicComparison.Completion
import Lib.PadicComparison.Descent.TestCovers
import Lib.PadicHodge.PeriodRings.CrystallineRings

noncomputable section

namespace New.Variety.PadicTest

variable {p : ℕ} [ThePrime p] (c : PadicTest)

abbrev GenericRing : Type := Localization.Away (p : c.ProdRing)

lemma eq_zero_of_algebraMap_genericRing (x : c.ProdRing)
    (hx : algebraMap c.ProdRing c.GenericRing x = 0) :
    x = 0 := by sorry

end New.Variety.PadicTest

section GenericFibreTests

namespace New.Variety

open CategoryTheory Function Ideal WittVector Period Algebra IsLocalization RingHom PadicTest
  Functor CommAlgCat Quot FormallySmooth FormallyUnramified

class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends ThePrime p,
  Algebra k (PadicAlgCl p), CharZero k

section

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

instance algebraGenericRing : ∀ c : PadicTest, Algebra ℂ_[p] c.GenericRing :=
  (@exists_eq _ (map _ ·.structureMap (powers_le_comap_powers p _) |>.toAlgebra)).choose

def genericStructureMap : ℂ_[p] →+* c.GenericRing := algebraMap ℂ_[p] c.GenericRing

lemma genericStructureMap_coe (x : OC) :
    c.genericStructureMap x.val = algebraMap ((i : c.Index) → c.Cell i) c.GenericRing
      (c.structureMap x) := by sorry

instance : IsScalarTower OC ℂ_[p] c.GenericRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.HodgeTate.GenericFibre.1697301300._hygCtx._hyg.5", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def thetaGeneric : Localization.Away (p : WittVector p c.TiltRing) →+* c.GenericRing :=
  IsLocalization.map c.GenericRing (fontaineTheta c.ProdRing p)
    (powers_le_comap_powers p (fontaineTheta c.ProdRing p))

lemma thetaGeneric_algebraMap_ainf (a : Ainf) :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) a) =
      c.genericStructureMap (theta a) := by sorry

lemma thetaGeneric_mu :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) mu) = 0 := by sorry

abbrev Thickening : Type := Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2

def thickeningProj :
    Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2 →+* c.GenericRing :=
  Ideal.Quotient.lift (ker c.thetaGeneric ^ 2) c.thetaGeneric (pow_le_self (by simp))

instance isLocalization_genericRing {S : Type*} [CommRing S] (f : S →+* c.ProdRing) :
    IsLocalization (Submonoid.map f (Submonoid.powers (p : S))) c.GenericRing := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicComparison.HodgeTate.GenericFibre.2123649105._hygCtx._hyg.5", "c", "S", "inst._@.Lib.PadicComparison.HodgeTate.GenericFibre.2123649105._hygCtx._hyg.10", "f"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma thickeningProj_surjective : Surjective c.thickeningProj := by sorry

lemma ker_thetaGeneric_eq_span_xi :
    ker c.thetaGeneric =
      span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} := by sorry

lemma thickeningProj_surjective_and_ker_thetaGeneric :
    Surjective c.thickeningProj ∧
      ker c.thetaGeneric =
        span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} := by sorry

lemma ker_thickeningProj_sq : ker c.thickeningProj ^ 2 = ⊥ := by sorry

lemma existsUnique_lift_thickening :
    ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening,
      ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z := by sorry

def uniqueLift : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening :=
  c.existsUnique_lift_thickening.exists.choose

lemma thickeningProj_uniqueLift (z : PadicAlgCl p) :
    c.thickeningProj (c.uniqueLift z) = c.genericStructureMap z := by sorry

lemma eq_uniqueLift (ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening)
    (hρ : ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z) :
      ρ = c.uniqueLift := by sorry

variable {c} {d : PadicTest} (f : c ⟶ d)

def mapGeneric : c.GenericRing →ₐ[ℂ_[p]] d.GenericRing where
  toRingHom := IsLocalization.map d.GenericRing f.1 (powers_le_comap_powers p f.toRingHom)
  commutes' _ := by
    simp +instances [algebraMap_toAlgebra, algebraGenericRing, IsLocalization.map_map]
    congr
    exact f.comp_algebraMap

lemma mapGeneric_algebraMap (x : c.ProdRing) :
    mapGeneric f (algebraMap c.ProdRing c.GenericRing x) =
      algebraMap d.ProdRing d.GenericRing (f.toRingHom x) := by sorry

def mapThickening : c.Thickening →ₐ[Ainf] d.Thickening :=
  quotientMapₐ (ker d.thetaGeneric ^ 2)

    ⟨IsLocalization.map _ (_ : WittVector p c.TiltRing →+* WittVector p d.TiltRing)
        (powers_le_comap_powers p _),
      fun a ↦ (map_eq ..).trans (congrArg _ (((tilt ⋙ wittFunctor).map f).1.commutes' a))⟩

    (by simp [thickeningProj_surjective_and_ker_thetaGeneric, span_singleton_pow, -AlgHom.coe_mk])

lemma thickeningProj_mapThickening :
    ∀ x : c.Thickening,
      d.thickeningProj (mapThickening f x) = mapGeneric f (c.thickeningProj x) := by sorry

lemma mapThickening_uniqueLift (z : PadicAlgCl p) :
    mapThickening f (c.uniqueLift z) = d.uniqueLift z := by sorry

def genericAlg : PadicTest ⥤ CommAlg ℂ_[p] where
  obj c := CommAlgCat.of ℂ_[p] c.GenericRing
  map f := ofHom (mapGeneric f)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext IsLocalization.map_id)
  map_comp := by aesop (add simp [mapGeneric, IsLocalization.map_map])

def genericTest : PadicTest ⥤ TestRing :=

  ObjectProperty.lift _
    { genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) CommRingCat with
      obj := _,
      map f := CommRingCat.ofHom (mapGeneric f).1 }
    fun c ↦ c.isTest.localization

end PadicTest

abbrev genericCoeff : AbFunctor PadicTest := moduleCoeff (asModules genericAlg)

lemma exists_periodAlg_iso_genericAlg :
    ∃ θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg,
      ∀ (c : PadicTest) (a : ℂ_[p]) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
        θ.hom c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w)) =
          c.genericStructureMap a * algebraMap c.ProdRing c.GenericRing
            (fontaineTheta c.ProdRing p w) := by sorry

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

instance : Algebra k ℂ_[p] := .restrictScalars k (PadicAlgCl p) _

instance : CoeffAction k genericCoeff := ⟨CoeffAction.act.comp (algebraMap k ℂ_[p])⟩

def genericOver : PadicTest ⥤ CommAlg k := genericAlg ⋙ restrictAlg k ℂ_[p]

instance : Algebra k c.Thickening :=
  (c.uniqueLift.toRingHom.comp (algebraMap k (PadicAlgCl p))).toAlgebra

def thickeningOver : PadicTest ⥤ CommAlg k where
  obj c := .of k c.Thickening
  map f := ofHom
    ⟨mapThickening f, fun a ↦ mapThickening_uniqueLift f (algebraMap k (PadicAlgCl p) a)⟩
  map_id c := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! IsLocalization.map_id x)
  map_comp f g := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! .symm (IsLocalization.map_map ..))

lemma hasZariskiDescent_genericOver {C : Type 1} [Category C] (Θ : C ⥤ PadicTest) {F : AbFunctor C}
    (h : HasPartitions (Θ ⋙ ringFunctor) F) :
    HasZariskiDescent (Θ ⋙ genericOver ⋙ forget₂ (CommAlg k) CommRingCat) F := by sorry

namespace thickeningOver

def proj : thickeningOver (k := k) ⟶ genericOver where
  app c := CommAlg.homOfRingHom c.thickeningProj fun a ↦
    c.thickeningProj_uniqueLift (algebraMap k (PadicAlgCl p) a)
  naturality c d f := by
    ext x
    exact thickeningProj_mapThickening f x

def mulMu : genericOver c →+ thickeningOver c :=
  c.thickeningProj.toAddMonoidHom.liftOfSurjective
    c.thickeningProj_surjective_and_ker_thetaGeneric.1
    ⟨AddMonoidHom.mulLeft ⟦algebraMap Ainf _ mu⟧, fun b hb ↦ by

      exact (sq _).ge.trans_eq c.ker_thickeningProj_sq (mul_mem_mul c.thetaGeneric_mu hb)⟩

lemma mulMu_thickeningProj (b : c.Thickening) :
    mulMu c (c.thickeningProj b) = (algebraMap Ainf c.Thickening mu * b : c.Thickening) := by sorry

lemma proj_mulMu : ∀ t : genericOver.obj c, proj c (mulMu c t) = 0 := by sorry

lemma mulMu_proj_mul (b : thickeningOver.obj c) :
    ∀ t : genericOver.obj c, mulMu c (proj c b * t) = b * mulMu c t := by sorry

lemma map_mulMu (d : PadicTest) (f : c ⟶ d) :
    ∀ t : genericOver.obj c, thickeningOver.map f (mulMu c t) = mulMu d (genericOver.map f t) := by sorry

lemma isLeftRegular_xi {p : ℕ} [ThePrime p] (c : PadicTest) :
    IsLeftRegular (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi) := by sorry

lemma exact_mulMu_proj :
    Surjective (proj c) ∧ Function.Injective (mulMu c) ∧ Exact (mulMu c) (proj c) := by sorry

def teichmullerLift : tilt c →* thickeningOver c :=
  (algebraMap (WittVector p c.TiltRing) c.Thickening).toMonoidHom.comp
    (@teichmuller p c.TiltRing ..)

end thickeningOver

end New.Variety

end GenericFibreTests

end
