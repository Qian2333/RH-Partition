import Lib.PadicComparison.Descent.AlmostDescent

noncomputable section

section WangSequence

open CategoryTheory Function FreeAbelianGroup AddCommGrpCat

namespace New.Variety

variable (C : Type 1) {C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {U : C ⥤ Type 1}

abbrev TimesBNat : Type 1 := C × SingleObj (Multiplicative ℕ)

abbrev TimesBNat.fst : TimesBNat C ⥤ C := .mk (·.1) (·.1)

abbrev TimesBNat.incl : C ⥤ TimesBNat C where
  obj X := (X, ⟨⟩)
  map f := (f, 𝟙 _)

open TimesBNat Abelian.Ext Comparison freeAb ShortComplex LongExactSeq MonoidalCategory
  CartesianMonoidalCategory AddChar

variable {C} (Y : TimesBNat C ⥤ Type 1)

abbrev TimesBNat.natWithShift : TimesBNat C ⥤ Type 1 :=
  { obj X := X.2, map f := f.2 } ⋙ uliftCoyoneda ⟨⟨⟩⟩

def TimesBNat.shiftEnd : AddChar ℕ (End (incl C ⋙ Y)) :=
  toMonoidHomEquiv.invFun ((Y.curryObj.flip.mapEnd _).comp (SingleObj.toEnd _).toMonoidHom)

variable {Y} (F) in

abbrev IsLine (a : Y ⟶ TimesBNat.fst C ⋙ U) : Prop := IsBijective (.restrict _ F) (freeAbMap a)

lemma TimesBNat.isLine_fst {X : C ⥤ Type 1} :
    IsLine F (SemiCartesianMonoidalCategory.fst (fst C ⋙ X) natWithShift) := by sorry

private def wangRetraction {X : Type 1} (t : X → X) : ℕ → X → FreeAbelianGroup (X × ULift.{1} ℕ)
  | 0, _ => 0
  | k + 1, x => wangRetraction t k (t x) - of (x, ⟨k⟩)

private lemma TimesBNat.shiftEnd_naturality {D D' : TimesBNat C} (f : D ⟶ D') :
    (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).map f ≫
        (↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D'.1 x.1 :
          (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).obj D' ⟶ Y.obj D') =
      (↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1 :
          (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).obj D ⟶ Y.obj D) ≫ Y.map f := by sorry

lemma TimesBNat.shortExact_induced :
    ∃ w, ShortExact (ShortComplex.mk
      (X₂ := freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift)) (X₃ := freeAb.obj Y)

      (Sub.sub (freeAb.map ((fst C).whiskerLeft (shiftEnd Y 1).asHom ▷ natWithShift))
        (freeAb.map ((fst C ⋙ incl C ⋙ Y) ◁ { app _ := ↾ULift.map.{_, _, 1, 1} Nat.succ })))

      (freeAb.map ⟨fun D : TimesBNat C ↦ ↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1,
        fun _ _ f ↦ shiftEnd_naturality Y f⟩)
      w) := by sorry

def TimesBNat.wangSub :
    freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) ⟶
      freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) :=
  freeAb.map ((fst C).whiskerLeft (shiftEnd Y 1).asHom ▷ natWithShift) -
    freeAb.map ((fst C ⋙ incl C ⋙ Y) ◁ ({ app _ := ↾ULift.map.{_, _, 1, 1} Nat.succ } :
      (natWithShift : TimesBNat C ⥤ Type 1) ⟶ natWithShift))

def TimesBNat.wangPow : freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) ⟶ freeAb.obj Y :=
  freeAb.map ⟨fun D ↦ ↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1,
    fun _ _ f ↦ shiftEnd_naturality Y f⟩

lemma TimesBNat.wangSub_comp_wangPow : wangSub Y ≫ wangPow Y = 0 := by sorry

abbrev TimesBNat.wangComplex : ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{1}) :=
  .mk (wangSub Y) (wangPow Y) (wangSub_comp_wangPow Y)

lemma TimesBNat.shortExact_wangComplex : (wangComplex Y).ShortExact := by sorry

abbrev KoszulExact {A : Sort*} {B : Type*} [Sub B] (i : A → B) (g : B → B) : Prop :=
  Injective i ∧ fixedPoints g ⊆ Set.range i ∧ Surjective (g - id)

lemma IsLine.of_acyclic {Y : TimesBNat C ⥤ Type 1} {ψ : C ⥤ C'} {A : C} {E : C'}
    {q : Y ⟶ TimesBNat.fst C ⋙ reprBy A} (e : ψ ⋙ reprBy E ≅ incl C ⋙ Y) (hψ : IsAcyclicAt ψ F' E)
    (i : ψ.obj A ⟶ E) (g : E ⟶ E)
    (hq_eq_comp : ∀ (D : C) (f : (ψ ⋙ reprBy E).obj D),
      ψ.map (q ((incl C).obj D) (e.hom D f)).down = i ≫ f.down)
    (h_shift_square : CommSq (ψ.whiskerLeft (reprMap g)) e.hom e.hom (shiftEnd Y 1).asHom)
    (h_koszul : KoszulExact (F'.map i) (F'.map g)) :
    IsLine (ψ ⋙ F') q := by sorry

end New.Variety

end WangSequence

namespace New.Variety

section RootSystems

open TimesBNat CategoryTheory Period PreTilt MonoidHom SingleObj

variable {p : ℕ} [ThePrime p]

abbrev epsPowNNRat : Multiplicative ℚ≥0 →* OFlat :=
  epsPow.comp NNRat.coeHom.toAddMonoidHom.toMultiplicative

abbrev underlyingSet.{u} : CommAlg OC ⥤ Type u := forget (CommAlg OC) ⋙ uliftFunctor.{u}

def compatibleRoots : TimesBNat (CommAlg OC) ⥤ Type 1 where
  obj A := ULift (Multiplicative ℚ≥0 →* A.1)

  map {_ B} f := ↾fun χ ↦
    ⟨(fun φ ↦ (algebraMap OC B.1).1.comp (untilt.comp epsPowNNRat) * φ)^[f.2.toAdd]
      (MonoidHom.comp f.1.hom χ.1)⟩
  map_id _ := by
    ext
    simp [id_as_one]
  map_comp _ _ := by
    ext
    simp [comp_as_mul, toAdd_mul (α := ℕ), pow_add, mul_assoc]

def compatibleRoots.atOne : compatibleRoots ⟶ TimesBNat.fst (CommAlg OC) ⋙ underlyingSet where
  app _ := ↾fun χ ↦ ⟨χ.1 (Multiplicative.ofAdd 1)⟩
  naturality A B f := by

    ext χ
    let η : Multiplicative ℚ≥0 →* B.1 := (algebraMap OC B.1).1.comp (untilt.comp epsPowNNRat)
    change ULift.up ((η * ·)^[f.2.toAdd] (MonoidHom.comp f.1.hom χ.1) (.ofAdd 1)) =
      ⟨f.1.hom (χ.1 (.ofAdd 1))⟩
    simp [η]

variable {C : Type 1} [Category C] (F : AbFunctor C) (ψ : C ⥤ CommAlg OC)

abbrev compatibleRootsAt {A : C} (y : (ψ ⋙ underlyingSet).obj A) :
    C × SingleObj (Multiplicative ℕ) ⥤ Type 1 :=
  fibreProd ((ψ.prod (𝟭 (SingleObj (Multiplicative ℕ)))).whiskerLeft compatibleRoots.atOne)
    ((TimesBNat.fst C).whiskerLeft (pointMap (Y := ψ ⋙ underlyingSet) (A := A) y))

abbrev CompatibleRootsAreLines : Prop :=
  ∀ (A : C) (y : (ψ ⋙ underlyingSet) A), IsUnit y.down →
    IsLine F (Y := compatibleRootsAt ψ y) (fibreProd.snd ..)

end RootSystems

section KummerTorsor

open CategoryTheory Function CommAlgCat Filter Period Finset Pi IsScalarTower Fin ShortComplex
  ModuleCat PreTilt Nat AddConstMapClass

variable {p : ℕ} [ThePrime p] (R : Type _) [CommRing R] [Algebra OFlat R]

def periodicSeq : Subalgebra R (ℕ → R) where
  carrier := {f : ℕ → R | ∀ᶠ n : ℕ in atTop, Periodic f n !}
  mul_mem' hf hg := (hf.and hg).mono fun _ h ↦ h.1.mul h.2
  add_mem' hf hg := (hf.and hg).mono fun _ h ↦ h.1.add h.2
  algebraMap_mem' _ := Eventually.of_forall fun _ _ ↦ rfl

@[local simp]
def periodicSeq.shift : periodicSeq R →ₐ[OFlat] periodicSeq R where
  toFun f := ⟨f.1 ∘ Nat.succ, f.2.mono (by grind [Periodic])⟩
  map_one' := by aesop
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop
  commutes' := by aesop

open periodicSeq Multiplicative NeZero NNRat IsCell Submonoid Equiv MonoidalCategory

variable {R} {M : ModuleCat OFlat} {D E : Type*} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]

instance {n : ℕ} : NeZero n ! := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma periodicSeq.mem_of_periodic {f : ℕ → R} (n : ℕ) (hn_pos : 0 < n) (h_periodic : Periodic f n) :
    f ∈ periodicSeq R := by sorry

lemma periodicSeq.koszulExact_shift :
    KoszulExact ((moduleCoeff (tensorCoeff M)).map
      (CommAlgCat.ofHom (toAlgHom OFlat R (periodicSeq R))))
      ((moduleCoeff (tensorCoeff M)).map (CommAlgCat.ofHom (shift R))) := by sorry

lemma periodicSeq.exists_eq_eval {ι : Sort*} [Finite ι] (ψ : periodicSeq R →+* D)
    (w : ι → periodicSeq R) :
    ∃ k : ℕ, ∀ i : ι, ψ (w i) = ψ (algebraMap R (periodicSeq R) ((w i).val k)) := by sorry

lemma periodicSeq.existsUnique_hom (f : R →+* D) (s : D → E) (ζ r u : Multiplicative ℚ≥0 →* E)
    (x : Multiplicative ℚ≥0 → periodicSeq R)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0) (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSeq R →+* D,
      ϕ.comp (algebraMap R (periodicSeq R)) = f ∧ ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by sorry

omit [ThePrime p] [Algebra OFlat R] in

lemma periodicSeq.perfectRing [ExpChar R p] [PerfectRing R p] : PerfectRing (periodicSeq R) p := by sorry

lemma injective_of_isCell {T : Type} [CommRing T] [IsCell p T] (g : OC →+* T) :
    Function.Injective g := by sorry

private def PadicTest.baseOfHom {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) : c ⟶ D :=
  tilt.preimage (X := c) (ofHom (ϕ.comp (toAlgHom OFlat c.TiltRing (periodicSeq c.TiltRing))))

private lemma PadicTest.tiltMap_baseOfHom_apply {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) (y : c.TiltRing) :
    tiltMap (baseOfHom ϕ).1 y = ϕ (algebraMap c.TiltRing (periodicSeq c.TiltRing) y) := by sorry

private lemma PadicTest.baseOfHom_eq_of_forall_algebraMap {c D : PadicTest}
    {ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing} {f : c ⟶ D}
    (h_const :
      ∀ y : c.TiltRing, ϕ (algebraMap c.TiltRing (periodicSeq c.TiltRing) y) = tiltMap f.1 y) :
    baseOfHom ϕ = f := by sorry

private lemma PadicTest.untilt_map_eq_mul_of_forall {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) (t : c.ProdRing)
    (w w' : periodicSeq c.TiltRing) (hw : ∀ k : ℕ, (w.val k).untilt = t * (w'.val k).untilt) :
    (ϕ w).untilt = (baseOfHom ϕ).1 t * (ϕ w').untilt := by sorry

private lemma PadicTest.existsUnique_baseOfHom_eq_and_untilt_eq {c D : PadicTest}
    (ζ r : Multiplicative ℚ≥0 →* c.ProdRing)
    (hζ_def : ζ = c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat))
    (hr_unit : IsUnit (r (ofAdd 1)))
    (x : Multiplicative ℚ≥0 → periodicSeq c.TiltRing)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), ((x n).val k).untilt = ζ n ^ k * r n)
    (f : c ⟶ D) (u : Multiplicative ℚ≥0 →* D.ProdRing) (hu : u (ofAdd 1) = f.1 (r (ofAdd 1))) :
    ∃! ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing,
      baseOfHom ϕ = f ∧ ∀ n : Multiplicative ℚ≥0, (ϕ (x n)).untilt = u n := by sorry

private lemma PadicTest.exists_rootSystem_periodicSeq (c : PadicTest) {v : c.ProdRing}
    (hv : IsUnit v) :
    ∃ (r : Multiplicative ℚ≥0 →* c.ProdRing) (x : Multiplicative ℚ≥0 → periodicSeq c.TiltRing),
      r (ofAdd 1) = v ∧ ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
        ((x n).val k).untilt =
          (c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat)) n ^ k * r n := by sorry

lemma PadicTest.isLine_compatibleRoots
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M)))
    (c : PadicTest) (v : (algFunctor ⋙ underlyingSet) c) (hv : IsUnit v.down) :

    HasFlatBaseChange (freeAb (TimesBNat.incl PadicTest ⋙ compatibleRootsAt algFunctor v)) ∧

    IsLine (tilt ⋙ moduleCoeff (tensorCoeff M)) (Y := compatibleRootsAt algFunctor v)
      (fibreProd.snd ..) := by sorry

end KummerTorsor

end New.Variety

end
