import Lib.Cohomology.TorsionTheories
import Lib.PadicComparison.Descent.AlmostDescent
import Lib.PadicComparison.HodgeTate.GenericFibre
import Lib.PadicHodge.ArtinSchreierSequence

noncomputable section

namespace New.Variety

section TiltProducts

open CategoryTheory Limits PadicTest Perfection Equiv Function

lemma _root_.Function.Bijective.map_prod {S : Type*} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y}
    {g : X ⟶ Z} (hfg : Bijective fun x : X ↦ (f x, g x)) (U : ModuleCat S ⥤ Type*)
    [PreservesFiniteProducts U] :
    Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) := by sorry

lemma bijective_prod_tilt {p : ℕ} [ThePrime p] {c d d' : PadicTest} (f : c ⟶ d) (g : c ⟶ d')
    (hfg : Bijective fun x : c.ProdRing ↦ (f.toRingHom x, g.toRingHom x)) :
    Bijective fun x : (asModules tilt).obj c ↦
      ((asModules tilt).map f x, (asModules tilt).map g x) := by sorry

end TiltProducts

section PeriodPairs

open CategoryTheory Algebra TensorProduct Period PadicTest Equiv

variable (p : ℕ) (S : Type) [CommRing S]
  (K : Type _) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S]
  {Ψ : PadicTest ⥤ ModuleCat K}

structure IsPeriodRingPair extends isCompleteTorsionFree : IsCompleteTorsionFree S where

  dvd_xi : (p : S) ∣ algebraMap Ainf S xi

  isUnit_tau : IsUnit (algebraMap S K (algebraMap Ainf S tau))

variable {p S}

lemma isPeriodRingPair_OC : IsPeriodRingPair p OC ℂ_[p] := by sorry

lemma hasPartitions_periodAlg (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) :
    HasPartitions ringFunctor (moduleCoeff Ψ) := by sorry

variable {K}

lemma IsPeriodRingPair.pFlat_smul_eq_zero (hK : IsPeriodRingPair p S K) (x : OFlat ⊗[Ainf] S) :
    pFlat • x = 0 := by sorry

end PeriodPairs

section PeriodLifting

open CategoryTheory TensorProduct Function Functor Module LinearMap AlgebraTensorModule Period Lift
  WittVector AdicCompletion Submodule ModuleCat Comparison AddCommGrpCat

private lemma mem_wittOfMaxIdeal_of_natCast_mul_mem {p : ℕ} [ThePrime p] {y : Ainf}
    (h : (p : Ainf) * y ∈ wittOfMaxIdeal) : y ∈ wittOfMaxIdeal := by sorry

lemma exists_isReductionMod_wittOfMaxIdeal {p : ℕ} [ThePrime p] :
    ∃ c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat, IsReductionMod p c := by sorry

lemma exists_comp_eq_tau_smul_id {p : ℕ} [ThePrime p] (S : Type*) [CommRing S] [Algebra Ainf S] :
    ∃ (u : S ⊗[Ainf] wittOfMaxIdeal →ₗ[S] S) (v : S →ₗ[S] S ⊗[Ainf] wittOfMaxIdeal),
      v ∘ₗ u = algebraMap Ainf S tau • LinearMap.id ∧
      u ∘ₗ v = algebraMap Ainf S tau • LinearMap.id := by sorry

private lemma CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff {C C' : Type 1}
    [Category C] [Category C'] {p : ℕ} [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'}
    {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {S : Type} [CommRing S] [Algebra Ainf S]
    (h_reg : IsSMulRegular S p) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'} (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A))
    (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α ((asModules (wittFunctor (k := OFlat)) ⋙
      tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)) ⋙ moduleCompletion S p) := by sorry

private lemma nonempty_completion_wittOfMaxIdeal_iso {p : ℕ} [ThePrime p] {S K : Type}
    [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K] (hK : IsPeriodRingPair p S K) :
    Nonempty ((asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)) ⋙
        moduleCompletion S p ⋙ tensorWith K K ≅
      asModules (wittFunctor (k := OFlat) ⋙ algBaseChange S) ⋙ moduleCompletion S p ⋙
        tensorWith K K) := by sorry

lemma CoeffCompBijective.periodAlg_of_almostCoeff {C C' : Type 1} [Category C] [Category C'] {p : ℕ}
    [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N}
    (hN : HasFlatBaseChange N) {S K : Type} [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K]
    [Flat S K] (hK : IsPeriodRingPair p S K) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'}
    (hN' : ∀ G : CommAlg OFlat ⥤ ModuleCat S,
      AllBijective fun n : ℕ ↦ baseChangeMap K K N' (ψ' ⋙ G) n)
    (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A)) (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α (asModules (periodAlg S) ⋙ tensorWith K K) := by sorry

end PeriodLifting

section TiltedTheoryA

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal PadicTest MonoidalCategory
  Quotient RingHom LocallyConstant Submodule CommAlgCat ZMod

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)
  {S X : Type _} [CommRing S] [AddCommMonoid X]

instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "inst._@.Lib.PadicComparison.Primitive.PeriodCoefficients.1695356390._hygCtx._hyg.13", "F", "inst._@.Lib.PadicComparison.Primitive.PeriodCoefficients.1695356390._hygCtx._hyg.26"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def PadicTest.nearZeros [Module S X] (κ : ∀ {d : PadicTest}, (c ⟶ d) → Submodule S X) :
    Submodule S X where
  carrier :=
    {y : X | ∃ a ∈ I, ∀ (d : PadicTest) (f : c ⟶ d), IsUnit (mapGeneric f (1 - a)) → y ∈ κ f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩

    refine ⟨a + (1 - a) * b, I.add_mem ha (I.mul_mem_left _ hb), fun d f hf ↦ ?_⟩
    rw [← sub_sub, ← mul_one_sub, map_mul, IsUnit.mul_iff] at hf
    exact add_mem (hx d f hf.1) (hy d f hf.2)
  smul_mem' s y := fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, fun d f hf ↦ (κ f).smul_mem s (hy d f hf)⟩

variable (Ω : Type) [CommRing Ω] [Algebra Ω ℂ_[p]]

lemma PadicTest.bijective_locConstAlg_map_algebraMap :
    Function.Bijective (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).hom := by sorry

def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg Ω (ℂ_[p])) (·.isTest.localization)

end TiltedTheoryA

section TiltedTheory

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

section

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)

def PadicTest.tiltNearZeros : Ideal (TiltRing c) :=
  c.nearZeros I fun g ↦ ker (tilt.map g).hom

def locConstToTilt : genericTest ⋙ testIncl ⋙ locConstAlg ⟶ tilt ⋙ restrictAlg (ZMod p) OFlat := by
  let (c : PadicTest) : Algebra (ZMod p) (ModP c.ProdRing p) := algebra ..

  choose φ hφ using fun c : PadicTest ↦
    exists_ringHom_of_locallyConstant (ZMod p) (ModP c.ProdRing p)

  refine (NatIso.ofComponents (F := ringFunctor ⋙ locConstAlg)
      (G := genericTest ⋙ testIncl ⋙ locConstAlg)
      (fun c ↦ isoMk (.ofBijective
        (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).1
        c.bijective_locConstAlg_map_algebraMap))
      fun _ ↦ ?restrict).inv ≫
    { app c := ConcreteCategory.ofHom (.mk'
        (.codRestrict (.pi fun _ ↦ (φ c).comp (locConstAlg.map (ofHom (mk _))).1.1) (subring ..)
          fun x n ↦ ?root) (map_smul _))
      naturality c d f := ?natural }
  case restrict => exact (locConstAlg.map_commSq ⟨hom_ext (ext (mapGeneric_algebraMap _))⟩).w.symm

  case root => exact (map_pow (φ c) ..).symm.trans (congrArg _ (ext fun _ ↦ ZMod.pow_card _))
  case natural =>

    ext x
    refine ext fun n ↦ toPiLocalization_injective _ (funext fun q ↦ .trans ?_
      (Localization.localRingHom_to_map _ _ (quotientMap _ f.1 (by simp)) (comap_asIdeal ..) _))
    erw [hφ, eq_comm, ← RingHom.comp_apply, ext_zmod (.comp ..)]
    exact .symm (hφ ..)

abbrev oFlatLocConst : TestRing ⥤ CommAlg OFlat := (testIncl ⋙ locConstAlg) ⋙ algBaseChange OFlat

def primitiveMap : genericTest ⋙ oFlatLocConst ⟶ tilt :=
  (baseChangeTranspose (genericTest ⋙ testIncl ⋙ locConstAlg) tilt).invFun locConstToTilt

lemma PadicTest.le_ker_of_tiltNearZeros_le_ker {d : PadicTest} (f : c ⟶ d)
    (hf : c.tiltNearZeros I ≤ ker (tilt.map f).hom) : I ≤ ker (mapGeneric f) := by sorry

lemma PadicTest.perfectRing_quotient_tiltNearZeros :
    PerfectRing (TiltRing c ⧸ c.tiltNearZeros I) p := by sorry

lemma PadicTest.mem_nearZeros_of_rTensor_eq_zero (M : ModuleCat OFlat) (x : TiltRing c ⊗[OFlat] M)
    (hx : (mkₐ OFlat (c.tiltNearZeros I)).toLinearMap.rTensor M x = 0) :
    x ∈ c.nearZeros I fun {d : PadicTest} (f : c ⟶ d) ↦
      ((tilt ⋙ tensorCoeff M).map f).hom.ker := by sorry

end

def tiltTheory {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  let J (c : PadicTest) (I : Ideal c.GenericRing) : Ideal (TiltRing c) :=
    c.nearZeros I fun f ↦ ker (tilt.map f).hom

  have h_supp (c : PadicTest) (I : Ideal c.GenericRing) :=
    surjective_and_map_eq_zero_of_quotient_sieve tilt
      (R := killingMaps (ringOf (genericTestOver Ω)) I)
      (CommAlgCat.ofHom (mkₐ OFlat (J c I)))
      (fun {d} f hf ↦ by
        have h_kill : ∀ y ∈ J c I, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
          hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
        refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
        ext ⟨y⟩
        exact ConcreteCategory.congr_hom hg y)
      (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
        RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
          (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy))
      (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J c I)) (c.perfectRing_quotient_tiltNearZeros I))
  { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
    prime_smul_eq_zero c x := ULift.down_injective (show p • x.down = 0 by
      simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat])

    zariski_descent :=
      letI : EmbeddedInQpBar p ℚ := {}
      hasZariskiDescent_genericOver (k := ℚ) (𝟭 PadicTest)
        ⟨exists_isQuotientByElem, fun f g hfg ↦ (bijective_prod_tilt f g hfg).map_prod
          (moduleCoeff (MonoidalCategory.tensorRight M) ⋙ forget AddCommGrpCat)⟩

    restrict_surjective c I :=
      (h_supp c I).1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
    dies_near c I x hx n hn hI := by

      obtain ⟨a, ha, h_dies⟩ :=
        c.mem_nearZeros_of_rTensor_eq_zero I M x.down (congrArg ULift.down ((h_supp c I).2 x hx))

      exact ⟨(1 - a : c.GenericRing), (n.sub_mem_iff_left (hI ha)).1.mt n.one_notMem, fun d f hf ↦
        congrArg _ (h_dies d f hf)⟩ }

end TiltedTheory

end New.Variety

end
