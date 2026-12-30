import Lib.Base

noncomputable section

section AdeleDefs

open NumberField Ideal IsDedekindDomain Filter Valued IsCMField RestrictedProduct Set
  IsLocalRing HeightOneSpectrum WithZeroTopology WithZero adicCompletion UniformSpace.Completion
open scoped Classical

namespace New

variable (E : Type*) [Field E]

class PlaceEmbedding where

  Φ : InfinitePlace E → E →+* ℂ

  mk_Φ (w : InfinitePlace E) : InfinitePlace.mk (Φ w) = w

export PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

instance (priority := low) : PlaceEmbedding E where
  Φ := InfinitePlace.embedding
  mk_Φ := InfinitePlace.mk_embedding

class CMType extends NumberField E, IsCMField E, PlaceEmbedding E

variable [NumberField E]

instance isIntegral_rat : Algebra.IsIntegral ℚ E := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.2777418042._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.2777418042._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev FinPlace : Type _ := HeightOneSpectrum (𝓞 E)

abbrev 𝔸f : Type _ := FiniteAdeleRing (𝓞 E) E

instance : DecidableEq (InfinitePlace E) := Classical.decEq _

abbrev 𝔸 : Type _ := (InfinitePlace E → ℂ) × 𝔸f E

variable {E} (w : FinPlace E)

@[simps! apply_fst apply_snd]
def toAdele [PlaceEmbedding E] : E →+* 𝔸 E := RingHom.prod (RingHom.pi Φ) (algebraMap E (𝔸f E))

instance [PlaceEmbedding E] : Coe E (𝔸 E) := ⟨toAdele⟩

instance : Coe E (𝔸f E) := ⟨algebraMap E (𝔸f E)⟩

abbrev LocField : Type _ := w.adicCompletion E

abbrev LocInt : ValuationSubring (adicCompletion E w) := w.adicCompletionIntegers E

instance : CommSemiring (LocInt w) := CommRing.toCommSemiring

instance : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.3170523599._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.3170523599._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[instance_reducible]
def ResField : Type _ := IsLocalRing.ResidueField (LocInt w)
  deriving Field, Algebra (𝓞 E)

abbrev FinPlace.q : ℕ := w.asIdeal.absNorm

@[simp] lemma FinPlace.one_lt_q : 1 < w.q := by sorry

lemma FinPlace.q_sub_one_pos : 0 < w.q - 1 := by sorry

lemma FinPlace.one_le_q : 1 ≤ w.q := by sorry

lemma FinPlace.q_pos : 0 < w.q := by sorry

lemma FinPlace.q_ne_zero : w.q ≠ 0 := by sorry

@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q := by sorry

def uniformizer : (adicCompletion E w)ˣ :=

  Units.mk0 (w.valuedAdicCompletion_surjective E (exp (-1))).choose (by grind [exp_pos])

@[simp] lemma v_uniformizer : v (uniformizer w).val = exp (-1) := by sorry

def evalAt : 𝔸f E →+* LocField w := evalRingHom (fun v ↦ LocField v) w

@[simp] lemma evalAt_apply (x : 𝔸f E) : evalAt w x = x w := by sorry

set_option synthInstance.maxHeartbeats 200000 in

def singleAdele : LocField w →ₙ+* 𝔸f E where
  toFun := RestrictedProduct.single LocInt w
  map_mul' x y := Subtype.ext (Pi.single_mul w x y)
  map_zero' := single_zero LocInt w
  map_add' := single_add LocInt w

@[simp] lemma singleAdele_same (x : LocField w) : singleAdele w x w = x := by sorry

@[simp]
lemma singleAdele_of_ne {v w : FinPlace E} (hv : v ≠ w) (x : LocField w) : singleAdele w x v = 0 := by sorry

variable (E) in

def Ô : Subring (𝔸f E) := ⨅ w : FinPlace E, (LocInt w).toSubring.comap (evalAt w)

lemma mem_Ô {x : 𝔸f E} : x ∈ Ô E ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ 1 := by sorry

def reduceAt : Ô E →+* ResField w :=
  (residue (LocInt w)).comp
    (((evalAt w).domRestrict (Ô E)).codRestrict (LocInt w) fun x ↦ mem_Ô.1 x.2 w)

instance : MeasurableSpace (LocField w) := borel _

instance : BorelSpace (LocField w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.1187794172._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.1187794172._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : MeasurableSpace (𝔸f E) := borel _

instance : BorelSpace (𝔸f E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.553418896._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.553418896._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev starRingOfInvolution {R : Type*} [CommRing R] (star : R →+* R)
    (star_involutive : Function.Involutive star) : StarRing R where
  star := star
  star_involutive := star_involutive
  star_mul := by grind
  star_add := by grind

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

@[local simp]
lemma v_algebraMap_eq_valuation {w : FinPlace K} (x : K) :
    v (algebraMap K (LocField w) x) = w.valuation K x := by sorry

lemma mem_LocInt {w : FinPlace K} {x : adicCompletion K w} : x ∈ LocInt w ↔ v x ≤ 1 := by sorry

lemma v_algebraMap_eq_intValuation : v (algebraMap K (LocField w) x) = w.intValuation x := by sorry

lemma v_algebraMap_eq_one {w : FinPlace K} {x : 𝓞 K} (hx : x ∉ w.asIdeal) :
    v (algebraMap K (LocField w) x) = 1 := by sorry

@[local fun_prop] lemma continuous_v {w : FinPlace K} : Continuous (v : LocField w → ℤᵐ⁰) := by sorry

lemma finite_natCast_mem (n : ℕ) [NeZero n] : {v : FinPlace K | (n : 𝓞 K) ∈ v.asIdeal}.Finite := by sorry

def FinPlace.comap (w : FinPlace L) : FinPlace K :=
  let := f.toAlgebra
  w.under (𝓞 K)

abbrev FinPlace.below (K : Type*) [Field K] [Algebra K L] (w : FinPlace L) : FinPlace K :=
  comap (algebraMap K L) w

lemma _root_.DenseRange.eq {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → X} (he : DenseRange e) {f g : X → Y} (h_agree : ∀ i : ι, f (e i) = g (e i))
    (hf_cont : Continuous f := by fun_prop) (hg_cont : Continuous g := by fun_prop) (x : X) :
    f x = g x := by sorry

variable {u : FinPlace K} {w : FinPlace L}

def locMap (h : w.comap f = u) : adicCompletion K u →+* adicCompletion L w :=
  let := f.toAlgebra
  have : w.1.LiesOver u.1 := .mk (congrArg HeightOneSpectrum.asIdeal h).symm

  (equiv L w).symm.toRingHom.comp
    ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L u w).continuous).comp
      (equiv K u).toRingHom)

@[fun_prop] lemma continuous_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    Continuous (locMap f hw) := by sorry

@[simp] lemma locMap_algebraMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : K) :
    locMap f hw (algebraMap K (adicCompletion K u) x) =
      algebraMap L (adicCompletion L w) (f x) := by sorry

attribute [irreducible] locMap

lemma exists_v_locMap_eq_pow {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : adicCompletion K u, v (locMap f hw x) = v x ^ e := by sorry

@[simp] lemma v_locMap_le_one_iff {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    {x : adicCompletion K u} : v (locMap f hw x) ≤ 1 ↔ v x ≤ 1 := by sorry

lemma isEquiv_comap_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    (v.comap (locMap f hw)).IsEquiv v := by sorry

lemma v_locMap_eq_of_isUnit_log {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (h_unit : ∃ z : adicCompletion K u, IsUnit (v (locMap f hw z)).log) (x : adicCompletion K u) :
    v (locMap f hw x) = v x := by sorry

lemma v_locMap_eq_of_surjective {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (hf : Function.Surjective f) : ∀ x : adicCompletion K u, v (locMap f hw x) = v x := by sorry

omit [NumberField K] in

lemma tendsto_place_comap_cofinite : Tendsto (FinPlace.comap f) cofinite cofinite := by sorry

def adeleMap : 𝔸f K →+* 𝔸f L :=
  mapAlongRingHom LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f)
    (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])

variable (K L) in

abbrev finAdeleIncl [Algebra K L] : 𝔸f K →+* 𝔸f L := adeleMap (algebraMap K L)

lemma adeleMap_apply {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : 𝔸f K) :
    adeleMap f x w = locMap f hw (x u) := by sorry

@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f) := by sorry

@[simp] lemma adeleMap_algebraMap (x : K) : adeleMap f x = f x := by sorry

variable [IsCMField E]

instance : StarRing (𝓞 E) := starRingOfInvolution (ringOfIntegersComplexConj E) (by aesop_cat)

@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := by sorry

@[simp] lemma map_star_complex (φ : E →+* ℂ) (x : E) : φ (star x) = star (φ x) := by sorry

lemma map_star_CM [IsCMField K] [IsCMField L] (x : K) : f (star x) = star (f x) := by sorry

instance : InvolutiveStar (FinPlace E) where
  star := comap (starRingEnd (𝓞 E)) star_involutive.surjective
  star_involutive w := by aesop

abbrev FinPlace.IsSplit (w : FinPlace E) : Prop := star w ≠ w

@[simp]
lemma mem_star_place {w : FinPlace E} {x : 𝓞 E} : x ∈ (star w).asIdeal ↔ star x ∈ w.asIdeal := by sorry

variable {u w : FinPlace E} (h : star u = w)

variable (E) in

class HasPrimitiveRoot5040 [IsCMField E] : Prop where

  exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

lemma star_mul_self_of_isPrimitiveRoot {n : ℕ} {y : 𝓞 E} (hn : n ≠ 0)
    (hy : IsPrimitiveRoot y n) : star y * y = 1 := by sorry

lemma HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd [HasPrimitiveRoot5040 E] {n : ℕ}
    (hn : n ∣ 5040) : ∃ y : 𝓞 E, IsPrimitiveRoot y n := by sorry

lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one [HasPrimitiveRoot5040 E] :
    ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i := by sorry

lemma HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ ω : 𝓞 E, ω + star ω = 1 ∧ ω * star ω = 2 := by sorry

lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ i ω : 𝓞 E, i * i = -1 ∧ star i = -i ∧ ω + star ω = 1 ∧ ω * star ω = 2 := by sorry

lemma HasPrimitiveRoot5040.exists_isUnit_sub_star [HasPrimitiveRoot5040 E] :
    ∃ y : 𝓞 E, IsUnit (y - star y) := by sorry

def conjLoc : adicCompletion E u →+* adicCompletion E w :=
  locMap (starRingEnd E) (star_eq_iff_star_eq.mp h)

@[simp] lemma v_conjLoc {u w : FinPlace E} (h : star u = w) (x : adicCompletion E u) :
    v (conjLoc h x) = v x := by sorry

@[simp] lemma valuation_star (w : FinPlace E) (x : E) :
    (star w).valuation E (star x) = w.valuation E x := by sorry

end New

end AdeleDefs

namespace New

open NumberField IsDedekindDomain HeightOneSpectrum WithZero WithZeroTopology IsTopologicalAddGroup
  Valued integer RestrictedProduct Nat Set Fact IsRightUniformAddGroup IsIntegralClosure IsLocalRing

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E)

lemma residue_eq_iff_valuation_sub_lt_one {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation F Γ} {a b : v.valuationSubring} :
    residue v.valuationSubring a = residue v.valuationSubring b ↔ v (a - b) < 1 := by sorry

@[simp] lemma algebraMap_ResField_eq_zero {w : FinPlace E} {x : 𝓞 E} :
    algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.asIdeal := by sorry

lemma isOpen_v_lt (γ : WithZero (Multiplicative ℤ)) : IsOpen {x : LocField w | v x < γ} := by sorry

lemma exists_int_approx (x : LocInt w) (n : ℤ) :
    ∃ a : 𝓞 E, v (algebraMap E (adicCompletion E w) a - x.val) < exp n := by sorry

lemma algebraMap_ResField_surjective : Function.Surjective (algebraMap (𝓞 E) (ResField w)) := by sorry

lemma card_ResField : Nat.card (ResField w) = w.q := by sorry

instance instFiniteResField : Finite (ResField w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.2292476820._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.2292476820._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : ProperSpace (LocField w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.2359898475._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.2359898475._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance compactSpace_LocInt : CompactSpace (LocInt w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.3002897910._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.3002897910._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w)) := by sorry

instance : CharZero (LocField w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.3239830184._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.3239830184._hygCtx._hyg.6", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance PolishSpace for LocField

instance (priority := low) : Countable E := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.963958824._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.963958824._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Countable (FinPlace E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.2536907656._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.2536907656._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.3719005868._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.3719005868._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance T0Space, LocallyCompactSpace for 𝔸f E

lemma isCompact_Ô : IsCompact (Ô E : Set (𝔸f E)) := by sorry

lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E)) := by sorry

@[fun_prop]
lemma continuous_evalAt : Continuous (evalAt w) := by sorry

@[fun_prop]
lemma continuous_singleAdele : Continuous (singleAdele w) := by sorry

@[simp]
lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x := by sorry

lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E := by sorry

lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) : IsUnit (d : 𝔸f E) := by sorry

variable (E) in

lemma exists_natCast_smul_mem_of_isCompact {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M]
    [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ nhds 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ K, (N : 𝔸f E) • x ∈ U := by sorry

lemma mem_nhds_zero_finAdele_iff {U : Set (𝔸f E)} :
    U ∈ nhds 0 ↔ ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U := by sorry

lemma exists_forall_mul_mem_Ô {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i : ι, (N : 𝔸f E) * x i ∈ Ô E := by sorry

lemma exists_mem_nhds_isIntegral_sub_div {E : Type*} [Field E] [NumberField E] (y₀ : 𝔸f E) {c : ℕ}
    (hc : c ≠ 0) :
    ∃ U ∈ nhds y₀, ∀ x x' : E, algebraMap E (𝔸f E) x ∈ U → algebraMap E (𝔸f E) x' ∈ U →
      IsIntegral ℤ ((x - x') / c) := by sorry

@[simp]
lemma finAdele_mul_apply (x y : 𝔸f E) (w : HeightOneSpectrum (𝓞 E)) : (x * y) w = x w * y w := by sorry

lemma exists_eq_mul_iff_v_le {x c : 𝔸f E} :
    (∃ y ∈ Ô E, x = c * y) ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ v (c w) := by sorry

instance : Algebra (𝓞 E) (Ô E) := ((algebraMap ..).codRestrict _ coe_mem_Ô).toAlgebra

@[simp]
lemma coe_algebraMap_Ô (x : 𝓞 E) : (algebraMap (𝓞 E) (Ô E) x).val = ↑x := by sorry

lemma exists_forall_sub_mem_asIdeal_pow {m : FinPlace E → ℕ} (hm : m.HasFiniteSupport)
    (c : FinPlace E → 𝓞 E) : ∃ b : 𝓞 E, ∀ w : FinPlace E, b - c w ∈ w.asIdeal ^ m w := by sorry

lemma exists_dvd_algebraMap_sub {a : 𝓞 E} (ha : a ≠ 0) (x : Ô E) :
    ∃ b : 𝓞 E, algebraMap (𝓞 E) (Ô E) a ∣ algebraMap (𝓞 E) (Ô E) b - x := by sorry

lemma denseRange_algebraMap_Ô : DenseRange (algebraMap (𝓞 E) (Ô E)) := by sorry

lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := by sorry

lemma exists_sub_mem_Ô (x : 𝔸f E) : ∃ a : E, x - a ∈ Ô E := by sorry

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace in
instance : PolishSpace (𝔸f E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.2397717564._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.2397717564._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [IsCMField E]

instance : StarRing (𝔸f E) :=

  starRingOfInvolution (adeleMap (starRingEnd E))
    (denseRange_algebraMap_finAdele.eq fun x : E ↦ by simp)

@[simp]
lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w)) := by sorry

instance : ContinuousStar (𝔸f E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Adeles.Basic.8115463._hygCtx._hyg.3", "inst._@.Lib.Adelic.Adeles.Basic.8115463._hygCtx._hyg.6", "inst._@.Lib.Adelic.Adeles.Basic.8115463._hygCtx._hyg.11"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma star_algebraMap_finAdele (x : E) : star (x : 𝔸f E) = ↑(star x) := by sorry

@[simp]
lemma star_toAdele [PlaceEmbedding E] (x : E) : star (toAdele (x : E)) = ↑(star x) := by sorry

lemma star_mem_Ô {x : 𝔸f E} (h_mem : x ∈ Ô E) : star x ∈ Ô E := by sorry

end New

section AdeleIdempotent

open NumberField RestrictedProduct Valued StarSubsemiring Ideal

namespace New

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

@[simp]
lemma finAdele_add_apply : (x + y) w = x w + y w := by sorry

@[simp]
lemma finAdele_sub_apply : (x - y) w = x w - y w := by sorry

@[simp]
lemma finAdele_neg_apply : (-x) w = -x w := by sorry

@[simp]
lemma finAdele_one_apply : (1 : 𝔸f E) w = 1 := by sorry

@[simp]
lemma finAdele_pow_apply (k : ℕ) : (x ^ k) w = x w ^ k := by sorry

@[simp]
lemma finAdele_natCast_apply (k : ℕ) : (k : 𝔸f E) w = k := by sorry

@[simp]
lemma finAdele_zero_apply : (0 : 𝔸f E) w = 0 := by sorry

lemma idele_inv_apply_and_ne_zero (x : (𝔸f E)ˣ) : x⁻¹.val w = (x.val w)⁻¹ ∧ x.val w ≠ 0 := by sorry

open scoped Classical in

noncomputable def idem : 𝔸f E := ⟨fun w ↦ if w ∈ S then 1 else 0, by simp [ite_mem]⟩

@[simp]
lemma reduceAt_algebraMap (x : 𝓞 E) :
    reduceAt w (algebraMap (𝓞 E) (Ô E) x) = algebraMap (𝓞 E) (ResField w) x := by sorry

open scoped Classical in
@[local simp]
lemma idem_apply : idem S w = if w ∈ S then 1 else 0 := by sorry

@[simp]
lemma idem_mem_Ô : idem S ∈ Ô E := by sorry

open scoped Classical in

@[simp]
lemma reduceAt_idem : reduceAt w ⟨idem S, idem_mem_Ô S⟩ = if w ∈ S then 1 else 0 := by sorry

lemma idem_mul_self : idem S * idem S = idem S := by sorry

lemma idem_compl : idem Sᶜ = 1 - idem S := by sorry

lemma exists_idele_eq_uniformizer_zpow (d : FinPlace E → ℤ) (hd : d.HasFiniteSupport) :
    ∃ x : (𝔸f E)ˣ, ∀ w : FinPlace E, x.val w = ↑((uniformizer w)⁻¹ ^ d w) := by sorry

variable {S x w}

@[simp]
lemma idem_of_mem (hw : w ∈ S) : idem S w = 1 := by sorry

@[simp]
lemma idem_of_notMem (hw : w ∉ S) : idem S w = 0 := by sorry

lemma idem_mul_mem_Ô : idem S * x ∈ Ô E ↔ ∀ w ∈ S, v (x w) ≤ 1 := by sorry

@[simp]
lemma reduceAt_eq_zero {x : Ô E} : reduceAt w x = 0 ↔ v (x.val w) < 1 := by sorry

@[simp]
lemma isUnit_Ô {x : Ô E} :
    IsUnit x ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), v (x.val w) = 1 := by sorry

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

noncomputable instance : StarRing (Ô E) := starRing ⟨_, star_mem_Ô⟩

@[simp, norm_cast]
lemma coe_star_Ô (x : Ô E) : (star x : Ô E) = star x.val := by sorry

@[simp]
lemma v_star_apply : v (star x w) = v (x (star w)) := by sorry

@[simp]
lemma q_star : (star w).q = w.q := by sorry

lemma star_idem (S : Set (FinPlace E)) : star (idem S : 𝔸f E) = idem (star ⁻¹' S) := by sorry

lemma star_singleAdele {u w : FinPlace E} (huw : star u = w) (x : LocField u) :
    star (singleAdele u x) = singleAdele w (conjLoc huw x) := by sorry

end New

end AdeleIdempotent

section AdeleMap

open NumberField

namespace New

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

omit [NumberField K] in

@[simp]
lemma FinPlace.mem_comap {w : FinPlace L} {x : 𝓞 K} :
    x ∈ (comap f w).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := by sorry

@[simp]
lemma adeleMap_adeleMap [NumberField L] :
    ∀ x : 𝔸f K, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x := by sorry

@[simp]
lemma adeleMap_id : ∀ x : 𝔸f K, adeleMap (RingHom.id K) x = x := by sorry

omit [NumberField K] in

lemma FinPlace.comap_surjective : Function.Surjective (comap f) := by sorry

variable [NumberField L]

open scoped Pointwise in

lemma FinPlace.exists_gal_comap_eq [Algebra K L] [IsGalois K L] {u v : FinPlace L}
    (h_below : u.below K = v.below K) : ∃ g : Gal(L/K), u.comap g = v := by sorry

@[simp]
lemma adeleMap_mem_Ô {x : 𝔸f K} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by sorry

variable [IsCMField K] [IsCMField L]

lemma star_eq_adeleMap (x : 𝔸f K) : star x = adeleMap (starRingEnd K) x := by sorry

lemma below_star [Algebra K L] (u : FinPlace L) : (star u).below K = star (u.below K) := by sorry

lemma adeleMap_star : ∀ x : 𝔸f K, adeleMap f (star x) = star (adeleMap f x) := by sorry

end New

end AdeleMap

section AdeleBaseChange

open Algebra Module Basis IsTopologicalAddGroup IsRightUniformAddGroup

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

lemma adeleMap_injective (f : K →+* L) : Function.Injective (adeleMap f) := by sorry

variable [Algebra K L] {ι : Type*} [Fintype ι] (b : Basis ι K L)

instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) := (finAdeleIncl K L).toAlgebra

@[local simp]
lemma algebraMap_eq_finAdeleIncl : algebraMap (𝔸f K) (𝔸f L) = finAdeleIncl K L := by sorry

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace

abbrev adeleCombination : (ι → 𝔸f K) →ₗ[𝔸f K] 𝔸f L :=
  Fintype.linearCombination (𝔸f K) ((↑) ∘ b : ι → 𝔸f L)

lemma adeleCombination_repr (x : L) :
    adeleCombination b (Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x)) = (x : 𝔸f L) := by sorry

lemma continuous_adeleCombination : Continuous (adeleCombination b) := by sorry

lemma apply_mem_of_adeleCombination_mul_traceDual_mem_Ô [DecidableEq ι] {U : Set (𝔸f K)}
    (hU : IsClosed U) {N : ℕ} (hN : N ≠ 0) (h_sub : ∀ x ∈ Ô K, (N : 𝔸f K) * x ∈ U)
    (i : ι) (a : ι → 𝔸f K)
    (ha_int : adeleCombination b a * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L) : a i ∈ U := by sorry

lemma isInducing_adeleCombination : Topology.IsInducing (adeleCombination b) := by sorry

lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b) := by sorry

def adeleBasis : Basis ι (𝔸f K) (𝔸f L) :=
  ofEquivFun
    (LinearEquiv.ofBijective (adeleCombination b) (isHomeomorph_adeleCombination b).bijective).symm

lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y : 𝔸f L} :
    y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K), adeleMap σ y = y := by sorry

end New

end AdeleBaseChange

end
