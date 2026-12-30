import Lib.ClassField.Places.LocalFields
import Lib.PadicHodge.PeriodRings.AxTheorem

namespace New

section PadicDecomposition

open Set Subtype PadicInt decompGroup IntermediateField UniformSpace.Completion Topology Nat
  MulSemiringAction Selmer

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (e : K →+* PadicAlgCl p) (j : Γ →* Gp p) (ι : Ω →+* PadicAlgCl p)

lemma valuation_comap_intQpBar_lt_one : ((intQpBar p).comap ι) p < 1 := by sorry

private lemma toSubring_valRingBelow_intQpBar :
    (valRingBelow ℚ_[p] (intQpBar p)).toSubring = subring p := by sorry

private noncomputable def valRingBelowEquivPadicInt : valRingBelow ℚ_[p] (intQpBar p) ≃+* ℤ_[p] :=
  .subringCongr toSubring_valRingBelow_intQpBar

lemma Selmer.residueCard_padic : residueCard ℚ_[p] (intQpBar p) = p := by sorry

instance isLocalGalois_padic : IsLocalGalois (Gp p) ℚ_[p] (intQpBar p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.ClassField.Places.DecompositionCompletion.1369646394._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma padic_mem_topologicalClosure {F : Type*} [NormedField F] [PadicField F p] (S : Subfield F)
    (x : ℚ_[p]) : algebraMap ℚ_[p] F x ∈ S.topologicalClosure := by sorry

lemma denseRange_emb_padicAlgCl : DenseRange ι := by sorry

def Selmer.IsCompletionGroup : Prop :=
  IsOpenEmbedding j ∧ ∀ g : Gp p, g ∈ j.range ↔ ∀ x : K, g (e x) = e x

lemma Period.isLocalGalois_of_isOpenEmbedding {j : Γ →* Gp p} (hj : IsOpenEmbedding j) :
    let : MulSemiringAction Γ (PadicAlgCl p) := compHom (PadicAlgCl p) j
    IsLocalGalois Γ (fixedFieldOf j.range) (intQpBar p) := by sorry

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

def GaloisRep.InducesPlace (K : Type*) [Field K] [Algebra K Ω] (A : ClosurePlace)
    (e : Ω →+* PadicAlgCl p) (j : decompGroup Γ A →* Gp p) : Prop :=

  ((intQpBar p).comap e = A ∧

   ∀ (g : decompGroup Γ A) (x : Ω), j g (e x) = e ((g : Γ) • x)) ∧

  IsCompletionGroup (e.comp (algebraMap K Ω)) j

lemma smul_eq_self_of_mem_decompGroup_of_mem_closure (ι : Ω →+* PadicAlgCl p) {σ : Γ}
    (hσ : σ ∈ decompGroup Γ ((intQpBar p).comap ι)) {x : Ω}
    (hx : ι x ∈ closure (range (ι.comp (algebraMap K Ω)))) :
    σ • x = x := by sorry

variable (K Γ)

lemma exists_inducesPlace [NumberField K] {ι : Ω →+* PadicAlgCl p} {A : ValuationSubring Ω}
    (h_comap : (intQpBar p).comap ι = A) :
    ∃ j : decompGroup Γ A →* Gp p, GaloisRep.InducesPlace (Γ := Γ) K A ι j := by sorry

end PadicDecomposition

section CompletionEmbedding

open Valued Valuation Cohomology MulSemiringAction Fact

class EmbeddedNumberField (K : Type*) [Field K] extends NumberField K, Algebra K Ω

instance {K : Type*} [Field K] [NumberField K] [Algebra K Ω] : EmbeddedNumberField K where

variable {K : Type*} [Field K] [EmbeddedNumberField K] (v : FinPlace K)
  (p : ℕ) [f : Fact (Nat.Prime p)]
  (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

variable (A : ClosurePlace) [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

structure IsPadicAt : Prop where

  continuous : Continuous (algebraMap (LocField v) (PadicAlgCl p))

  valRingBelow_eq : valRingBelow _ (intQpBar p) = LocInt v

  comap_eq : (intQpBar p).comap j = A

  map_algebraMap (x : K) :
      j (algebraMap K Ω x) = algebraMap (LocField v) (PadicAlgCl p) (algebraMap K (LocField v) x)

class IsCompletionEmb extends MulSemiringAction (decompGroup Γ A) (PadicAlgCl p),
  IsLocalGalois (decompGroup Γ A) (LocField v) (intQpBar p), IsPadicAt v p A j where

  equivariant (g : decompGroup Γ A) (x : Ω) : j (g • x) = g • j x

variable {v p A}

lemma isPlaceOver_placeOfEmb :
    IsPlaceOver ((intQpBar p).comap j) (placeOfEmb (j.comp (algebraMap K Ω))) := by sorry

open Pointwise in

lemma exists_comap_intQpBar_eq (h_val_lt_one : A p < 1) :
    ∃ e : Ω →+* PadicAlgCl p, (intQpBar p).comap e = A := by sorry

lemma nonempty_isCompletionEmb_of_isPadicAt (h_at : IsPadicAt v p A j) :
    Nonempty (IsCompletionEmb v p Γ A j) := by sorry

lemma IsPadicAt.residueCard_eq (h_at : IsPadicAt v p A j) :
    residueCard (LocField v) (intQpBar p) = v.q := by sorry

lemma IsPadicAt.isUniformiser_iff {π : LocField v} (h_at : IsPadicAt v p A j) :
    IsUniformiser (intQpBar p) π ↔ Valued.v π = WithZero.exp (-1) := by sorry

lemma IsPlaceOver.exists_isCompletionEmb (h_over : IsPlaceOver A v) :
    ∃ (p : ℕ) (hp_prime : Fact (Nat.Prime p)) (h_algebra : Algebra (LocField v) (PadicAlgCl p))
        (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb (f := hp_prime) (a := h_algebra) v p Γ A j) := by sorry

end CompletionEmbedding

section DecompositionLocal

variable {G : Type*} {R : Type*} {M : Type*} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

def cocycleKer [Monoid R] [DistribMulAction R M] (a : G →* R)
    (c : ∀ g k : G, x (g * k) = x g + a g • x k) : Subgroup G :=
  Subgroup.ofDiv (x ⁻¹' {0})

    ⟨1, by simpa using c 1 1⟩

    (fun g (hg : x g = 0) k (hk : x k = 0) ↦ by simpa [hg, hk, eq_comm] using c (g * k⁻¹) k)

variable [Ring R] [Module R M]

lemma sah (c : ∀ g k : G, x (g * k) = x g + a g • x k) (γ g : G)
    (h_zero : x ((γ * g)⁻¹ * (g * γ)) = 0) : (a γ - 1) • x g = (a g - 1) • x γ := by sorry

lemma cocycle_conj_eq_smul (c : ∀ g k : G, x (g * k) = x g + a g • x k) {g γ : G}
    (h_fix : a g • x γ⁻¹ = x γ⁻¹) : x (γ * g * γ⁻¹) = a γ • x g := by sorry

namespace IsPlaceOver

open NumberField Pointwise Rat Units DiscreteUnits Ideal WithZero Cohomology IsLocalRing RingHom
  Valuation

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

lemma isLocalGalois_and_residueCard_eq_and_isUniformiser (h : IsPlaceOver A v) :
    IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A ∧
    residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q ∧
    ∀ {π : Kˣ}, IsUniformiser A π.val →
      IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by sorry

lemma isLocalGalois_decompGroup (h : IsPlaceOver A v) :
    IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A := by sorry

lemma residueCard_fixedFieldOf_decompGroup (h : IsPlaceOver A v) :
    residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q := by sorry

lemma isUniformiser_map_fixedFieldOf_decompGroup (h : IsPlaceOver A v) {π : Kˣ}
    (hπ : IsUniformiser A π.val) :
    IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by sorry

lemma exists_uniformiser (h : IsPlaceOver A v) :
    ∃ π : Kˣ,
      v.valuation K π = exp (-1) ∧
      IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by sorry

lemma ordRat_fixedFieldOf_decompGroup (h : IsPlaceOver A v) :
    ordRat (fixedFieldOf (decompGroup Γ A)) A = ordRat K A := by sorry

lemma exists_isFrob (h : IsPlaceOver A v) : ∃ φ : Γ, IsFrob A v.q φ := by sorry

lemma ordRat_eq_zero_iff (h : IsPlaceOver A v) {x : DiscreteUnits Ω} :
    ordRat K A x = 0 ↔ A x.toMul = 1 := by sorry

lemma ordRat_nonneg_iff (h : IsPlaceOver A v) (x : DiscreteUnits Ω) :
    0 ≤ ordRat K A x ↔ ↑x.toMul ∈ A := by sorry

variable {Γ}

lemma ordRat_ofBase (h : IsPlaceOver A v) (x : Kˣ) :
    ordRat K A (ofBase Γ Ω (Additive.ofMul x)) = -(v.valuation K x).log := by sorry

lemma ordRat_smul (h : IsPlaceOver A v) (g : Γ) (x : DiscreteUnits Ω) :
    ordRat K (g • A) (unitsRep g x) = ordRat K A x := by sorry

lemma exists_ordRat_eq_intCast (h : IsPlaceOver A v) {x : DiscreteUnits Ω}
    (hx : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) : ∃ n : ℤ, ordRat K A x = n := by sorry

lemma ramification_in_tower (h : IsPlaceOver A v) (U : Subgroup Γ) [hU_open : Fact U.IsOpen]
    {L : Type*} [Field L] [EmbeddedNumberField L] [IsProGalois U L Ω] [Algebra K L]
    [IsScalarTower K L Ω] {w : FinPlace L} (hw : IsPlaceOver A w) :
    let e := w.asIdeal.ramificationIdx (𝓞 K)
    (decompGroup Γ A ≤ U → w.q = v.q ∧ ordRat L A = ordRat K A) ∧
    (inertiaGroup Γ A ≤ U → e = 1) ∧
    U.relIndex (decompGroup Γ A) = e * w.asIdeal.inertiaDeg (𝓞 K) := by sorry

lemma ramificationIdx_eq_one_of_inertiaGroup_le (h : IsPlaceOver A v) (U : Subgroup Γ)
    [Fact U.IsOpen] {L : Type*} [Field L] [EmbeddedNumberField L] [IsProGalois U L Ω] [Algebra K L]
    [IsScalarTower K L Ω] {w : FinPlace L} (hw : IsPlaceOver A w) (hI : inertiaGroup Γ A ≤ U) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by sorry

lemma relIndex_decompGroup_eq (h : IsPlaceOver A v) (U : Subgroup Γ) [Fact U.IsOpen] {L : Type*}
    [Field L] [EmbeddedNumberField L] [IsProGalois U L Ω] [Algebra K L] [IsScalarTower K L Ω]
    {w : FinPlace L} (hw : IsPlaceOver A w) :
    U.relIndex (decompGroup Γ A) =
      w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by sorry

lemma decompGroup_le (h : IsPlaceOver A v) {φ : Γ} (hφ : IsFrob A v.q φ) {U : Subgroup Γ}
    (hU : U.IsOpen) (hI : inertiaGroup Γ A ≤ U) (hφU : φ ∈ U) : decompGroup Γ A ≤ U := by sorry

end IsPlaceOver

end DecompositionLocal

end New
