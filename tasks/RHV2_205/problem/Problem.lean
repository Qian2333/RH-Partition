import Lib.GLn.SchurModule.Basic
import Lib.General.Geometry.ProjectiveSpace
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.Shimura.ComplexTheta.AppellHumbertData

noncomputable section

namespace New

section Uniformisation

open CategoryTheory AlgebraicGeometry MonoidalCategory PointFn

class ValuativeArc (O : Type) [CommRing.{0} O] extends
    Algebra O ℂ, IsDomain O, ValuationRing O, IsFractionRing O ℂ where

  genericPt : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩

  genericPt_eq : genericPt = specMap algebraMap := by rfl

attribute [instance 100] ValuativeArc.toAlgebra

instance : ValuativeArc ℂ where
  genericPt := 𝟙 _
  genericPt_eq := by simp [specMap]

instance (V : ValuationSubring ℂ) : ValuativeArc V := ⟨_, rfl⟩

abbrev ComplexPoint (A : Over (Spec ⟨ℂ⟩)) : Type := 𝟙_ (Over (Spec ⟨ℂ⟩)) ⟶ A

open ValuativeArc Over OverMorphism UniversallyClosed CartesianMonoidalCategory

variable {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

instance : IsSchemeTheoreticallyDominant ‹ValuativeArc O›.genericPt := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["O", "inst._@.Lib.Shimura.Uniformisation.HolomorphicFamilies.1956795819._hygCtx._hyg.3", "inst._@.Lib.Shimura.Uniformisation.HolomorphicFamilies.1956795819._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma bijective_restrict_genericPt [IsProper A.hom] :
    Function.Bijective fun s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A ↦
      (toUnit (Over.mk genericPt) ≫ s : Over.mk genericPt ⟶ A) := by sorry

def atGeneric {Z : Sort*} (s : Z → (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A)) (z : Z) : Spec ⟨ℂ⟩ ⟶ A.left :=
  (toUnit (Over.mk genericPt) ≫ s z).left

@[simp]
lemma atGeneric_eq {A : Over (Spec (CommRingCat.of ℂ))} {Z : Sort*} (s : Z → ComplexPoint A) :
    atGeneric s = fun z : Z ↦ (s z).left := by sorry

variable (A) [AddObj A] {X : Scheme} {ι P : Type} {T M : Type _} [FinComplexSpace.{0} P]
  (V : Type) [FinComplexSpace.{0} V] [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] (L : Submodule ℤ P) (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : P)

def HasGermAt [TopologicalSpace T] (Q : (T → ℂ) → Prop) (φ : T → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : T) : Prop :=
  ∀ ⦃U : X.Opens⦄ ⦃f : PointFn X⦄, f.IsRegularOn U → LandsIn (φ w₀) U →
    (∀ᶠ w : T in nhds w₀, LandsIn (φ w) U) ∧ Q fun w : T ↦ f ⟨ℂ⟩ (φ w)

abbrev HolomorphicAt : Prop := HasGermAt (fun g : P → ℂ ↦ AnalyticAt ℂ g w₀) φ w₀

def IsJet (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) (τ : Spec ⟨TrivSqZeroExt ℂ M⟩ ⟶ X) : Prop :=
  ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U → LandsIn τ U ∧
    PointFn.ofSection s ⟨TrivSqZeroExt ℂ M⟩ τ = .inl (PointFn.ofSection s ⟨ℂ⟩ (φ w₀)) +
      .inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s ⟨ℂ⟩ (φ w)) w₀))

abbrev IsFirstOrderConst (v : P) : Prop :=
  IsJet φ w₀ (LinearMap.applyₗ v) (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀)

def IsHolomorphicImmersionAt : Prop :=
  HolomorphicAt φ w₀ ∧ ∀ v : P, IsFirstOrderConst φ w₀ v → v = 0

structure Uniformisation where

  expMap : V →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A)

  lattice : Submodule ℤ V

  [isFullRankLattice : IsFullRankLattice lattice]

  surjective : Function.Surjective expMap

  eq_zero_iff (z : V) : z ∈ lattice ↔ expMap z = 0

  immersive (z : V) : IsHolomorphicImmersionAt (atGeneric expMap) z

  universal {W : Type} [FinComplexSpace W] (γ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A)) :
      HolomorphicAt (atGeneric γ) 0 → ∃ F : W →L[ℂ] V, ∀ z : W, expMap (F z) = γ z

attribute [instance] Uniformisation.isFullRankLattice

attribute [simp, grind =] Uniformisation.eq_zero_iff

structure HasThetaCoords (N : LineBundle X ι) (B : ThetaTori.LatticeForm L) (χ : P → ℂ)
    (θ : P → ι → ℂ) where

  isLinearSystem : N.IsLinearSystem

  isAppellHumbert : IsAppellHumbert (V := P) (L := L) B χ

  mem_thetaSpace (i : ι) : (θ · i) ∈ B.thetaSpace χ

  hasFieldCoords (z : P) : N.IsHomogeneousCoords (φ z) (θ z)

end Uniformisation

section HolomorphicFamily

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory Filter Topology CommRingCat
  TrivSqZeroExt Variety Spec PointFn Over LineBundle ContinuousLinearMap Matrix

attribute [local instance low] Fintype.ofFinite

section Germs

variable {X Y : Scheme} {ι : Type} {T : Type*} {U : X.Opens} {Q : (T → ℂ) → Prop}
  {N : LineBundle X ι} [TopologicalSpace T] {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : T}

class GermClass (Q : (T → ℂ) → Prop) (w₀ : T) where

  comp {ι : Type} [Fintype ι] {p : T → ι → ℂ} : (∀ i : ι, Q (p · i)) →
    ContinuousAt p w₀ ∧
      ∀ {g : (ι → ℂ) → ℂ} {f : T → ℂ}, AnalyticAt ℂ g (p w₀) → g ∘ p =ᶠ[𝓝 w₀] f → Q f

instance : GermClass (ContinuousAt · w₀) w₀ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["T", "inst._@.Lib.Shimura.Uniformisation.HolomorphicFamilies.770747173._hygCtx._hyg.19", "w₀"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace HasGermAt

lemma comp_hom (h_germ : HasGermAt Q φ w₀) (f : X ⟶ Y) : HasGermAt Q (φ · ≫ f) w₀ := by sorry

lemma exists_isHomogeneousCoords (h_germ : HasGermAt Q φ w₀) (hN : N.IsLinearSystem) :
    ∃ p : T → ι → ℂ, (∀ i : ι, Q (p · i)) ∧
      ∀ᶠ w : T in 𝓝 w₀, N.IsHomogeneousCoords (φ w) (p w) := by sorry

variable [hQ : GermClass Q w₀] [Finite ι] {R : CommRingCat} {p : T → ι → ℂ}

lemma of_affine (hU : IsAffineOpen U) (h_near : ∀ᶠ w : T in 𝓝 w₀, LandsIn (φ w) U)
    (h_sec : ∀ s : Γ(X, U), Q fun w : T ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) :
    HasGermAt Q φ w₀ := by sorry

lemma of_isHomogeneousCoords {s : X ⟶ Spec R} {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)}
    {b : Spec (CommRingCat.of ℂ) ⟶ Spec R} (hN : N.IsProjEmbedding s) (hp : ∀ i : ι, Q (p · i))
    (h_coords : ∀ᶠ w : T in 𝓝 w₀, N.IsHomogeneousCoords (φ w) (p w))
    (h_over : ∀ w : T, φ w ≫ s = b) : HasGermAt Q φ w₀ := by sorry

lemma of_jointly_mono {W : Over (Spec R)} [h_proper : IsProper W.hom] {Z : ι → Over (Spec R)}
    (π : ∀ l : ι, W ⟶ Z l) [h_emb : ∀ l : ι, HasProjEmbedding (Z l).hom]
    (h_sep : ∀ {C : Over (Spec R)} {x y : C ⟶ W}, (∀ l : ι, x ≫ π l = y ≫ π l) → x = y)
    {φ : T → (Spec (CommRingCat.of ℂ) ⟶ W.left)} {b : Spec (CommRingCat.of ℂ) ⟶ Spec R}
    (h_germ : ∀ l : ι, HasGermAt Q (fun w : T ↦ φ w ≫ (π l).left) w₀)
    (h_over : ∀ w : T, φ w ≫ W.hom = b) : HasGermAt Q φ w₀ := by sorry

lemma lift {A : Over (Spec ⟨ℂ⟩)} {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom)
    {φ ψ : T → ComplexPoint A} (hφ : HasGermAt Q (fun w : T ↦ (φ w).left) w₀)
    (hψ : HasGermAt Q (fun w : T ↦ (ψ w).left) w₀) :
    HasGermAt Q (fun w : T ↦ (CartesianMonoidalCategory.lift (φ w) (ψ w)).left) w₀ := by sorry

end HasGermAt

end Germs

variable {X Y S : Scheme} {P : Type _} [FinComplexSpace P] {s : X ⟶ S}
  {φ ψ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : P} {V M : Type}
  {A : Over (Spec (CommRingCat.of ℂ))} [FinComplexSpace V] [AddObj A]
  (u : Uniformisation (O := ℂ) A V) [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] {ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M}
  {τ τ' : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X} {v₀ : V}
  {b : Spec (CommRingCat.of ℂ) ⟶ S} {g : V → P}

instance : GermClass (AnalyticAt ℂ · w₀) w₀ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "inst._@.Lib.Shimura.Uniformisation.HolomorphicFamilies.1184306901._hygCtx._hyg.6", "w₀"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace IsJet

lemma landsIn (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U) : LandsIn τ U := by sorry

lemma ofSection_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U)
    (s : Γ(X, U)) :
    PointFn.ofSection s (CommRingCat.of (TrivSqZeroExt ℂ M)) τ =
      inl (PointFn.ofSection s (CommRingCat.of ℂ) (φ w₀)) +
      inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀)) := by sorry

lemma unique (hτ : IsJet (M := M) φ w₀ ℓ τ) (hτ' : IsJet φ w₀ ℓ τ') : τ = τ' := by sorry

lemma comp_hom (hτ : IsJet (M := M) φ w₀ ℓ τ) (p : X ⟶ Y) : IsJet (φ · ≫ p) w₀ ℓ (τ ≫ p) := by sorry

lemma congr (hτ : IsJet (M := M) φ w₀ ℓ τ) (h_eq : φ =ᶠ[𝓝 w₀] ψ) : IsJet ψ w₀ ℓ τ := by sorry

lemma fst_comp (hτ : IsJet (M := M) φ w₀ ℓ τ) : specMap (fstHom ℂ ℂ M).toRingHom ≫ τ = φ w₀ := by sorry

lemma comp_base_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) (h_over : ∀ w : P, φ w ≫ s = b) :
    τ ≫ s = specMap (algebraMap ℂ (TrivSqZeroExt ℂ M)) ≫ b := by sorry

end IsJet

lemma HolomorphicAt.comp (hφ : HolomorphicAt φ (g v₀)) (hg : AnalyticAt ℂ g v₀) :
    HolomorphicAt (fun v : V ↦ φ (g v)) v₀ := by sorry

lemma HolomorphicAt.exists_isJet (hφ : HolomorphicAt φ w₀) (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) :
    ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X, IsJet (M := M) φ w₀ ℓ τ := by sorry

lemma isJet_comp_iff {τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ X} {v₀ v : V}
    {g' : V →L[ℂ] P} {g : V → P} (hg : HasFDerivAt (𝕜 := ℂ) g g' v₀) (hφ : HolomorphicAt φ (g v₀)) :
    IsJet (fun u : V ↦ φ (g u)) v₀ (LinearMap.applyₗ v) τ ↔
      IsJet φ (g v₀) (LinearMap.applyₗ (g' v)) τ := by sorry

lemma isFirstOrderConst_iff {v : P} :
    IsFirstOrderConst φ w₀ v ↔ ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U →
      fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀ v = 0 := by sorry

lemma Uniformisation.isHolomorphicImmersionAt_of_isPullback {p : A.left ⟶ X}
    {c : Spec (CommRingCat.of ℂ) ⟶ S} (h_pb : IsPullback p A.hom s c) (z : V) :
    IsHolomorphicImmersionAt (atGeneric u.expMap · ≫ p) z := by sorry

lemma HolomorphicAt.isFirstOrderConst_of_nsmul {v : P} {𝒜 : Over X} [AddObj 𝒜]
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ 𝒜.left)} {d n : ℕ} (h : HolomorphicAt φ w₀)
    (hd : SmoothOfRelativeDimension d 𝒜.hom) (hn : n ≠ 0)
    (h_still : IsFirstOrderConst (φ · ≫ (n • 𝟙 𝒜).left) w₀ v) : IsFirstOrderConst φ w₀ v := by sorry

lemma Uniformisation.hasSignature_iff {O : Type} {d : ℕ} [CommRing O] [ModuleObj O A]
    {F : O → V →L[ℂ] V} (hF : ∀ (a : O) (w : V), u.expMap (F a w) = a • u.expMap w) {𝒜 : Over S}
    [AddObj 𝒜] [ModuleObj O 𝒜] {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens}
    {z : Fin d → Γ(𝒜.left, U)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p) (hd : Module.finrank ℂ V = d) {ρ : O →+* ℂ} {b c : O} :
    HasSignature ρ b c m ↔
      ∃ Y ≠ (0 : V), (∀ a : O, F a Y = ρ a • Y) ∧
        ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w : V, F b w - ρ c • w = ξ w • Y := by sorry

end HolomorphicFamily

end New

section TorsionOfTorus

open Int Complex AddSubgroup LinearMap ComplexConjugate CategoryTheory MonoidalCategory Module

namespace New

variable {O : Type} [CommRing O] [ValuativeArc O]
  {A : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} [AddObj A] {V : Type} {V' : Type*}
  [FinComplexSpace V] [FinComplexSpace V'] (u : Uniformisation (O := O) A V)

lemma Uniformisation.linear_ext {F G : V' →L[ℂ] V} (h : ∀ z : V', u.expMap (F z) = u.expMap (G z)) :
    F = G := by sorry

lemma relIndex_comap_eq_det_mul_conj_det {L : Submodule ℤ V} [IsFullRankLattice L] {F : V →ₗ[ℂ] V}
    (hF_mem : ∀ z ∈ L, F z ∈ L) (hF_inj : Function.Injective F) :
    relIndex L.toAddSubgroup (L.toAddSubgroup.comap F) = F.det * conj F.det := by sorry

lemma Uniformisation.card_torsion (u : Uniformisation A V) {m : ℕ} (hm : m ≠ 0) :
    Nat.card {y : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of O))) ⟶ A // m • y = 0} =
      m ^ (finrank ℂ V * 2) := by sorry

end New

end TorsionOfTorus

namespace New

open CategoryTheory Complex Finset LineBundle Submodule

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V : Type} {V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  {B B' : ThetaTori.LatticeForm L} {χ χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)

lemma Uniformisation.atGeneric_add (a z : V) :
    atGeneric u.expMap (z + a) = atGeneric u.expMap z ≫ (translation (u.expMap a)).1 := by sorry

open MonoidalCategory in

lemma atGeneric_add_of_map_eq_zero
    (s : V →+ (𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of O))) ⟶ X)) {l : V} (hl : s l = 0)
    (z : V) : atGeneric s (z + l) = atGeneric s z := by sorry

lemma Uniformisation.atGeneric_add_of_mem (l : V) (hl : l ∈ u.lattice) (z : V) :
    atGeneric u.expMap (z + l) = atGeneric u.expMap z := by sorry

lemma Uniformisation.holomorphicAt (z : V) : HolomorphicAt (atGeneric u.expMap) z := by sorry

namespace HasThetaCoords

lemma pull (h : HasThetaCoords L e N B χ θ) {S' : AlgebraicGeometry.Scheme} {L' : Submodule ℤ V'}
    {e' : V' → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S')} {f : S' ⟶ S} (F : V' →L[ℂ] V)
    (he : ∀ z : V', e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L) :
    HasThetaCoords L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) := by sorry

lemma pow (h : HasThetaCoords L e N B χ θ) (m : ℕ) :
    HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun (z : V) (i : Fin m → ι) ↦
      ∏ a : Fin m, θ z (i a) := by sorry

lemma pull_translate (h : HasThetaCoords L e N B χ θ) {f : S ⟶ S} {a : V}
    (he : ∀ z : V, e (z + a) = e z ≫ f) :
    HasThetaCoords L e (N.pull f) B (fun l : V ↦ χ l * B.riemannPhase l a)
      fun (z : V) (i : ι) ↦ B.thetaShift a (fun x : V ↦ θ x i) z := by sorry

lemma mul (h : HasThetaCoords L e N B χ θ) (h' : HasThetaCoords L e M B' χ' θ') :
    HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun (z : V) (p : ι × κ) ↦ θ z p.1 * θ' z p.2 := by sorry

lemma exists_theta_of_isSection (h : HasThetaCoords L e N B χ θ)
    (h' : HasThetaCoords L e M B' χ' θ') {w : ι × κ → PointFn S}
    (hw : (N.mul M.inv).IsSection w) (he : ∀ z : V, HolomorphicAt e z)
    (hL : ∀ l ∈ L, ∀ (z : V) (q : ι × κ),
      w q (CommRingCat.of ℂ) (e (z + l)) = w q (CommRingCat.of ℂ) (e z)) :
    ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ (i : ι) (a : κ) (z : V), θ z i ≠ 0 → θ' z a ≠ 0 →
      w (i, a) (CommRingCat.of ℂ) (e z) = G z * θ' z a / θ z i := by sorry

lemma riemannForm_eq_of_isFrame (h : HasThetaCoords L e N B χ θ)
    (h' : HasThetaCoords L e M B' χ' θ') [IsFullRankLattice L] {w : ι × κ → PointFn S}
    (hw : (N.mul M.inv).IsFrame w) (he : ∀ z : V, HolomorphicAt e z)
    (hL : ∀ l ∈ L, ∀ z : V, e (z + l) = e z) :
    B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l = χ' l) ∧
    ∃ c : ℂ, ∀ (i : ι) (a : κ) (z : V), θ z i ≠ 0 → θ' z a ≠ 0 →
      w (i, a) (CommRingCat.of ℂ) (e z) = c * exp ((B z z - B' z z) / 2) * θ' z a / θ z i := by sorry

end HasThetaCoords

end New

end
