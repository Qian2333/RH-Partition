import Lib.General.Geometry.GeometricPoints
import Lib.LocalGL.Green.TauFunctions
import Lib.Shimura.Uniformisation.HolomorphicFamilies

noncomputable section

section ExtendEmbedding

open Cardinal IsAlgClosed

lemma New.exists_ringEquiv_extend {L : Type} {K : Type*} [Field L] [IsAlgClosed L] [CommRing K]
    [Countable K] (h_mk : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃+* L, ∀ a : K, σ (f a) = g a := by sorry

end ExtendEmbedding

section ComplexExtension

open Cardinal

lemma New.exists_ringHom_complex_extend {D : Type*} {K : Type} [CommRing D] [Countable D] [Field K]
    {f : D →+* K} {φ : D →+* ℂ} (hf : Function.Injective f) (hφ : Function.Injective φ)
    (h_le : #K ≤ #ℂ) :
    ∃ ψ : K →+* ℂ, ψ.comp f = φ := by sorry

end ComplexExtension

section FaithfulChar

open WittVector Algebra IsIntegral Function RingHom

theorem New.exists_injective_mulChar (k : Type*) [Field k] [Finite k] :
    ∃ T : MulChar (AlgebraicClosure k) ℂ, Injective T := by sorry

instance New.faithfulChar_injective {k : Type*} [Field k] [Finite k] :
    IsFaithfulMulChar (AlgebraicClosure k) (faithfulChar k) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.General.Geometry.GaloisCovers.918728868._hygCtx._hyg.3", "inst._@.Lib.General.Geometry.GaloisCovers.918728868._hygCtx._hyg.6"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end FaithfulChar

namespace New.Variety

section GenericPoint

open CategoryTheory AlgebraicGeometry IsLocalRing PointFn Algebra Spec

lemma countable_sections {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R) [Countable R]
    [LocallyOfFiniteType s] {W : X.Opens} (h : IsAffineOpen W) : Countable Γ(X, W) := by sorry

lemma exists_countable_residue_point {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R) [Countable R]
    [LocallyOfFiniteType s] {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ X) :
    ∃ᵉ (z : X) (φ : X.residueField z →+* K),
      specMap φ ≫ X.fromSpecResidueField z = t ∧ Countable (X.residueField z) := by sorry

lemma exists_mem_forall_ne_zero_of_analyticOnNhd {P : Type} [FinComplexSpace P] {ι : Type*}
    [Countable ι] (g : ι → P → ℂ) {N V : Set P} (hN_open : IsOpen N) (hN_conn : IsPreconnected N)
    (hg : ∀ i : ι, AnalyticOnNhd ℂ (g i) N) (hV : IsOpen V) (h_nonempty : (N ∩ V).Nonempty) :
    ∃ b ∈ N, b ∈ V ∧ ∀ i : ι, ∀ e ∈ N, g i e ≠ 0 → g i b ≠ 0 := by sorry

lemma exists_mem_eventually_specializes {P : Type} [FinComplexSpace P] {U : Set P} {X : Scheme}
    {R : CommRingCat} (s : X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} (hU : IsOpen U) (hφ : ∀ b ∈ U, HolomorphicAt φ b)
    {V : Set P} (hV : IsOpen V) {c : P} (hcV : c ∈ closure V) (hcU : c ∈ U) :
    ∃ b ∈ V, ∀ᶠ e in nhds c, φ b (closedPoint ℂ) ⤳ φ e (closedPoint ℂ) := by sorry

lemma exists_generic_member {P : Type} [FinComplexSpace P] {U : Set P} {X : Scheme}
    {R : CommRingCat} (s : X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} (hU : IsOpen U)
    (h_conn : IsConnected U) (hφ : ∀ b ∈ U, HolomorphicAt φ b) :
    ∃ b ∈ U, ∀ c ∈ U, φ b (closedPoint ℂ) ⤳ φ c (closedPoint ℂ) := by sorry

end GenericPoint

section GaloisCovers

open CategoryTheory AlgebraicGeometry Limits RingHom Over Set Scheme IsArtinianRing Pi pullback
  CommRingCat Ideal Quotient Algebra TensorProduct Function Finset Module Spec OverMorphism
  FormallyUnramified LocallyQuasiFinite IsOpenImmersion IsLocalization IsIntegralClosure

attribute [local instance low] Fintype.ofFinite

structure ReducedClosure {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J]
    {Z : J → Over S} (F : (j : J) → A → (Over.mk b ⟶ Z j)) where

  scheme : Over S

  incl : scheme ⟶ ∏ᶜ Z

  point (a : A) : Over.mk b ⟶ scheme

  point_incl (a : A) : point a ≫ incl = Pi.lift fun j : J ↦ F j a

  isClosedImmersion : IsClosedImmersion incl.left

  isSeparatingFamily : IsSeparatingFamily fun a : A ↦ (point a).left

attribute [instance] ReducedClosure.isClosedImmersion

variable {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J] {Z : J → Over S}
  {F : (j : J) → A → (Over.mk b ⟶ Z j)}

instance (C : ReducedClosure F) : AlgebraicGeometry.IsReduced C.scheme.left := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "b", "J", "A", "inst._@.Lib.General.Geometry.GaloisCovers.4010223007._hygCtx._hyg.16", "Z", "F", "C"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def ReducedClosure.proj (C : ReducedClosure F) (j : J) : C.scheme ⟶ Z j := C.incl ≫ Pi.π Z j

@[simp]
lemma ReducedClosure.point_comp_proj (C : ReducedClosure F) (a : A) (j : J) :
    C.point a ≫ C.proj j = F j a := by sorry

instance : Nonempty (ReducedClosure F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "b", "J", "A", "inst._@.Lib.General.Geometry.GaloisCovers.3399167221._hygCtx._hyg.16", "Z", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma ReducedClosure.hom_ext (C : ReducedClosure F) {T : Over S} {f g : T ⟶ C.scheme}
    (h : ∀ j : J, f ≫ C.proj j = g ≫ C.proj j) : f = g := by sorry

lemma ReducedClosure.exists_lift (C : ReducedClosure F) {J' : Type} [Finite J'] {Z' : J' → Over S}
    {F' : (j : J') → A → (Over.mk b ⟶ Z' j)} {C' : ReducedClosure F'}
    (σ : A → A) (f : (j : J) → (C'.scheme ⟶ Z j))
    (h : ∀ (a : A) (j : J), C'.point a ≫ f j = F j (σ a)) :
    ∃ g : C'.scheme ⟶ C.scheme,
      (∀ j : J, g ≫ C.proj j = f j) ∧ ∀ a : A, C'.point a ≫ g = C.point (σ a) := by sorry

lemma etale_of_simply_transitive {A : Type*} {B : Type} {G : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Group G] [Finite G]
    (h_inj : Function.Injective (algebraMap A B)) (σ : G →* (B →ₐ[A] B)ᵐᵒᵖ)
    (h_points : ∀ (k : Type) [Field k] [Algebra A k] (x y : B →ₐ[A] k),
      ∃! g : G, ∀ b : B, x ((σ g).unop b) = y b)
    (h_invariant : ∀ s : B, (∀ g : G, (σ g).unop s = s) → ∃ a : A, algebraMap A B a = s) :
    Algebra.Etale A B := by sorry

lemma isGaloisCovering_of_complex_points {R : CommRingCat} [IsDomain R] {W Z : Over (Spec R)}
    [IsProper W.hom] [IsSeparated Z.hom] {c : W ⟶ Z} {Δ : FiniteGrp}
    {s : Δ →* CategoryTheory.End W} [Countable R] [Algebra R ℂ]
    (hR : ∀ (k : Type) [Field k] [CharZero k] (f : R →+* k), Function.Injective f)
    (h_inv : ∀ g : Δ.toGrp, (s g).asHom ≫ c = c) (hc : AlgebraicGeometry.Surjective c.left)
    (h_orbit : ∀ y z : specOver R ℂ ⟶ W, y ≫ c = z ≫ c → ∃! g : Δ.toGrp, y ≫ (s g).asHom = z) :
    IsGaloisCovering c s := by sorry

lemma IsGaloisCovering.exists_apply_eq_of_apply_eq.{u} {R : CommRingCat.{u}} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {T X : Scheme} {π : T ⟶ Z.left}
    (h_char : ∀ (K : Type u) [Field K], (Spec (of K) ⟶ T) → CharZero K)
    {p : X ⟶ W.left} (r : X ⟶ T) (hr : p ≫ c.left = r ≫ π) (w v : X) (hv : r v = r w) :
    ∃ g : Δ, (s g).asHom.left (p w) = p v := by sorry

lemma IsGaloisCovering.finite_preimage_singleton.{u} {R : CommRingCat.{u}} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {T X : Scheme} {π : T ⟶ Z.left}
    (h_char : ∀ (K : Type u) [Field K], (Spec (of K) ⟶ T) → CharZero K)
    {p : X ⟶ W.left} (hp : Function.Injective p) (r : X ⟶ T) (hr : p ≫ c.left = r ≫ π) (x : X) :
    (r ⁻¹' {r x}).Finite := by sorry

lemma exists_algHom_specMap_comp_eq {W Z : Scheme} {c : W ⟶ Z} {A B : Type} [CommRing A]
    [CommRing B] [Algebra A B] {p : Spec (of B) ⟶ W} {u : Spec (of A) ⟶ Z}
    (hp : IsPullback p (specMap (algebraMap A B)) c u) (K : Type) [CommRing K] [Algebra A K]
    (y : Spec (of K) ⟶ W) (hy : y ≫ c = specMap (algebraMap A K) ≫ u) :
    ∃ χ : B →ₐ[A] K, specMap χ ≫ p = y := by sorry

lemma IsGaloisCovering.exists_simply_transitive_action {R : CommRingCat} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) :
    ∃ σ : Δ →* (B →ₐ[A] B)ᵐᵒᵖ,
      (∀ g : Δ, specMap (σ g).unop ≫ p = p ≫ (s g).asHom.left) ∧
      ∀ (K : Type) [Field K] [Algebra A K] (x y : B →ₐ[A] K),
        ∃! g : Δ, ∀ b : B, x ((σ g).unop b) = y b := by sorry

section ProductOfFields

variable {N : Type*} [CommRing N] [IsArtinianRing N] [IsReduced N] {Ω : MaximalSpectrum N → Type*}
  [∀ m, CommRing (Ω m)] [∀ m, Algebra N (Ω m)] [∀ m, Algebra (N ⧸ m.asIdeal) (Ω m)]
  [∀ m, IsScalarTower N (N ⧸ m.asIdeal) (Ω m)]

lemma algebraMap_pi_injective
    (hΩ : ∀ m : MaximalSpectrum N, Function.Injective (algebraMap (N ⧸ m.asIdeal) (Ω m))) :
    Function.Injective (algebraMap N (∀ m : MaximalSpectrum N, Ω m)) := by sorry

lemma exists_algebraMap_pi_eq {z : ∀ m : MaximalSpectrum N, Ω m}
    (hz : ∀ m : MaximalSpectrum N, z m ∈ Set.range (algebraMap (N ⧸ m.asIdeal) (Ω m))) :
    ∃ v : N, algebraMap N (∀ m : MaximalSpectrum N, Ω m) v = z := by sorry

end ProductOfFields

lemma exists_algebraMap_eq_of_isIntegral_of_smooth {P A : Type} [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [CommRing A] [Algebra P A] [Algebra.Smooth P A]
    {v : A ⊗[P] FractionRing P} (hv : IsIntegral A v) :
    ∃ x : A, algebraMap A (A ⊗[P] FractionRing P) x = v := by sorry

lemma IsGaloisCovering.isNilpotent_of_forall_mem {R : CommRingCat} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) {σ : Δ →* (B →ₐ[A] B)ᵐᵒᵖ}
    (hσ : ∀ g : Δ, specMap (σ g).unop ≫ p = p ≫ (s g).asHom.left) {I : Ideal B}
    (hI : I.comap (algebraMap A B) = ⊥) {b : B} (hb : ∀ g : Δ, (σ g).unop b ∈ I) :
    IsNilpotent b := by sorry

lemma mem_range_algebraMap_of_forall_apply_eq {A B K Ω : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Algebra A K] [Algebra A Ω]
    [IsScalarTower A K Ω] (χ : B →ₐ[A] Ω) {z : B} (hz : ∀ x : B →ₐ[A] Ω, x z = χ z) :
    χ z ∈ Set.range (algebraMap K Ω) := by sorry

lemma IsGaloisCovering.etale_of_isPullback {R : CommRingCat} {W Z : Over (Spec R)} [IsProper W.hom]
    [IsSeparated Z.hom] {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W}
    (hG : IsGaloisCovering c s) (P : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    {A B : Type} [CommRing A] [Algebra P A] [Algebra.Etale P A]
    [CommRing B] [IsReduced B] [Algebra A B] [Module.Finite A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) :
    Algebra.Etale A B := by sorry

lemma isReduced_pullback_of_flat {X Y T : Scheme} (f : X ⟶ T) (g : Y ⟶ T)
    [IsReduced X] [Flat g] [IsPreimmersion g] : IsReduced (pullback f g) := by sorry

lemma smoothOfRelativeDimension_pullback_snd_comp (d : ℕ) {W Z T E K : Scheme} (c : W ⟶ Z)
    (f : Z ⟶ T) (i : E ⟶ T) (ψ : K ⟶ E) [SmoothOfRelativeDimension d (snd f i)]
    [SmoothOfRelativeDimension 0 (snd c (fst f i))] :
    SmoothOfRelativeDimension d (snd (c ≫ f) (ψ ≫ i)) := by sorry

lemma IsGaloisCovering.smoothOfRelativeDimension_baseChange {R : CommRingCat} [IsDomain R]
    {W Z : Over (Spec R)} [IsProper W.hom] [IsSeparated Z.hom] {c : W ⟶ Z} {Δ : FiniteGrp}
    {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s) (d : ℕ)
    [IsReduced W.left] [SmoothOfRelativeDimension d Z.hom] (k : Type) [Field k] [CharZero k]
    [Algebra R k] [FaithfulSMul R k] :
    SmoothOfRelativeDimension d (pullback.snd W.hom (specMap (algebraMap R k))) := by sorry

end GaloisCovers

end New.Variety

end
