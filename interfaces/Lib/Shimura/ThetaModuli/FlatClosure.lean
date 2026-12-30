import Lib.General.Algebra.MultivariatePolynomials
import Lib.General.Geometry.GeometricPoints
import Lib.General.LinearAlgebra.MatrixPolynomials

noncomputable section

namespace New.Variety.ThetaNull

section CutOutIdeals

open AddSemigroupIdeal Finsupp Set

variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [IsLocalHom φ]

variable [Finite J] in

instance : Fintype (degree ⁻¹' {d} : Set (J →₀ ℕ)) := (finite_of_degree_eq d).fintype

def IsCutDegree (J : Type) (d r : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ M : AddSemigroupIdeal (J →₀ ℕ), (∀ i ≤ d, (degree ⁻¹' {r ^ i} \ M.carrier).ncard ≤ σ i) →
      ∀ i : ℕ, (degree ⁻¹' {r ^ i} \ M.carrier).ncard ≤ σ i

def thetaRanks {G : Type*} [AddGroup G] (T : AddSubgroup G) (r j : ℕ) : ℕ :=
  (Nat.card {y : G // r ^ j • y ∈ T}).sqrt

lemma eventually_isCutDegree (J : Type) [Finite J] (r : ℕ) (σ : ℕ → ℕ) :
    ∀ᶠ d : ℕ in Filter.atTop, IsCutDegree J d r σ := by sorry

open MvPolynomial Module Submodule Ideal.Quotient Matrix LinearMap Finite

abbrev imageMod : Submodule A (MvPolynomial J A) → Submodule A (MvPolynomial J A ⧸ T) :=
  Submodule.map (mkₐ A T).toLinearMap

structure IsCutOut (r i : ℕ) (σ : ℕ → ℕ) (c : J) (p : ι → J → k) (I : Ideal (MvPolynomial J k)) :
    Prop where

  X_sub_one_mem : X c - 1 ∈ I

  rank (j : ℕ) : finrank k (imageMod I (homogeneousSubmodule J k (r ^ j))) = σ j

  mem_iff_vanish (j : ℕ) (hj : j ≤ i) (f : MvPolynomial J k)
    (hf : f ∈ homogeneousSubmodule J k (r ^ j)) : f ∈ I ↔ ∀ a : ι, eval (p a) f = 0

lemma restrictSupport_le_homogeneousSubmodule {M : Set (J →₀ ℕ)} :
    restrictSupport A (degree ⁻¹' {d} \ M) ≤ homogeneousSubmodule J A d := by sorry

variable [Finite J] in

instance : Module.Finite A (homogeneousSubmodule J A d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["J", "A", "inst._@.Lib.Shimura.ThetaModuli.FlatClosure.58927551._hygCtx._hyg.8", "d", "inst._@.Lib.Shimura.ThetaModuli.FlatClosure.58927551._hygCtx._hyg.31"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma imageMod_homogeneousSubmodule_eq [Finite J] (o : MonomialOrder J) {W : Set (J →₀ ℕ)}
    (h_lead : ∀ m ∈ W, ∃ g ∈ T,
      m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support)
    {B : Type} [CommRing B] (ρ : A →+* B) {I : Ideal (MvPolynomial J B)}
    (hI : ∀ f ∈ T, f.map ρ ∈ I) :
    imageMod I (homogeneousSubmodule J B d) =
      imageMod I (restrictSupport B (degree ⁻¹' {d} \ W)) := by sorry

lemma eq_zero_of_ncard_le_finrank {I : Ideal (MvPolynomial J k)} {S : Set (J →₀ ℕ)} [Finite S]
    (h_rank : S.ncard ≤ finrank k (imageMod I (restrictSupport k S))) {s : MvPolynomial J k}
    (hs : s ∈ restrictSupport k S) (hsI : s ∈ I) : s = 0 := by sorry

lemma exists_independent_monomials (I : Ideal (MvPolynomial J k)) (S : Set (J →₀ ℕ)) [Finite S] :
    ∃ e : Fin (finrank k (imageMod I (restrictSupport k S))) → S,
      LinearIndependent k fun b : Fin (finrank k (imageMod I (restrictSupport k S))) ↦
        mkₐ k I (monomial (e b) 1) := by sorry

lemma IsCutOut.minors_eq_zero_iff {r i j n : ℕ} {σ : ℕ → ℕ} {c : J} {p : ι → J → k}
    {I : Ideal (MvPolynomial J k)} (hI : IsCutOut r i σ c p I) (hj : j ≤ i) {μ : Fin n → J →₀ ℕ}
    (hμ : ∀ b : Fin n, (μ b).degree = r ^ j) :
    (∀ a : Fin n → ι, (of fun s b : Fin n ↦ eval (p (a s)) (monomial (μ b) 1)).det = 0) ↔
      ¬LinearIndependent k fun b : Fin n ↦ mkₐ k I (monomial (μ b) 1) := by sorry

def cofactorForm {n : ℕ} (p : Fin n → J → A) (μ : Fin (n + 1) → J →₀ ℕ) : MvPolynomial J A :=
  ∑ l : Fin (n + 1),
    ((of fun s b : Fin n ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val) •
      monomial (μ l) 1

lemma IsCutOut.map_cofactorForm_mem [Finite J]
    {ρ : A →+* k} {r i j : ℕ} {σ : ℕ → ℕ} {c : J} {P : ι → J → A}
    {I : Ideal (MvPolynomial J k)} (hI : IsCutOut r i σ c (fun a : ι ↦ ρ ∘ P a) I) (hj : j ≤ i)
    (a : Fin (σ j) → ι) {μ : Fin (σ j + 1) → J →₀ ℕ}
    (hμ : ∀ b : Fin (σ j + 1), (μ b).degree = r ^ j) :
    MvPolynomial.map ρ (cofactorForm (fun s : Fin (σ j) ↦ P (a s)) μ) ∈ I := by sorry

open scoped Classical in

def leadingExponents (o : MonomialOrder J) : AddSemigroupIdeal (J →₀ ℕ) where
  carrier :=
    {m : J →₀ ℕ | ∃ g ∈ T, m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧
      m ∈ (g.map φ).support}
  vadd_mem' n m := by

    rintro ⟨g, hgT, hm_lead, hg_form, hm_supp⟩
    have h_map : (monomial n 1 * g).map φ = monomial n 1 * g.map φ := by simp
    have hn_ne : (monomial n 1 : MvPolynomial J k) ≠ 0 := by simp
    have hg_ne : g.map φ ≠ 0 := ne_zero_iff.mpr ⟨m, MvPolynomial.mem_support_iff.mp hm_supp⟩
    have h_lead : n + m = o.degree ((monomial n 1 * g).map φ) := by
      rw [h_map, o.degree_mul hn_ne hg_ne, o.degree_monomial, ite_eq_right one_ne_zero, ← hm_lead]
    refine ⟨monomial n 1 * g, T.mul_mem_left _ hgT, h_lead, ?_, ?_⟩
    · simpa using (isHomogeneous_monomial 1 rfl).mul hg_form
    · simpa [h_lead, h_map] using o.degree_mem_support (mul_ne_zero hn_ne hg_ne)

lemma IsCutOut.ncard_diff_leadingExponents_le [Finite J]
    (o : MonomialOrder J) {r i j : ℕ} {σ : ℕ → ℕ} {c : J}
    {P : ι → J → A} {I₀ : Ideal (MvPolynomial J k)}
    (hI₀ : IsCutOut r i σ c (fun a : ι ↦ φ ∘ P a) I₀) (hj : j ≤ i)
    (h_reduce : ∀ f ∈ T, MvPolynomial.map φ f ∈ I₀)
    (h_cofactor : ∀ (a : Fin (σ j) → ι) (μ : Fin (σ j + 1) → J →₀ ℕ),
      (∀ b : Fin (σ j + 1), (μ b).degree = r ^ j) →
        cofactorForm (fun s : Fin (σ j) ↦ P (a s)) μ ∈ T) :
    (degree ⁻¹' {r ^ j} \ (leadingExponents φ T o).carrier).ncard ≤ σ j := by sorry

private lemma flat_of_exists_restrictSupport_of_eq_zero {S : ℕ → Set (J →₀ ℕ)}
    (h_span : ∀ (j : ℕ) (x : MvPolynomial J A), x.totalDegree ≤ j →
      ∃ s ∈ restrictSupport A (S j), mkₐ A T s = mkₐ A T x)
    (h_free : ∀ (j : ℕ) (s : MvPolynomial J A), s ∈ restrictSupport A (S j) → s ∈ T → s = 0) :
    Flat A (MvPolynomial J A ⧸ T) := by sorry

lemma eq_map_and_flat_of_isCutOut [Finite J]
    [Field K] {ψ : κ → A →+* K} {r i : ℕ} {σ : ℕ → ℕ} {c : J}
    {I₀ : Ideal (MvPolynomial J k)} (hψ : ∀ a : A, (∀ n : κ, ψ n a = 0) → a = 0) (hr : 1 < r)
    (h_degree : IsCutDegree J i r σ) {P : ι → J → A} {I : κ → Ideal (MvPolynomial J K)}
    (hI₀ : IsCutOut r i σ c (fun a : ι ↦ φ ∘ P a) I₀)
    (hI : ∀ n : κ, IsCutOut r i σ c (fun a : ι ↦ ψ n ∘ P a) (I n))
    (hT : ∀ f : MvPolynomial J A, f ∈ T ↔ ∀ n : κ, MvPolynomial.map (ψ n) f ∈ I n) :
    I₀ = T.map (MvPolynomial.map φ) ∧
      Flat A (MvPolynomial J A ⧸ T) := by sorry

end CutOutIdeals

section FlatClosure

open CategoryTheory AlgebraicGeometry Limits LineBundle MvPolynomial Scheme RingHom Flat pullback
  Over PointFn

def IsCutOutAt {J I K : Type} [Field K] {S : Scheme} (r i : ℕ) (σ : ℕ → ℕ) (P : I → LineBundle S J)
    (t : Spec (CommRingCat.of K) ⟶ S) (Z : Set (J → K)) : Prop :=

  ∀ l : I → J,
    (∀ a : I, LandsIn t ((P a).opens (l a))) →
    ∀ c : J,
      IsCutOut r i σ c (fun a j ↦ (P a).transition (l a) j (CommRingCat.of K) t)
        (⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j ↦ v j / v c))

lemma isCutOut_of_isCutOutAt {J I K : Type} {S : Scheme} {r i : ℕ} {σ : ℕ → ℕ} [Field K]
    {P : I → LineBundle S J} (hP : ∀ a : I, (P a).IsLinearSystem) {R : CommRingCat} {s : Spec R ⟶ S}
    {l : I → J} (hl : ∀ a : I, LandsIn s ((P a).opens (l a))) {φ : R ⟶ CommRingCat.of K}
    {t : Spec (CommRingCat.of K) ⟶ S} {Z : Set (J → K)} (ht : Spec.map φ ≫ s = t)
    (hZ : IsCutOutAt r i σ P t Z) (c : J) :
    IsCutOut r i σ c (fun a : I ↦ φ.hom ∘ fun j : J ↦ (P a).transition (l a) j R s)
      (⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j : J ↦ v j / v c)) := by sorry

structure IsFlatClosure {J W κ : Type} {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    (θ : κ → W → J → ℂ) {A : Over S} (N : LineBundle A.left J)
    (e : ∀ n : κ, W → (Over.mk (η n) ⟶ A)) : Prop where

  isProjEmbedding : IsProjEmbedding N A.hom

  flat : Flat A.hom

  isHomogeneousCoords (n : κ) (z : W) : IsHomogeneousCoords N (e n z).left (θ n z)

  isSeparatingFamily_fibre (n : κ) :
    IsSeparatingFamily (X := pullback A.hom (η n)) fun z : W ↦
      pullback.lift (e n z).left (𝟙 (Spec (CommRingCat.of ℂ))) (e n z).w

  allSpecializeTo_isReduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t)

  isSeparatingFamily : IsSeparatingFamily fun s : κ × W ↦ (e s.1 s.2).left

structure IsChartPresentation {J : Type} {X : Scheme} {R : CommRingCat} (L : LineBundle X J)
    (s : X ⟶ Spec R) (c : J) (u : MvPolynomial J R →+* Γ(X, L.opens c)) : Prop where

  isAffineOpen : IsAffineOpen (L.opens c)

  surjective : Function.Surjective u

  specMap_comp_C : specMap (u.comp C) = isAffineOpen.fromSpec ≫ s

  ofSection_eq {B : CommRingCat} {t : Spec B ⟶ X} (ht : LandsIn t (L.opens c))
    (f : MvPolynomial J R) :
    ofSection (u f) B t = eval₂Hom (Spec.preimage (t ≫ s)).hom (L.transition c · B t) f

section Charts

variable {J : Type} {X : Scheme} {R : CommRingCat} {L : LineBundle X J} {s : X ⟶ Spec R}
  {u : ∀ c : J, MvPolynomial J R →+* Γ(X, L.opens c)}

lemma flat_of_isChartPresentation (hu : ∀ c : J, IsChartPresentation L s c (u c))
    (h_flat : ∀ c : J, Module.Flat R (MvPolynomial J R ⧸ ker (u c))) : Flat s := by sorry

lemma isReduced_of_isChartPresentation (hu : ∀ c : J, IsChartPresentation L s c (u c))
    (h_rad : ∀ c : J, (ker (u c)).IsRadical) : IsReduced X := by sorry

end Charts

lemma isDenseFamily_of_isChartPresentation {J W : Type} {X : Scheme} {L : LineBundle X J}
    {s : X ⟶ Spec (CommRingCat.of ℂ)} {u : ∀ c : J, MvPolynomial J ℂ →+* Γ(X, L.opens c)}
    (hu : ∀ c : J, IsChartPresentation L s c (u c)) {x : W → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hx_over : ∀ v : W, x v ≫ s = 𝟙 (Spec (CommRingCat.of ℂ))) {θ : W → J → ℂ}
    (hx : ∀ v : W, L.IsHomogeneousCoords (x v) (θ v))
    (h_ideal : ∀ c : J,
      ⨅ v ∈ {v ∈ Set.range θ | v c ≠ 0}, ker (MvPolynomial.eval (v · / v c)) ≤ ker (u c)) :
    IsDenseFamily x := by sorry

lemma IsChartPresentation.ker_le_ker_iff {J B : Type} [CommRing B] {A S : Scheme}
    {N : LineBundle A J} {z : A ⟶ S} {R : CommRingCat} {b : Spec R ⟶ S} {c : J}
    {u : MvPolynomial J R →+* Γ(pullback z b, (N.pull (fst z b)).opens c)}
    (hu : IsChartPresentation (N.pull (fst z b)) (snd z b) c u) (φ : MvPolynomial J R →+* B) :
    ker u ≤ ker φ ↔ ∃ y : Spec (CommRingCat.of B) ⟶ A, LandsIn y (N.opens c) ∧
      y ≫ z = specMap (φ.comp C) ≫ b ∧
      ∀ j : J, N.transition c j (CommRingCat.of B) y = φ (X j) := by sorry

lemma IsChartPresentation.mem_ker_stalk_iff {J W ι : Type} [Finite ι] {A S : Scheme} [IsReduced A]
    [IsReduced S] {N : LineBundle A J} {z : A ⟶ S} {p : S} {c : J}
    {u : MvPolynomial J (S.presheaf.stalk p) →+*
      Γ(pullback z (S.fromSpecStalk p), (N.pull (fst z (S.fromSpecStalk p))).opens c)}
    (hu : IsChartPresentation (N.pull (fst z (S.fromSpecStalk p))) (snd z (S.fromSpecStalk p)) c u)
    {ξ : ι → (Spec (CommRingCat.of ℂ) ⟶ S)} {θ : ι → W → J → ℂ}
    {x : ι × W → (Spec (CommRingCat.of ℂ) ⟶ A)} (h_dense : IsDenseFamily x)
    (h_over : ∀ w : ι × W, x w ≫ z = ξ w.1)
    (h_coords : ∀ w : ι × W, N.IsHomogeneousCoords (x w) (θ w.1 w.2))
    (f : MvPolynomial J (S.presheaf.stalk p)) :
    f ∈ ker u ↔
      ∀ (a : ι) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ),
        Spec.map ψ ≫ S.fromSpecStalk p = ξ a →
        MvPolynomial.map ψ.hom f ∈
          ⨅ v ∈ {v ∈ Set.range (θ a) | v c ≠ 0}, ker (MvPolynomial.eval (v · / v c)) := by sorry

lemma flat_stalkMap_of_flat_snd {A S : Scheme} {z : A ⟶ S} {p : S}
    (h_flat : Flat (snd z (S.fromSpecStalk p))) {a : A} (ha : z a ⤳ p) :
    (z.stalkMap a).hom.Flat := by sorry

lemma exists_reduced_projective_closure {J Ω : Type} [Finite J] {S : Scheme}
    (ξ : Ω → (Spec (CommRingCat.of ℂ) ⟶ S)) {θ : Ω → J → ℂ} (hθ : ∀ w : Ω, θ w ≠ 0) :
    ∃ (A : Scheme) (z : A ⟶ S) (N : LineBundle A J) (x : Ω → (Spec (CommRingCat.of ℂ) ⟶ A)),
      N.IsProjEmbedding z ∧
      IsSeparatingFamily x ∧
      (∀ w : Ω, x w ≫ z = ξ w) ∧
      ∀ w : Ω, N.IsHomogeneousCoords (x w) (θ w) := by sorry

lemma flat_snd_and_iInf_ker_eq_of_isCutOutAt {J W ι I κ : Type} {S : Scheme} {r i : ℕ}
    {σ : ℕ → ℕ} [Finite J] [Finite ι] [IsReduced S] {j : ι → κ}
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} (hη_dense : IsDenseFamily fun a : ι ↦ η (j a))
    {P : I → LineBundle S J} (h_lin : ∀ a : I, (P a).IsLinearSystem) (hr : 1 < r)
    (h_deg : IsCutDegree J i r σ) {θ : κ → W → J → ℂ}
    (h_fib : ∀ n : κ, IsCutOutAt r i σ P (η n) (Set.range (θ n)))
    {A : Scheme} [IsReduced A] {z : A ⟶ S} {N : LineBundle A J}
    {x₀ : ι × W → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ w : ι × W, x₀ w ≫ z = η (j w.1))
    (h_coords : ∀ w : ι × W, N.IsHomogeneousCoords (x₀ w) (θ (j w.1) w.2))
    {u : ∀ {R : CommRingCat} (b : Spec R ⟶ S) (c : J),
      MvPolynomial J R →+* Γ(pullback z b, (N.pull (fst z b)).opens c)}
    (hu : ∀ {R : CommRingCat} (b : Spec R ⟶ S) (c : J),
      IsChartPresentation (N.pull (fst z b)) (snd z b) c (u b c))
    {k : Type} [Field k] {t : Spec (.of k) ⟶ S} {Z : Set (J → k)}
    (hZ : IsCutOutAt r i σ P t Z) :
    Flat (snd z (S.fromSpecStalk (t (IsLocalRing.closedPoint k)))) ∧
      ∀ c : J, ⨅ v ∈ {v ∈ Z | v c ≠ 0}, ker (eval (v · / v c)) = ker (u t c) := by sorry

lemma exists_isHomogeneousCoords_of_ker_le_ker {J : Type} {A S : Scheme} {z : A ⟶ S}
    {N : LineBundle A J} (h_emb : N.IsProjEmbedding z) {ξ : Spec (CommRingCat.of ℂ) ⟶ S} {c : J}
    {u : MvPolynomial J (CommRingCat.of ℂ) →+* Γ(pullback z ξ, (N.pull (fst z ξ)).opens c)}
    (hu : IsChartPresentation (N.pull (fst z ξ)) (snd z ξ) c u) {θ₀ : J → ℂ} (hc : θ₀ c ≠ 0)
    (h_le : ker u ≤ ker (eval (θ₀ · / θ₀ c))) :
    ∃ x : Over.mk ξ ⟶ Over.mk z, N.IsHomogeneousCoords x.left θ₀ := by sorry

lemma exists_isFlatClosure {J W ι I κ : Type} {S : Scheme} {r i : ℕ} {σ : ℕ → ℕ} [Finite J]
    [Finite ι] [IsReduced S] (j : ι → κ) {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    (hη_dense : IsDenseFamily fun a : ι ↦ η (j a)) {P : I → LineBundle S J}
    (h_lin : ∀ a : I, (P a).IsLinearSystem) (hr : 1 < r) (h_deg : IsCutDegree J i r σ)
    {θ : κ → W → J → ℂ} (hθ : ∀ (n : κ) (v : W), θ n v ≠ 0)
    (h_fib : ∀ n : κ, IsCutOutAt r i σ P (η n) (Set.range (θ n)))
    (h_specialize_cut : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (.of k) ⟶ S) ↦
      ∃ Z : Set (J → k), IsCutOutAt r i σ P t Z) :
    ∃ (A : Over S) (N : LineBundle A.left J) (e : ∀ n : κ, W → (Over.mk (η n) ⟶ A)),
      IsFlatClosure θ N e := by sorry

end FlatClosure

end New.Variety.ThetaNull

end
