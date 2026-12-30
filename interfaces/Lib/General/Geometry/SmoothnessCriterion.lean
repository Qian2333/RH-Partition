import Lib.General.Analysis.HolomorphicIntegrals
import Lib.Shimura.Uniformisation.HolomorphicFamilies

open CategoryTheory AlgebraicGeometry Spec Set IsLocalRing CommRingCat TrivSqZeroExt Algebra Module
  TensorProduct MvPolynomial KaehlerDifferential IsLocalization.Away Localization LinearMap RingHom
  Cardinal New.PointFn HasRingHomProperty IsStandardSmoothOfRelativeDimension

lemma New.Variety.exists_etale_away_of_faithful {A S V : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [CommRing V] [IsDomain V] [Algebra A S] [Algebra A V]
    [Algebra S V] [IsScalarTower A S V] [FaithfulSMul A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by sorry

lemma New.Variety.span_tmul_differential {R B : Type*} (k : Type*) [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] :
    Submodule.span k (Set.range (TensorProduct.mk B k Ω[B⁄R] 1 ∘ D R B)) = ⊤ := by sorry

lemma New.Variety.exists_span_differentials {R k : Type*} {B : Type} [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] [Algebra.FiniteType R B] {d : ℕ}
    (h_le : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ z : Fin d → B, Submodule.span k
      (Set.range fun i : Fin d ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (z i))) = ⊤ := by sorry

lemma New.Variety.isUnramifiedAt_of_span_differentials {R A B k : Type*} {ι : Sort*} [CommRing R]
    [CommRing A] [CommRing B] [Field k] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra B k] [Algebra.FiniteType A B] (x : ι → A)
    (hx : Submodule.span k
      (Set.range fun i : ι ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (algebraMap A B (x i)))) = ⊤) :
    IsUnramifiedAt A (PrimeSpectrum.comap (algebraMap B k) ⊥).asIdeal := by sorry

lemma New.Variety.isIntegrallyClosed_mvPolynomial_fin {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by sorry

lemma New.Variety.isStandardSmoothOfRelativeDimension_of_mvPolynomial {R S : Type*} {d : ℕ}
    [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S]
    [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin d) R) S] :
    Algebra.IsStandardSmoothOfRelativeDimension d R S := by sorry

lemma New.Variety.exists_isStandardSmoothOfRelativeDimension_away {R S V : Type*} {d : ℕ}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [CommRing V] [IsDomain V]
    [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra (MvPolynomial (Fin d) R) V] [Algebra S V] [IsScalarTower (MvPolynomial (Fin d) R) S V]
    (h_inj : Function.Injective (algebraMap (MvPolynomial (Fin d) R) V))
    (C : StandardEtalePair (MvPolynomial (Fin d) R)) (π : C.Ring →ₐ[MvPolynomial (Fin d) R] S)
    (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d R (Away g) := by sorry

lemma New.Variety.specMap_comp_mono_eq_iff {X : Scheme} {B : CommRingCat} {S : Type} [CommRing S]
    (j : Spec B ⟶ X) [Mono j] (φ ψ : B →+* S) :
    specMap φ ≫ j = specMap ψ ≫ j ↔ ∀ x : B, φ x = ψ x := by sorry

lemma New.Variety.finrank_cotangent_le {d : ℕ} {X : Scheme} {R B : CommRingCat} {k : Type}
    [Field k] [Algebra R B] [Algebra B k] (s : X ⟶ Spec R) (j : Spec B ⟶ X) [Mono j]
    (hj : j ≫ s = specMap (algebraMap R B))
    (h_tangent : ∀ (M : ModuleCat k) (τ : Spec (of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      sqZeroReduction k (Dual k M) ≫ τ = specMap (algebraMap B k) ≫ j →
      τ ≫ s =
        specMap (algebraMap k (TrivSqZeroExt k (Dual k M))) ≫ specMap (algebraMap B k) ≫ j ≫ s →
      (∀ l : M,
        specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ τ =
          specMap (algebraMap k (TrivSqZeroExt k k)) ≫ specMap (algebraMap B k) ≫ j →
        l = 0) →
      Module.finrank k M ≤ d) :
    Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d := by sorry

lemma New.Variety.inl_fst_eq_of_formallyUnramified {A B K : Type*} [CommRing A] [CommRing B]
    [CommRing K] [Algebra A B] [FormallyUnramified A B] (θ : B →+* TrivSqZeroExt K K)
    (hθ : ∀ a : A, (θ (algebraMap A B a)).snd = 0) (x : B) :
    TrivSqZeroExt.inl (θ x).fst = θ x := by sorry

lemma New.Variety.eq_zero_of_fderiv_ofSection_eq_zero {A : Type*} [CommRing A] {d : ℕ} {X : Scheme}
    {W : X.Opens} [Algebra A Γ(X, W)] {f : Γ(X, W)} [FormallyUnramified A (Away f)]
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b v : Fin d → ℂ} (hW : IsAffineOpen W)
    (h_imm : IsHolomorphicImmersionAt φ b) (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (hA : ∀ a : A, fderiv ℂ
      (fun w : Fin d → ℂ ↦ PointFn.ofSection (algebraMap A Γ(X, W) a) (of ℂ) (φ w)) b v = 0) :
    v = 0 := by sorry

lemma New.Variety.eq_zero_of_eventually_eval_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {Z : (Fin d → ℂ) → Fin d → ℂ} {Z' : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} {b : Fin d → ℂ} {u : R →+* ℂ}
    (hu : Function.Injective u) (hZ : HasStrictFDerivAt Z Z' b) (hZ' : Z'.range = ⊤)
    {Q : MvPolynomial (Fin d) R}
    (hQ : ∀ᶠ w : Fin d → ℂ in nhds b, MvPolynomial.eval (Z w) (Q.map u) = 0) : Q = 0 := by sorry

lemma New.Variety.eq_zero_of_eventually_ofSection_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {X : Scheme} {W : X.Opens} [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [FormallyUnramified (MvPolynomial (Fin d) R) (Away f)]
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ} {u : R →+* ℂ}
    {Z : (Fin d → ℂ) → Fin d → ℂ} (hW : IsAffineOpen W) (h_imm : IsHolomorphicImmersionAt φ b)
    (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (hu : Function.Injective u) (hZ : AnalyticAt ℂ Z b)
    (h_eval : ∀ P : MvPolynomial (Fin d) R,
      (fun w : Fin d → ℂ ↦
          PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P) (of ℂ) (φ w))
        =ᶠ[nhds b] (fun y : Fin d → ℂ ↦ MvPolynomial.eval y (P.map u)) ∘ Z)
    {Q : MvPolynomial (Fin d) R}
    (hQ : ∀ᶠ w : Fin d → ℂ in nhds b,
      PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) (of ℂ) (φ w) = 0) :
    Q = 0 := by sorry

lemma New.Variety.ofSection_eq_zero_of_specializes {X : Scheme} {U : X.Opens} {q : Γ(X, U)}
    {x y : Spec (of ℂ) ⟶ X} (hx : LandsIn x U) (hy : LandsIn y U)
    (hxy : x (closedPoint ℂ) ⤳ y (closedPoint ℂ))
    (hq : PointFn.ofSection q (of ℂ) x = 0) : PointFn.ofSection q (of ℂ) y = 0 := by sorry

lemma New.Variety.ofSection_eval₂Hom_eventuallyEq {d : ℕ} {X : Scheme} {R : CommRingCat}
    {W : X.Opens} {s : X ⟶ Spec R} {ρ : R ⟶ Γ(X, W)} {u : R ⟶ of ℂ}
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ} (hW : IsAffineOpen W)
    (hρ : Spec.map ρ = hW.fromSpec ≫ s) (hs : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map u)
    (h_near : ∀ᶠ w : Fin d → ℂ in nhds b, LandsIn (φ w) W) (z : Fin d → Γ(X, W))
    (Q : MvPolynomial (Fin d) R) :
    (fun w : Fin d → ℂ ↦ PointFn.ofSection (eval₂Hom ρ.hom z Q) (of ℂ) (φ w)) =ᶠ[nhds b]
      (fun y : Fin d → ℂ ↦ MvPolynomial.eval y (Q.map u.hom)) ∘
        fun (w : Fin d → ℂ) (i : Fin d) ↦ PointFn.ofSection (z i) (of ℂ) (φ w) := by sorry

lemma New.Variety.eq_zero_of_ofSection_eq_zero {d : ℕ} {X : Scheme} {R : CommRingCat}
    {W : X.Opens} [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [FormallyUnramified (MvPolynomial (Fin d) R) (Away f)] {s : X ⟶ Spec R} {ρ : R ⟶ Γ(X, W)}
    {u : R ⟶ of ℂ} {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ}
    {z : Fin d → Γ(X, W)} (hW : IsAffineOpen W)
    (hz : ∀ Q : MvPolynomial (Fin d) R,
      algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q = eval₂Hom ρ.hom z Q)
    (hρ : Spec.map ρ = hW.fromSpec ≫ s) (hs : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map u)
    (hu : Function.Injective u) (h_imm : IsHolomorphicImmersionAt φ b) (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (h_spec : ∀ᶠ w : Fin d → ℂ in nhds b, φ b (closedPoint ℂ) ⤳ φ w (closedPoint ℂ))
    {Q : MvPolynomial (Fin d) R}
    (hQ : PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) (of ℂ) (φ b) = 0) :
    Q = 0 := by sorry

lemma New.Variety.exists_smooth_open_of_standardSmooth_away {d : ℕ} {X : Scheme}
    {R B V : CommRingCat} [Algebra R B] (s : X ⟶ Spec R) (j : Spec B ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ s = specMap (algebraMap R B)) (g : B)
    (h_smooth : Algebra.IsStandardSmoothOfRelativeDimension d R (Away g)) (β : B ⟶ V)
    (hβ : IsUnit (β.hom g)) :
    ∃ U : X.Opens, LandsIn (Spec.map β ≫ j) U ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by sorry

lemma New.Variety.exists_landsIn_smoothOfRelativeDimension {d : ℕ} {X : Scheme} {R : CommRingCat}
    {w₀ : Fin d → ℂ}
    {emb : R ⟶ of ℂ} {k : Type} {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {V : ValuationSubring ℂ}
    {arc : Spec (of V) ⟶ X} [Field k] {ϑ : V →+* k} [IsLocalHom ϑ] (s : X ⟶ Spec R)
    [LocallyOfFiniteType s] [IsDomain R] [IsIntegrallyClosed R]
    (h_imm : IsHolomorphicImmersionAt φ w₀)
    (h_arc_extends : specMap V.subtype ≫ arc = φ w₀)
    (h_over : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map emb) (h_emb_inj : Function.Injective emb)
    (h_spec : ∀ᶠ w : Fin d → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ))
    (h_tangent : ∀ (M : ModuleCat k) (τ : Spec (of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      let t := specMap ϑ ≫ arc
      sqZeroReduction k (Dual k M) ≫ τ = t →
      τ ≫ s = specMap (algebraMap k (TrivSqZeroExt k (Dual k M))) ≫ t ≫ s →
      (∀ l : M,
        specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ τ =
          specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t →
        l = 0) →
      Module.finrank k M ≤ d) :
    ∃ U : X.Opens, LandsIn arc U ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by sorry

