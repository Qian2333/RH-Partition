import Lib.PadicComparison.Crystalline.ComparisonMap
import Lib.PadicComparison.HodgeTate.PeriodMap

section DenseRelation

open CategoryTheory AlgebraicGeometry Ideal CommRingCat Finset Quotient Spec ULift Fact Pi

lemma New.Variety.exists_factor_forall_dvd {T V J : Type*} [CommRing T] [CommRing V] [IsDomain V]
    [ValuationRing V] [Fintype J] (φ : T →+* V) {α : Ideal T} {𝔮 : J → Ideal T}
    (h𝔮 : ∏ l : J, 𝔮 l ≤ α) {x : V} (hx_ne : x ≠ 0) (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (Fintype.card J + 1) ∣ φ r) :
    ∃ l : J, ∀ r ∈ 𝔮 l, x ∣ φ r := by sorry

lemma New.Variety.exists_primes_over_prod_le {T : Type} [CommRing T] [IsNoetherianRing T]
    (α : Ideal T) :
    ∃ (J : Type) (_ : Fintype J) (𝔮 : J → Ideal T),
      (∀ l : J, (𝔮 l).IsPrime) ∧ (∀ l : J, α ≤ 𝔮 l) ∧ ∏ l : J, 𝔮 l ≤ α := by sorry

lemma New.Variety.cancels_quotient_of_congruenceRelation {p : ℕ} [ThePrime p] {R : CommRingCat.{0}}
    {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u) {T : CommRingCat.{0}}
    (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime] (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔭)
    (hp : (p : T ⧸ 𝔭) = 0) :
    Cancels n fun i : I ↦
      Spec.map (ofHom ((frobPow hp (a i)).comp (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by sorry

lemma New.Variety.cancels_frobPow_comp_of_spec_map_comp_eq {p : ℕ} [ThePrime p]
    {R : CommRingCat.{0}} {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u)
    {T S : CommRingCat.{0}} (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔮) (hp𝔮 : (p : T ⧸ 𝔮) = 0) (β : T ⟶ S)
    {x : Spec S ⟶ W.left} (hβ : Spec.map β ≫ t = x) {D : Type} [CommRing D] (hpD : (p : D) = 0)
    (ρ : S →+* D) (h_ρβ_eq_zero : ∀ r ∈ 𝔮, ρ.comp β.hom r = 0) :
    Cancels n fun i : I ↦ Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x ≫ (u i).left := by sorry

lemma New.Variety.exists_cancels_frobPow_locally {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [Algebra R OC] {W Y : Over (Spec ⟨R⟩)} {I : Type*} [Fintype I] (n : I → ℤ) (a : I → ℕ)
    (u : I → (W ⟶ Y)) [IsNoetherianRing R] [IsProper Y.hom] [IsProper W.hom] (𝔴 : Ideal R)
    (hp : ↑p ∈ 𝔴) (h_cong : CongruenceRelation n 𝔴 p a u) :
    ∃ M : ℕ, ∀ (z : OC) (j : ℕ), (p : OC) ∣ z ^ j →
      (∀ r ∈ 𝔴, z ^ (M + 1) ∣ algebraMap R OC r) →
      ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
        (m : Ideal ((PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c)), IsMaximal m → ∃ b ∉ m,
        ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
          (ρ : (PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c →+* D),
          IsUnit (ρ b) → ρ (c.structureMap z) = 0 →
        Cancels n fun i : I ↦
          Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x.down.left ≫ (u i).left := by sorry

end DenseRelation

namespace New.Variety

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Period Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

lemma exists_tensor_twist {C : Type*} {A S : Type} [Category C] [CommRing A] [CommRing S]
    [Algebra A S] {ψ : C ⥤ C} {Θ : C ⥤ CommAlg A} {τ : A →+* A} (σ : S →+* S)
    (hσ : ∀ a : A, σ (algebraMap A S a) = algebraMap A S (τ a))
    (s : ψ ⋙ Θ ⋙ forget₂ (CommAlg A) CommRingCat ⟶ Θ ⋙ forget₂ (CommAlg A) CommRingCat)
    (hs : ∀ (c : C) (a : A),
      s.app c (algebraMap A (Θ.obj (ψ.obj c)) a) = algebraMap A (Θ.obj c) (τ a)) :
    ∃ t :
          ψ ⋙ (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat ⟶
            (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat,
      ∀ (c : C) (a : S) (x : Θ.obj (ψ.obj c)),
      t.app c (a ⊗ₜ x) = σ a ⊗ₜ show Θ.obj c from s.app c x := by sorry

lemma finite_of_forall_pow_eq {k : Type*} [CommRing k] [IsDomain k] {q : ℕ} (hq : 1 < q)
    (h_pow_eq : ∀ z : k, z ^ q = z) :
    Finite k := by sorry

lemma exists_period_twist {p : ℕ} [ThePrime p] [hP : CrysPeriodAlgebra] (a : ℕ) (σ : Gp p)
    (h_smul : ∀ z : Ainf,
      ((.ofAdd a, σ) : FrobGal) • hP.algebraMap z = hP.algebraMap (((.ofAdd a, σ) : FrobGal) • z)) :
    ∃ τ :
          PadicTest.twist σ ⋙ (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat ⟶
            (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat,
      (∀ {c : PadicTest} {b b' : Amax} {w w' : WittVector p c.TiltRing},
        toRingHom FrobGal Amax (.ofAdd a, σ) b = b' →
        WittVector.map (iterateFrobenius c.TiltRing p a) w = w' →
        τ.app c (AdicCompletion.of _ _ (b ⊗ₜ w)) = .of _ _ (b' ⊗ₜ w')) ∧
      ∀ (c : PadicTest) (y : c.ProdRing),
        pdQuotientMap (τ.app c).hom (testToPdReduction.app ((PadicTest.twist σ).obj c) y) =
          testToPdReduction.app c y ^ p ^ a := by sorry

private lemma exists_dvd_pow_and_pow_dvd {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [IsNoetherianRing R] (σ : R →+* OC) (𝔭 : Ideal R)
    (h𝔭 : 𝔭 ≤ (IsLocalRing.maximalIdeal OC).comap σ) (M : ℕ) :
    ∃ (x : OC) (N : ℕ), (p : OC) ∣ x ^ N ∧ ∀ r ∈ 𝔭, x ^ (M + 1) ∣ σ r := by sorry

private lemma pow_pow_eq_of_isWeilPair {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    {e : Ω →+* PadicAlgCl p} (hR : ∀ r : R, algebraMap R Ω r ∈ (intQpBar p).comap e)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (hj : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) {𝔭 : Ideal R}
    (h𝔭 : ∀ r : R, r ∈ 𝔭 ↔ ‖e (algebraMap R Ω r)‖ < 1) {s : Γ} {f : ℕ}
    (hs : IsWeilPair (toGp s) f) (z : R ⧸ 𝔭) :
    z ^ p ^ f = z := by sorry

private noncomputable def teichReduction {p : ℕ} [ThePrime p] {R k : Type} [CommRing R]
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) :
    R →+* WittVector p k ⧸ pdIdeal (WittVector p k) :=
  (constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨pdQuotientMk _, by simp [IsCompleteTorsionFree.p_mem_pdIdeal,
      isReductionMod_constantCoeff_and_isCompleteTorsionFree k]⟩).comp πk

private noncomputable abbrev periodCoeff {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] :
    AbFunctor PadicTest := moduleCoeff (asModules (tilt ⋙ periodAlg Amax) ⋙ tensorWith Bmax Bmax)

private noncomputable abbrev crysClasses (p : ℕ) [ThePrime p] {R : CommRingCat} {k : Type}
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) {Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) (n : ℕ) : Type 2 :=
  H (freeAb.obj (pdReduction (teichReduction (p := p) πk) ⋙ V.toFunctor))
    (moduleCoeff (asModules (ObjectProperty.ι fun A : CommAlg (WittVector p k) ↦
      IsCompleteTorsionFree A))) n

private noncomputable def frobPowHom {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] {R : CommRingCat}
    [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :
    pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶
      CrysTest.restrictScalars (WittVector p k) ⋙ pdReduction (teichReduction (p := p) πk) where
  app B := CommAlg.homOfRingHom (frobPow B.p_eq_zero_mod_pdIdeal a) fun z ↦ by

    have hz : pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z) ^ p ^ a := by
      rw [← map_pow, ← map_pow, ← hr, map_pow πk, ha (πk z)]
    exact ((congrArg (pdQuotientMap _) hz).trans (map_pow ..)).symm
  naturality _ _ _ := by
    ext
    exact (map_pow ..).symm

private lemma bijective_frobPowHom_zero_app {p : ℕ} [ThePrime p] [CrysPeriodAlgebra]
    {R : CommRingCat} [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (B : CrysTest Amax) :
    Bijective ((frobPowHom πk hr 0 pow_one).app B) := by sorry

private lemma toRingHom_algebraMap_witt_eq {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] (πk : R →+* k) (hπk : Surjective πk) (ℓ : k →+* Amax ⧸ pdIdeal Amax)
    (hℓ : ∀ z : R, ℓ (πk z) = integersToPdQuotient (algebraMap R OC z))
    [Algebra (WittVector p k) Amax]
    (h_lift : ∀ w : WittVector p k,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax w) = ℓ (w.coeff 0))
    (h_lift_unique : ∀ g' : WittVector p k →+* Amax,
      (∀ w : WittVector p k, pdQuotientMk Amax (g' w) = ℓ (w.coeff 0)) →
        g' = algebraMap (WittVector p k) Amax)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (w : WittVector p k) :
    toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
      algebraMap (WittVector p k) Amax w := by sorry

private lemma map_J_tensorAction_eq_pull {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_witt_fixed : ∀ a : ℕ, (∀ z : k, z ^ p ^ a = z) → ∀ (s : Γ) (w : WittVector p k),
      toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
        algebraMap (WittVector p k) Amax w)
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {Y : Over (Spec R)} (V : Subfunctor (algPointsOf R R Y)) (n : ℕ)
    {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (hC : ∀ z : crysClasses p πk V n, H.map (periodCoeff (p := p))
        (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n (J Y (C z)) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller 0 pow_one))) n z)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n) :
    H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
        (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
          (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z := by sorry

private lemma sum_linearFrob_apply_eq_zero {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {W Y : Over (Spec R)} [IsProper W.hom] [IsCharted W Ω] (V : Subfunctor (algPointsOf R R Y))
    (n : ℕ) {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (h_zar : HasZariskiDescent PadicTest.ringFunctor (periodCoeff (p := p)))
    (hV_dense : IsCohomDense (periodCoeff (p := p)) (V.whisker (algFunctor ⋙ restrictAlg R OC)))
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (h_crys : IsCrystalline (ellAdicCohom.galoisAction R Ω Γ Y n))
    (h_fixed : ∀ {𝓕 : Filter Γ} (z : crysClasses p πk V n),
      C z ∈ fixedPeriods (ellAdicCohom.galoisAction R Ω Γ Y n) Bmax 𝓕)
    (h_action : ∀ (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n),
      H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
          (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
            (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
        crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z)
    (h_pow : ∀ {s : Γ} {f : ℕ}, IsWeilPair (toGp s) f → ∀ z : k, z ^ p ^ f = z)
    {ι : Type} [Fintype ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ) (γ : ι → Γ) (m : ι → ℤ)
    (hW : ∀ i : ι, IsWeilPair (toGp (γ i)) (a i)) (x₀ : OC) (hx_zero : integersToPdQuotient x₀ = 0)
    (h_rel_loc : ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
      (𝔪 : Ideal ((algFunctor ⋙ restrictAlg R OC).obj c)), 𝔪.IsMaximal →
      ∃ b ∉ 𝔪, ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
        (ρ : (algFunctor ⋙ restrictAlg R OC).obj c →+* D),
        IsUnit (ρ b) → ρ (c.structureMap x₀) = 0 →
          Cancels m fun i : ι ↦ Spec.map (CommRingCat.ofHom ((frobPow hpD (a i)).comp ρ)) ≫
            x.down.left ≫ (u i).left)
    (z : crysClasses p πk V n) :
    (∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob (ellAdicCohom.galoisAction R Ω Γ Y n) (γ i) (a i)) (C z) = 0 := by sorry

lemma ellAdicCohom.isCrystalline_and_linearFrob_rel {p : ℕ} [ThePrime p] {R : CommRingCat}
    (K : Type) [Field K] [Algebra R Ω] [Algebra K Ω] [Algebra R K] [IsScalarTower R K Ω]
    {A : ClosurePlace} [I : GaloisRep.PadicPlaceEmbedding K A p]
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {W Y : Over (Spec R)} [IsNoetherianRing R]
    [hY_charted : IsCharted Y R] [IsCharted Y Ω] [IsProper Y.hom] (n : ℕ) [IsProper W.hom]
    [IsCharted W Ω] {ι : Type} [Fintype.{0} ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ)
    (γ : ι → decompGroup Gal(Ω/K) A) (m : ι → ℤ)
    (h_cong : CongruenceRelation m {r : R | A.valuation (algebraMap R Ω r) < 1} p a u)
    (hW : ∀ i : ι, IsWeilPair (I.toGp (γ i)) (a i)) :
    let ρ : Representation ℚ_[p] (decompGroup Gal(Ω/K) A) ((ellAdicCohom R Ω n).obj (.op Y)) :=
      galoisAction R Ω (decompGroup Gal(Ω/K) A) Y n

    IsCrystalline ρ ∧

    ∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob ρ (γ i) (a i) = 0 := by sorry

end New.Variety
