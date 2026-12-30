import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.ArcExtension
import Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.BallModel
import Lib.Shimura.Uniformisation.LieExponential

namespace New

open CategoryTheory Complex LinearMap Submodule NumberField LineBundle Variety ThetaTori Set
  AlgebraicGeometry Polynomial AddChar IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] (y : ThetaObject X (Spec ⟨O⟩))
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  (Y : PeriodMap D g ℓ V)

structure ThetaObject.TorusModel where

  baseHom_eq (c : 𝓞 E) : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val

  uniformisation : Uniformisation y.groupScheme V

  χ : V → ℂ

  θ : V → D.dualTorsion → ℂ

  hasThetaCoords :
      HasThetaCoords uniformisation.lattice (atGeneric uniformisation.expMap) y.lineBundle
        Y.automorphyForm χ θ

  equivariant (c : 𝓞 E) (w : RealVectors E D.Index) :
      uniformisation.expMap (Y.realEquiv (cmEmbedding c.val • w)) = c • uniformisation.expMap
        (Y.realEquiv w)

  level_eq (l : D.levelTorsion) : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)

  lattice_eq : uniformisation.lattice = Y.periodLattice

lemma ThetaTori.PeriodMap.multiplier_eq_of_pullback {A : Over (Spec (CommRingCat.of ℂ))} {W : Type}
    {N M : LineBundle A.left D.dualTorsion} {χ χ' : W → ℂ} {θ θ' : W → D.dualTorsion → ℂ}
    [IsAbelianScheme A] [FinComplexSpace W] (hN : IsProjEmbedding N A.hom)
    {e : V →+ ComplexPoint A} (h_sep : IsSeparatingFamily (atGeneric e))
    (hY : HasThetaCoords Y.periodLattice (atGeneric e) N Y.automorphyForm Y.multiplier
      (flip Y.thetaCoord))
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0)
    {u : Uniformisation A W} {B' : LatticeForm u.lattice}
    (hu : HasThetaCoords u.lattice (atGeneric u.expMap) N B' χ' θ')
    {F : V →L[ℂ] W} (hF : ∀ z : V, u.expMap (F z) = e z)
    (h_riem : RealComplexForm.riemannForm (B'.pullForm F) = Y.automorphyForm.riemannForm)
    (hM : HasThetaCoords (ι := D.dualTorsion) u.lattice (atGeneric u.expMap) M B' χ θ)
    (hχ : ∀ l ∈ Y.periodLattice, χ (F l) = Y.multiplier l) (l : W) (hl : l ∈ u.lattice) :
    χ l = χ' l := by sorry

lemma ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily
    {A : Over (Spec (CommRingCat.of ℂ))}
    {N : LineBundle A.left D.dualTorsion} [IsAbelianScheme A] (d : ℕ)
    (h_smooth : SmoothOfRelativeDimension d A.hom) (hN : IsProjEmbedding N A.hom)
    (h_par : N.picClass.ParallelogramLaw)
    (e : V →+ ComplexPoint A) (h_sep : IsSeparatingFamily (atGeneric e))
    (h_lifts : ∀ z : V, N.IsHomogeneousCoords (e z).left fun i : D.dualTorsion ↦ Y.thetaCoord i z)
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0) :
    ∃ u : Uniformisation A V,
      HasThetaCoords u.lattice (atGeneric u.expMap) N Y.automorphyForm Y.multiplier
        (flip Y.thetaCoord) ∧
      u.expMap = e ∧
      u.lattice = Y.periodLattice ∧
      d = abelianDim E D.Index := by sorry

end New

namespace New.ThetaObject.TorusModel

open CategoryTheory Complex LinearMap Submodule NumberField LineBundle Variety ThetaTori Set
  AlgebraicGeometry Polynomial AddChar IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec ⟨O⟩)}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  {Y : PeriodMap D g ℓ V} (m : y.TorusModel Y)

noncomputable def π (w : RealVectors E D.Index) :
    MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme :=
  m.uniformisation.expMap (Y.realEquiv w)

lemma exists_unit_on_roots_of_unity (φ : O →+* ℂ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ t : 𝔸f E, ∃ c : O,
      algebraMap O ℂ c = ψf E t ∧ φ c = ψf E (t * finAdeleIncl ℚ E ε) := by sorry

lemma expMap_periodPoint_eq_iff (a b : D.Index → E) :
    m.uniformisation.expMap (Y.periodPoint a) = m.uniformisation.expMap (Y.periodPoint b) ↔
      Variety.frameTorsionClass g a = Variety.frameTorsionClass g b := by sorry

noncomputable def fullStructure : y.FullLevelStructure where
  torsionPoint :=
    { toFun x := m.uniformisation.expMap (Y.periodPoint (ratLift g x))
      map_add' := by simp [m.expMap_periodPoint_eq_iff, ← map_add, map_add (frameTorsionClass g)]
      map_smul' := by simp [← equivariant, ← toRealVectors_smul, m.expMap_periodPoint_eq_iff] }
  injective _ := by simp [m.expMap_periodPoint_eq_iff]
  levelPoints_eq := m.level_eq
  weil_pairing ι := by

    obtain ⟨a, ha⟩ := Y.isFrameFor
    obtain ⟨ε, hε⟩ := exists_unit_on_roots_of_unity (E := E) ι
    refine ⟨a * ε, fun k s t hs ht ↦ ?_⟩
    obtain ⟨c, hc, hιc⟩ := hε (finAdeleIncl ℚ E a * (k * xiForm D.ξ s t))
    refine ⟨c, by simpa [mul_right_comm] using hιc, fun Φ Ψ hΦ hΨ ↦
      (lift_commutator_iff_weil_pairing _ m.hasThetaCoords hΦ hΨ).2 ?_⟩

    set s' := ratLift g (torsionClass s) with hs'
    set t' := ratLift g (torsionClass t) with ht'
    have h_repr :
        ψf E (finAdeleIncl ℚ E a * xiForm D.ξ (frameCoords g s') (frameCoords g (k • t'))) =
          Real.fourierChar (polarisationForm D Y.formMatrix (toRealVectors s')
            (toRealVectors (k • t'))) :=
      (fourierChar_polarisationForm ha s' (k • t')).symm

    have h_form (ξ : E) (v : D.Index → E) (w : D.Index → 𝔸f E) :
        xiForm ξ (frameCoords g v) (k • w) =
          k * xiForm ξ s t + xiForm ξ (k • s) (w - t) + xiForm ξ (frameCoords g v - s) (k • w) := by
      simp [star_trivial, xiForm, -nsmul_eq_mul]
      grind
    simpa [hc, hs, ht, hs', ht', h_form, mul_add, map_add_eq_mul, (ψf_unit_mul_eq_one_iff _).2,
      (D.mem_dualTorsion _).1, Y.riemannForm_eq, -nsmul_eq_mul, ← frameTorsionClass_apply,
      Circle.ext_iff] using h_repr

private lemma fullStructure_torsionPoint_apply (s : AdelicTorsion E D.Index) :
    m.fullStructure.torsionPoint s = m.uniformisation.expMap (Y.periodPoint (ratLift g s)) := by sorry

lemma torsionPoint_frameTorsionClass (z : D.Index → E) :
    m.fullStructure.torsionPoint (Variety.frameTorsionClass g z) =
      m.uniformisation.expMap (Y.periodPoint z) := by sorry

lemma card_nsmul_mem_of_mem_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice),
      Nat.card D.dualTorsion • b ∈ m.uniformisation.lattice := by sorry

lemma exists_isTranslationLift_of_mem_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice), ∃ Φ :
      Module.End O ↥(y.lineBundle.H0 O),
      IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
      span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule := by sorry

lemma exists_isTranslationLift_of_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice),
      Nat.card D.dualTorsion • b ∈ m.uniformisation.lattice ∧
      ∃ Φ : Module.End O ↥(y.lineBundle.H0 O),
        IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
        span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule := by sorry

lemma multiplier_eq_canonicalMultiplier (l : V) (hl : l ∈ m.uniformisation.lattice) :
    m.χ l = canonicalMultiplier Y.automorphyForm (Y.intAction D.β) l := by sorry

end New.ThetaObject.TorusModel

namespace New.ThetaObject.TorusModel

open CategoryTheory AlgebraicGeometry NumberField Matrix Category LineBundle ThetaTori Variety
  LinearMap Function

variable {E : Type} [Field E] [CMBase E]
  {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {D : PEL E} {g g' : GL D.Index (𝔸f E)} {ℓ ℓ' : Matrix D.Index D.Index ℂ} {Z : Scheme}
  {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O]
  {x x' : ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}

lemma torsionPoint_comp (m : x.TorusModel Y) (m' : x'.TorusModel Y') {z : GL D.Index E}
    {ψ : x.groupScheme ⟶ x'.groupScheme}
    (h_periods : ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z.val w))
    (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass ((g'⁻¹ * toFinGL z * g).val *ᵥ y)) := by sorry

lemma exists_matrix_of_hom (m : x.TorusModel Y) (m' : x'.TorusModel Y')
    (ψ : x.groupScheme ⟶ x'.groupScheme) [hψ : IsLinear ψ] {μ : ℕ} (hμ : μ ≠ 0)
    (hψ_cls : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass) :
    ∃ z : GL D.Index E,

      (∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w)) ∧

      (∀ y w : RealVectors E D.Index,
        μ * polarisationForm D Y.formMatrix y w = polarisationForm D (z.valᴴ * Y'.formMatrix * z) y
          w) ∧

      ratConj z ℓ = ℓ' := by sorry

lemma baseHom_eq_baseHom (m : x.TorusModel Y) (m' : x'.TorusModel Y') :
    x'.baseHom = x.baseHom := by sorry

structure IsIsogenyOfMatrix (m : x.TorusModel Y) (m' : x'.TorusModel Y') (z : GL D.Index E)
    (k : GL D.Index (𝔸f E)) (μ : ℕ) (ψ : x.groupScheme ⟶ x'.groupScheme) : Prop where

  isIsogeny : IsIsogeny ψ

  isLinear : IsLinear ψ

  pull_picClass : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass

  torsionPoint_comp (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))

  π_comp (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w)

lemma exists_isIsogenyOfMatrix (z : GL D.Index E) (hz : ratConj z ℓ = ℓ')
    (m : x.TorusModel Y) (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ}
    (hk : g'⁻¹ * toFinGL z * g = k) (hk_int : ∀ i j : D.Index, k i j ∈ Ô E)
    (hμ : IsScalarFrame k⁻¹ μ) :
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme, IsIsogenyOfMatrix m m' z k μ ψ := by sorry

lemma exists_isogeny (z : GL D.Index E) (hz : ratConj z ℓ = ℓ') (m : x.TorusModel Y)
    (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ} (hk : g'⁻¹ * toFinGL z * g = k)
    (hk_int : ∀ i j : D.Index, k i j ∈ Ô E) (hμ : IsScalarFrame k⁻¹ μ) :
    x'.baseHom = x.baseHom ∧
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme,
      IsIsogeny ψ ∧ IsLinear ψ ∧

      x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass ∧

      (∀ y : D.Index → 𝔸f E,
        m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))) ∧

      ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w) := by sorry

end New.ThetaObject.TorusModel
