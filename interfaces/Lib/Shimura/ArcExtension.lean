import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.ThetaGroup
import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.Shimura.Uniformisation.HolomorphicFamilies

namespace New.Variety

section SectionComponents

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {R : Type} [CommRing R]
  [X.Over (Spec ⟨R⟩)]

private lemma _root_.New.LineBundle.H0.isSection_val (r : L.H0 R) : L.IsSection r.val := by sorry

private lemma _root_.New.LineBundle.H0.isRegularOn_val (r : L.H0 R) (i : ι) :
    (r.val i).IsRegularOn (L.opens i) := by sorry

private lemma _root_.New.LineBundle.H0.val_eq_transition_mul (r : L.H0 R) (i j : ι)
    (A : CommRingCat) (t : Spec A ⟶ X) (hi : LandsIn t (L.opens i)) (hj : LandsIn t (L.opens j)) :
    r.val i A t = L.transition i j A t * r.val j A t := by sorry

private lemma _root_.New.LineBundle.H0.val_eq_zero_of_not_landsIn (r : L.H0 R) (i : ι)
    (A : CommRingCat) (t : Spec A ⟶ X) (h_out : ¬LandsIn t (L.opens i)) : r.val i A t = 0 := by sorry

private lemma _root_.New.LineBundle.IsFrame.isUnit_apply {s : ι → PointFn X} (hs : L.IsFrame s)
    (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t (L.opens i)) : IsUnit (s i A t) := by sorry

end SectionComponents

section ComplexComparison

open CategoryTheory AlgebraicGeometry Over ValuativeArc Function IsSchemeTheoreticallyDominant

variable {V ι κ : Type} [FinComplexSpace V]
  {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

lemma isSeparatingFamily_atGeneric_of_surjective [Smooth A.hom] [IsProper A.hom] {Z : Type}
    {s : Z → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
    (hs_surj : Function.Surjective s) :
    IsSeparatingFamily (atGeneric s) := by sorry

lemma _root_.New.HasThetaCoords.holomorphicAt [Finite κ] {Λ : Submodule ℤ V}
    {s : V → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
    {L : LineBundle A.left κ} {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords (ι := κ) (P := V) Λ (atGeneric s) L B χ θ) (hL : L.IsProjEmbedding A.hom)
    (z : V) :
    HolomorphicAt (atGeneric s) z := by sorry

section ThetaEval

variable {L : LineBundle A.left κ} {χ : V → ℂ} {θ : V → κ → ℂ} {Λ : Submodule ℤ V}
  {s : V → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
  {B : ThetaTori.LatticeForm Λ}

private noncomputable def thetaChart (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (z : V) : κ :=
  (h.hasFieldCoords z).exists_ne_zero.choose

private lemma apply_thetaChart_ne_zero (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (z : V) :
    θ z (thetaChart h z) ≠ 0 := by sorry

noncomputable def thetaEval (h : HasThetaCoords Λ (atGeneric s) L B χ θ) : L.H0 O →ₗ[O] V → ℂ :=
  .pi fun z ↦ θ z (thetaChart h z) •
    { toFun r := r.val (thetaChart h z) (CommRingCat.of ℂ) (atGeneric s z)
      map_add' := by simp
      map_smul' := by simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq, Algebra.smul_def] }

lemma thetaEval_eq_iff (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (r : L.H0 O) (g : V → ℂ) :
    thetaEval h r = g ↔ ∀ (i : κ) (z : V),
      θ z i ≠ 0 → r.val i (CommRingCat.of ℂ) (atGeneric s z) = g z / θ z i := by sorry

lemma thetaEval_coordSection (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (i : κ) :
    thetaEval h (coordSection h.isLinearSystem i) = fun z : V ↦ θ z i := by sorry

end ThetaEval

variable [IsAbelianScheme A]
  {L : LineBundle A.left κ} (u : Uniformisation A V) {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ} {θ : V → κ → ℂ} (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)

lemma thetaEval_injective (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ) :
    Function.Injective (thetaEval h) := by sorry

lemma exists_thetaEval_eq_smul_thetaShift
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    (a : V) (Φ : Module.End O ↥(L.H0 O)) (hΦ : IsTranslationLift L (u.expMap a) Φ) :
    ∃ c : ℂ, ∀ r : ↥(L.H0 O), thetaEval h (Φ r) = c • B.thetaShift a (thetaEval h r) := by sorry

lemma exists_theta_evaluation {Λ : Submodule ℤ V}
    {s : V → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
    {B : ThetaTori.LatticeForm Λ} (h : HasThetaCoords Λ (atGeneric s) L B χ θ) :
    ∃ T : L.H0 O →ₗ[O] V → ℂ,

      (∀ (r : L.H0 O) (g : V → ℂ),
        T r = g ↔
          ∀ (i : κ) (z : V), θ z i ≠ 0 → r.val i (CommRingCat.of ℂ) (atGeneric s z) = g z / θ z i) ∧

      (∀ i : κ, T (coordSection h.isLinearSystem i) = fun z : V ↦ θ z i) ∧

      ∀ u : Uniformisation A V, Λ = u.lattice → s = u.expMap →
        Function.Injective T ∧
        ∀ (a : V) (Φ : Module.End O ↥(L.H0 O)),
          IsTranslationLift L (s a) Φ →
          ∃ c : ℂ, ∀ r : ↥(L.H0 O), T (Φ r) = c • B.thetaShift a (T r) := by sorry

include h

lemma lift_commutator_iff_weil_pairing {m : ℕ} {a b : V} {c : O}
    {Φ Ψ : Module.End O ↥((L.pow m).H0 O)}
    (hΦ : IsTranslationLift (L.pow m) (u.expMap a) Φ)
    (hΨ : IsTranslationLift (L.pow m) (u.expMap b) Ψ) :
    (∀ (l : (L.pow m).IsLinearSystem) (i : Fin m → κ),
        Φ (Ψ (coordSection l i)) = c • Ψ (Φ (coordSection l i))) ↔
      algebraMap O ℂ c = (m • B).riemannPhase a b := by sorry

lemma exists_sections_of_translation_stable [Finite κ] [IsPosRiemann B] {n : ℕ}
    (hn : IsUnit (n : O)) {N : Submodule O (L.H0 O)}
    (h_torsion : ∀ a ∈ B.dualLattice, n • a ∈ u.lattice)
    (h_lift : ∀ a ∈ B.dualLattice,
      ∃ Φ : Module.End O ↥(L.H0 O), IsTranslationLift L (u.expMap a) Φ ∧ N ≤ N.comap Φ)
    (hN : ∀ k : κ, coordSection h.isLinearSystem k ∈ N) {f : ι → V → ℂ} [Finite ι]
    (hf : ∀ j : ι, f j ∈ B.thetaSpace χ) (i : ι) (hf_ne : f i ≠ 0) :
    ∃ γ ≠ (0 : CommRingCat.of ℂ), ∃ r : ι → N,

      (∀ (j : ι) (k : κ) (z : V), θ z k ≠ 0 →
        (r j : L.H0 O).val k (CommRingCat.of ℂ) (atGeneric u.expMap z) = γ * f j z / θ z k) ∧

      ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        ∃ a ∈ B.dualLattice, ∃ (j : ι) (k : κ),
          (r j : L.H0 O).val k ⟨K⟩ (t ≫ (translation (u.expMap a)).left) ≠ 0 := by sorry

end ComplexComparison

section ArcExtension

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over Category LineBundle PointFn

variable {V ι κ O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
  {A A' : Over (Spec ⟨O⟩)} [AddObj A']
  {s' : V →+ (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A')} [Finite κ]
  [IsAbelianScheme A] [Finite ι]
  (u : Uniformisation A V) {N : LineBundle A.left ι} {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ} {θ : V → ι → ℂ}
  (h : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ) [IsPosRiemann B]
  (hs' : ∀ l ∈ u.lattice, s' l = 0) {n : ℕ} (hn : IsUnit (n : O))
  (h_tors_lift : ∀ a ∈ B.dualLattice,
    n • a ∈ u.lattice ∧ ∃ Φ : Module.End O ↥(N.H0 O), IsTranslationLift N (u.expMap a) Φ)
  [IsProper A'.hom] {M : LineBundle A'.left κ} (hM : M.IsProjEmbedding A'.hom)

include h hs' hn h_tors_lift hM

omit h hs' hn hM [IsPosRiemann B] [Finite ι] in

private lemma exists_isTranslationLift_top_of_dualLattice :
    ∀ a ∈ B.dualLattice, ∃ Φ : Module.End O ↥(N.H0 O),
      IsTranslationLift N (u.expMap a) Φ ∧
        (⊤ : Submodule O (N.H0 O)) ≤ (⊤ : Submodule O (N.H0 O)).comap Φ := by sorry

omit h hn h_tors_lift hM [IsProper A'.hom] in

private lemma translation_comp_eq_of_nsmul_mem {ν : A'.left ⟶ A'.left}
    (hν_def : (n • 𝟙 A').left = ν) {z₀ : V} (h_mem : n • z₀ ∈ u.lattice) :
    (translation (s' z₀)).left ≫ ν = ν := by sorry

omit h hs' hn h_tors_lift hM [IsProper A'.hom] in

private lemma atGeneric_comp_translation (x z₀ : V) :
    atGeneric s' x ≫ (translation (s' z₀)).left = atGeneric s' (x + z₀) := by sorry

omit h hs' hn h_tors_lift hM [IsProper A'.hom] in

private lemma comp_translation_eq_translation_comp (π : A' ⟶ A) [IsAdditive π]
    (h_lift : ∀ z : V, s' z ≫ π = u.expMap z) (z₀ : V) :
    π.left ≫ (translation (u.expMap z₀)).left = (translation (s' z₀)).left ≫ π.left := by sorry

lemma exists_section_of_hasThetaCoords (π : A' ⟶ A) [IsAdditive π] {f : V → κ → ℂ}
    {ν : A'.left ⟶ A'.left} {m : ℕ} (hm : n ^ 2 = m) (h_lift : ∀ z : V, s' z ≫ π = u.expMap z)
    (hf : HasThetaCoords u.lattice (atGeneric s') M B χ f) (hν_def : (n • 𝟙 A').left = ν)
    (h_cls :
      (((N.pull π.left).pull ν).mul (M.pow m)).picClass =
        ((M.pull ν).mul ((N.pull π.left).pow m)).picClass) :
    ∃ e : A ⟶ A',

      (∀ z : V, u.expMap z ≫ e = s' z) ∧

      (M.pull e.left).picClass = N.picClass ∧

      e ≫ π = 𝟙 A := by sorry

lemma exists_hom_of_hasThetaCoords (hN : N.IsProjEmbedding A.hom)
    (hN_par : N.picClass.ParallelogramLaw) (hM_par : M.picClass.ParallelogramLaw) {μ : ℕ}
    {θ' : V → κ → ℂ} (h' : HasThetaCoords u.lattice (atGeneric s') M (μ • B) (χ ^ μ) θ') :
    ∃ ψ : A ⟶ A',
      IsAdditive ψ ∧

      (∀ z : V, u.expMap z ≫ ψ = s' z) ∧

      M.picClass.pull ψ.left = μ • N.picClass := by sorry

end ArcExtension

end New.Variety
