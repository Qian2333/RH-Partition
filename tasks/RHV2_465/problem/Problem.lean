import Lib.Shimura.HeckeTower.Model
import Lib.Shimura.Uniformisation.TorusModel

open CategoryTheory NumberField Matrix FourierTransform LinearMap BilinForm Complex OrzechProperty
  Submodule ContinuousLinearMap Circle RingOfIntegers Finset

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (AlgebraicGeometry.Spec ⟨ℂ⟩)} (e : x.FullLevelStructure)

lemma exists_fourierChar_riemannForm_eq_ψf_xiForm {V : Type} [FinComplexSpace V]
    {m : Matrix D.Index D.Index (𝔸f E)} (u : Uniformisation x.groupScheme V)
    (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_ev : ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)))
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → D.dualTorsion → ℂ}
    (h_theta : HasThetaCoords u.lattice (atGeneric u.expMap) x.lineBundle B χ θ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ y z : D.Index → E,
      𝐞 (LinearMap.BilinForm.congr Q.toLinearEquiv.symm B.riemannForm (toRealVectors y)
          (toRealVectors z)) =
        ψf E (xiForm D.ξ ((finAdeleIncl ℚ E ε • mᴴ * m) *ᵥ frameCoords 1 y) (frameCoords 1 z)) := by sorry

lemma exists_map_eq_and_eq_polarisationForm_of_fourierChar_eq
    (R : LinearMap.BilinForm ℝ (RealVectors E D.Index)) (M : Matrix D.Index D.Index (𝔸f E))
    (h_weil : ∀ y z : D.Index → E,
      𝐞 (R (toRealVectors y) (toRealVectors z)) =
        ψf E (xiForm D.ξ (M *ᵥ frameCoords 1 y) (frameCoords 1 z))) :
    ∃ β : D.Index → D.Index → E, (of β).map (↑) = M ∧ R = polarisationForm D (of β) := by sorry

lemma exists_torusModel_of_isPeriodMap
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val) {V : Type} [FinComplexSpace V]
    {ℓ : Matrix D.Index D.Index ℂ} {m : Matrix D.Index D.Index (𝔸f E)}
    (u : Uniformisation x.groupScheme V) (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_per : IsPeriodMap ℓ Q)
    (h_smul : ∀ (c : 𝓞 E) (w : RealVectors E D.Index),
      u.expMap (Q (cmEmbedding c.val • w)) = c • u.expMap (Q w))
    (h_ev : ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)))
    (h_lat : ∀ z ∈ u.lattice, ∃ y : D.Index → E, Q (toRealVectors y) = z) :
    ∃ g : GL D.Index (𝔸f E), ∃ᵉ (Y : ThetaTori.PeriodMap D g ℓ V) (M : x.TorusModel Y),
      M.fullStructure.torsionPoint = e.torsionPoint := by sorry

lemma lattice_subset_range_of_expMap_eq_torsionPoint {V : Type} [FinComplexSpace V]
    (u : Uniformisation x.groupScheme V) (P : RealVectors E D.Index →ₗ[ℝ] V)
    (hP : ∀ y : D.Index → E,
      2 • y ∈ (frameTorsionClass 1).ker →
      u.expMap (P (toRealVectors y)) = e.torsionPoint (frameTorsionClass 1 y)) :
    ∀ z ∈ u.lattice, ∃ y : D.Index → E, P (toRealVectors y) = z := by sorry

lemma exists_expMap_apply_cmEmbedding_eq_smul
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (d : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℝ (InfinitePlace E → ℂ))
    (hd : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 E), d i = cmEmbedding (basis E i).val) :
    ∃ G : (InfinitePlace E → ℂ) →ₗ[ℝ]
        (Fin (abelianDim E D.Index) → ℂ) →L[ℂ] Fin (abelianDim E D.Index) → ℂ,
      ∀ (c : 𝓞 E) (z : Fin (abelianDim E D.Index) → ℂ),
        u.expMap (G (cmEmbedding c) z) = c • u.expMap z := by sorry

lemma exists_matrix_torsionPoint_eq_expMap {V : Type} [FinComplexSpace V]
    (u : Uniformisation x.groupScheme V) (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_half : ∀ y : D.Index → E, 2 • y ∈ (frameTorsionClass 1).ker →
      u.expMap (Q (toRealVectors y)) = e.torsionPoint (frameTorsionClass 1 y))
    (h_smul : ∀ (c : 𝓞 E) (w : RealVectors E D.Index),
      u.expMap (Q (cmEmbedding c.val • w)) = c • u.expMap (Q w)) :
    ∃ m : Matrix D.Index D.Index (𝔸f E), ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)) := by sorry

lemma expMap_apply_toRealVectors_eq_torsionPoint_of_two_smul_mem_ker
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (G : (InfinitePlace E → ℂ) →ₗ[ℝ]
      (Fin (abelianDim E D.Index) → ℂ) →L[ℂ] Fin (abelianDim E D.Index) → ℂ)
    (hG : ∀ (c : 𝓞 E) (z : Fin (abelianDim E D.Index) → ℂ),
      u.expMap (G (cmEmbedding c) z) = c • u.expMap z)
    (l : D.Index → Fin (abelianDim E D.Index) → ℂ)
    (hl : ∀ j : D.Index,
      u.expMap (l j) = e.torsionPoint (frameTorsionClass 1 (Pi.single j 2⁻¹)))
    (y : D.Index → E) (hy : 2 • y ∈ (frameTorsionClass 1).ker) :
    u.expMap ((∑ j : D.Index, (coeLM ℝ).flip (2 • l j) ∘ₗ G ∘ₗ .proj j :
        RealVectors E D.Index →ₗ[ℝ] Fin (abelianDim E D.Index) → ℂ) (toRealVectors y)) =
      e.torsionPoint (frameTorsionClass 1 y) := by sorry

lemma bijective_of_lattice_subset_range
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (P : RealVectors E D.Index →ₗ[ℝ] Fin (abelianDim E D.Index) → ℂ)
    (h_lat : ∀ z ∈ u.lattice, ∃ y : D.Index → E, P (toRealVectors y) = z) :
    Function.Bijective P := by sorry

lemma isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val)
    {V : Type} [FinComplexSpace V] (G : (InfinitePlace E → ℂ) →ₗ[ℝ] V →L[ℂ] V)
    (Q : RealVectors E D.Index ≃L[ℝ] V)
    (hQ : ∀ (c : InfinitePlace E → ℂ) (w : RealVectors E D.Index), Q (c • w) = G c (Q w))
    (Y : RealVectors E D.Index) (hGY : ∀ c : InfinitePlace E → ℂ, G c (Q Y) = c v₀ • Q Y)
    (hβ : (Φ v₀ D.β.val).im ≠ 0) (η : D.Index → ℂ)
    (h_rank : ∀ w : RealVectors E D.Index,
      G (cmEmbedding (star D.β)) (Q w) - x.baseHom D.β • Q w = (η ⬝ᵥ (w · v₀)) • Q Y) :
    IsPeriodMap (vecMulVec (Y · v₀) ((Complex.I / (Φ v₀ D.β.val).im : ℂ) • η) - 1) Q := by sorry

lemma exists_torusModel
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val) :
    ∃ (g : GL D.Index (𝔸f E)) (ℓ : Matrix D.Index D.Index ℂ) (d : ℕ),
      ∃ᵉ (Y : ThetaTori.PeriodMap D g ℓ (Fin d → ℂ)) (m : x.TorusModel Y),
      m.fullStructure.torsionPoint = e.torsionPoint ∧ IsReflection ℓ := by sorry

end New.Variety
