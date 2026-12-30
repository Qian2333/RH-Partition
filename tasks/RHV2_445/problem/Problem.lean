import Lib.Cohomology.SmoothBaseChange

namespace New.Variety.ellAdicCohom

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

def frobEnd : U ⟶ U where
  app B := ↾fun x ↦ U.map (ofHom (frobPow (hU_char B x) j)) x
  naturality := by
    intros
    ext
    dsimp
    simp_rw [← U.map_comp_apply]
    congr 3
    aesop

lemma frobEnd_app (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) (B : CommRingCat)
    (x : U B) :
    (frobEnd hU_char j).app B x = U.map (ofHom (frobPow (hU_char B x) j)) x := by sorry

lemma ellAdicPull_frobEnd (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) :
    ellAdicPull n (freeAb.map (mapOnTests (frobEnd hU_char j))) = 1 := by sorry

include hR hℓ hp

lemma congruence_relation [IsProper W.hom] {g : Γ} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I]
    (u : I → (W ⟶ Y)) (e : I → ℕ) (m : I → ℤ)
    (h_cong : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (fun i : I ↦ e i * f) u)
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) :
    ∑ i : I,
      m i • (ellAdicCohom R Ω n).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by sorry

lemma galoisAction_eq_one_of_inertia {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    galoisAction R Ω Γ Y n g = 1 := by sorry

end New.Variety.ellAdicCohom
