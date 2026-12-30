import Lib.General.Algebra.MultivariatePolynomials
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.General.Geometry.ProjectiveSpace
import Lib.PadicComparison.Descent.TestCategory

section NoetherNormalization

open Fin MvPolynomial Finset Function Finite IsScalarTower FaithfulSMul Algebra Ideal RingHom

namespace New.Variety.CutsOutLocus

variable {k L ι A B C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  {u : A} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {g : ι → B} {v : ι → A} {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
  {F : MvPolynomial ι k} (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

variable (k g v) in

def IsHomogeneousSolution : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : MvPolynomial ι k⦄, F.IsHomogeneous n → F.aeval g = 0 → F.aeval v = 0

noncomputable abbrev evalForms (v : ι → A) (j : Fin (d + 1)) : A := ((Λ j).val.aeval v : A)

@[grind =>]
lemma aeval_smul_of_isHomogeneous {n : ℕ} (hF : F.IsHomogeneous n) :
    aeval (u • v) F = u ^ n * aeval v F := by sorry

lemma IsHomogeneousSolution.of_ker {D : Type} [CommRing D] [Algebra k D] (χ : A →ₐ[k] D)
    (h_ker : ∀ r : A, φ r = 0 → χ r = 0) (h_sol : IsHomogeneousSolution k g (φ ∘ v)) :
    IsHomogeneousSolution k g (χ ∘ v) := by sorry

lemma IsHomogeneousSolution.map : IsHomogeneousSolution k g v → IsHomogeneousSolution k g (φ ∘ v) := by sorry

lemma IsHomogeneousSolution.smul (u : C) (h : IsHomogeneousSolution k g v) :
    IsHomogeneousSolution k g (u • φ ∘ v) := by sorry

@[simp]
lemma evalForms_map (v : ι → A) : evalForms Λ (φ ∘ v) = φ ∘ evalForms Λ v := by sorry

@[simp]
lemma evalForms_smul : evalForms Λ (u • v) = u • evalForms Λ v := by sorry

lemma IsHomogeneousSolution.aeval_eq_zero_of_transcendental [Algebra B L] [IsScalarTower k B L]
    {t : L} (ht : Transcendental B t) (h_sol : IsHomogeneousSolution k g v)
    (h_zero : aeval (t • algebraMap B L ∘ g) F = 0) :
    aeval v F = 0 := by sorry

lemma IsHomogeneousSolution.refl : IsHomogeneousSolution k v v := by sorry

lemma isIntegralElem_of_valuationSubring {f : A →+* L} {x : L}
    (h : ∀ V : ValuationSubring L, (∀ a : A, f a ∈ V) → x ∈ V) :
    f.IsIntegralElem x := by sorry

def IsNoetherNormalization (g : ι → L) : Prop :=

  IsHomogeneousSolution k (evalForms Λ g) (X (R := k)) ∧

  ∀ {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K)
      (p : Fin (d + 1) → R) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = φ ∘ p → ∀ i : ι,
    φ.IsIntegralElem (v i)

lemma exists_algHom_comp_eq_of_integral [IsAlgClosed L] (hφ_int : φ.IsIntegral)
    (h_ker : ker φ ≤ ker ψ) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ := by sorry

variable {Λ} {g : ι → L}

open IsIntegralClosure FiniteGaloisIntermediateField in

lemma exists_galois_hull [Finite ι]
    [IsDomain A] [IsNoetherianRing A] [CharZero A] [IsIntegrallyClosed A]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] (hg : ∀ i : ι, IsIntegral A (g i)) :
    ∃ᵉ (B : CommAlgCat.{0} A) (_ : Fintype Gal(B/A)) (j : B →ₐ[A] L) (x : ι → B),
      Algebra.IsInvariant A B Gal(B/A) ∧ (algebraMap A B).Finite ∧ Injective j ∧ j ∘ x = g := by sorry

lemma aeval_eq_zero_of_eliminated_forms {m : ℕ} {f : MvPolynomial (Fin (d + 1)) k}
    (hf : f.IsHomogeneous m) (h_rel : aeval (evalForms Λ g) f = 0) {a : Fin (d + 1) → k}
    (hfa : MvPolynomial.eval a f ≠ 0) (ha₀ : a 0 ≠ 0) {K : Type} [Field K] [Algebra k K] {x : ι → K}
    (hx : IsHomogeneousSolution k g x)
    (h_zero : ∀ j : Fin d, (Λ j.succ - (a j.succ / a 0) • Λ 0).val.aeval x = 0) (j : Fin (d + 1)) :
    (Λ j).val.aeval x = 0 := by sorry

lemma isIntegralElem_of_no_common_zero [Finite ι]
    (h_no_common_zero : ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K),
      IsHomogeneousSolution k g v →
      (∀ j : Fin (d + 1), (Λ j).val.aeval v = (0 : K)) → v = 0)
    {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K)
    (p : Fin (d + 1) → R) (v : ι → K) (hv : IsHomogeneousSolution k g v)
    (h_val : evalForms Λ v = φ ∘ p) (i : ι) :
    φ.IsIntegralElem (v i) := by sorry

lemma exists_isNoetherNormalization [CharZero k] [Finite ι] (hg : g ≠ 0) :
    ∃ (d : ℕ) (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1),
      evalForms Λ g 0 ≠ 0 ∧ ∀ u : Lˣ, IsNoetherNormalization (k := k) (d := d) Λ (u • g) := by sorry

lemma exists_algEquiv_of_comp_eq [CharZero k] [Algebra A B] [IsScalarTower k A B] [Fintype Gal(B/A)]
    (hinv : Algebra.IsInvariant A B Gal(B/A)) {χ ψ : B →ₐ[k] L}
    (h_agree : χ.comp (toAlgHom k A B) = ψ.comp (toAlgHom k A B)) :
    ∃ τ : Gal(B/A), ∀ a : B, ψ a = χ (τ a) := by sorry

private lemma ker_aeval_le_ker_aeval_smul_of_transcendental {κ B K Ω : Type} [CommRing B]
    [Algebra k B] [Field K] [Algebra k K] [Field Ω] [Algebra L Ω] [Algebra k Ω]
    [IsScalarTower k L Ω] {t : Ω} (ht : Transcendental L t) (j : B →ₐ[k] Ω)
    (hj_ker : ∀ r : B, j r = 0 → r = 0) (b : κ → B) (w : κ → integralClosure L Ω)
    (hw : t • toAlgHom k (integralClosure L Ω) Ω ∘ w = j ∘ b) (φ : B →ₐ[k] K) (u : K) :
    ker (aeval (R := k) b) ≤ ker (aeval (R := k) (u • φ ∘ b)) := by sorry

private lemma isIntegral_aeval_of_evalForms_eq {G B : Type} [CommRing B] [Algebra k B]
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (hf_fin : f.toRingHom.Finite) (b : G → ι → B)
    (σ₀ : G) (hΛb : evalForms Λ (b σ₀) = f ∘ X) :
    (aeval (R := k) ↿b).IsIntegral := by sorry

private lemma exists_algHom_comp_eq_smul {G B K Ω : Type} [CommRing B] [Algebra k B] [Field K]
    [IsAlgClosed K] [Algebra k K] [Field Ω] [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω]
    {t : Ω} (ht : Transcendental L t) (ht_ne : t ≠ 0) (j : B →ₐ[k] Ω)
    (hj_ker : ∀ r : B, j r = 0 → r = 0) (b : G → ι → B)
    (hw_int : ∀ (σ : G) (i : ι), IsIntegral L ((t⁻¹ • j ∘ b σ) i))
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (hf_fin : f.toRingHom.Finite) (σ₀ : G)
    (hΛb : evalForms Λ (b σ₀) = f ∘ X) (φ : B →ₐ[k] K) (u : K) :
    ∃ χ : B →ₐ[k] K, ∀ σ : G, χ ∘ b σ = u • φ ∘ b σ := by sorry

variable [CharZero k] [Finite ι]

structure IsNoetherNormalization.GaloisClosure (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (g : ι → L) where

  G : GrpCat.{0}

  B : CommAlgCat k

  fintype : Fintype G

  f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B

  b : G → ι → B

  isHomogeneousSolution (σ : G) : IsHomogeneousSolution k g (b σ)

  evalForms_eq (σ : G) : evalForms Λ (b σ) = f ∘ X

  finite : f.toRingHom.Finite

  injective : Injective f

  exists_shift {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K) :
    u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ)

lemma IsNoetherNormalization.nonempty_galoisClosure (hΛ : IsNoetherNormalization Λ g) :
    Nonempty (IsNoetherNormalization.GaloisClosure Λ g) := by sorry

lemma IsNoetherNormalization.exists_galois_closure (hΛ : IsNoetherNormalization Λ g) :
    ∃ (G : GrpCat.{0}) (B : CommAlgCat k) (_ : Fintype G)
        (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B)
        (b : G → ι → B),

      (∀ σ : G, IsHomogeneousSolution k g (b σ) ∧ evalForms Λ (b σ) = f ∘ X) ∧

      f.toRingHom.Finite ∧ Injective f ∧

      ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
        u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ) := by sorry

end New.Variety.CutsOutLocus

end NoetherNormalization

namespace New.Variety

open CategoryTheory Function AlgebraicGeometry MvPolynomial CutsOutLocus CommAlgCat ProjSpace Ideal
  Over Category

variable {k ι : Type} {F : Type} [Field k]
  {R : CommRingCat} [Algebra R.carrier k] {Y : Over (Spec R)}
  (L : LineBundle Y.left ι) {A B : CommAlg k} (x x' : PointsIn Y A)
  (v : ι → A) [Field F] [Algebra k F] [hL : Fact (L.IsProjEmbedding Y.hom)]

abbrev IsCoordsWithUnit : Prop := L.IsHomogeneousCoords x.down.left v ∧ ∃ i : ι, IsUnit (v i)

lemma IsCoordsWithUnit.exists_chart_coords (hK : IsField A) {d : ℕ}
    [IsChartCovered d (algPointsOf k R Y)] :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (κ : c.coordRing ⟶ A) (w : ι → c.coordRing),
      PointsIn.map κ c.point = x ∧ IsCoordsWithUnit L c.point w := by sorry

variable {L x x' v} {ξ : PointsIn Y (of k F)} {g : ι → of k F} {i : ι}

omit [Fact (L.IsProjEmbedding Y.hom)] in

lemma IsCoordsWithUnit.exists_unit_smul_eq {w : ι → A} (hv : IsCoordsWithUnit L x v)
    (hw : IsCoordsWithUnit L x w) :
    ∃ u : Aˣ, u • v = w := by sorry

lemma IsCoordsWithUnit.map_unit_smul (hv : IsCoordsWithUnit L x v) (φ : A ⟶ B) (u : Bˣ) :
    IsCoordsWithUnit L (x.map φ) (u • φ ∘ v) := by sorry

lemma IsCoordsWithUnit.comp (h : IsCoordsWithUnit L x v) (φ : A ⟶ B) :
    IsCoordsWithUnit L (x.map φ) (φ ∘ v) := by sorry

lemma IsCoordsWithUnit.ext (h : IsCoordsWithUnit L x v) (H : IsCoordsWithUnit L x' v) :
    x = x' := by sorry

variable [Finite ι]

lemma IsCoordsWithUnit.exists_descend_of_injective (hξ : IsCoordsWithUnit L ξ g) (φ : A ⟶ of k F)
    (φ_inj : Function.Injective φ) (h_coord : g i • φ ∘ v = g) :
    ∃ x : PointsIn Y A, IsCoordsWithUnit L x v ∧ ξ = x.map φ := by sorry

lemma IsCoordsWithUnit.exists_universal_chart (hξ : IsCoordsWithUnit L ξ g)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (hvi : v i ≠ 0) :
    ∃ (D : CommAlgCat k) (y : PointsIn Y D), ∃ (j : D ⟶ of k F) (G : D → MvPolynomial ι k),

      (Function.Injective j ∧ ξ = PointsIn.map j y) ∧

      ∀ {C : CommAlgCat k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (w i) →
        ∃ φ : D ⟶ C,
          (∀ d : D, Associated (aeval w (G d)) (φ d)) ∧ IsCoordsWithUnit L (y.map φ) w := by sorry

lemma IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution
    (hξ : IsCoordsWithUnit L ξ g) [IsAlgClosed k] (f : algPointsOf k R Y ⟶ affineSpace k 1) :
    ∃ c : k, ∀ {A : CommAlg k} [Nontrivial A] {x : PointsIn Y A} {v : ι → A},
      IsCoordsWithUnit L x v →
      CutsOutLocus.IsHomogeneousSolution k g v → (f A x).down 0 = algebraMap k A c := by sorry

lemma IsCoordsWithUnit.exists_mem_open_of_isUnit (hξ : IsCoordsWithUnit L ξ g)
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hξV : ξ ∈ V (of k F)) :
    ∃ b : MvPolynomial ι k,
      aeval g b ≠ 0 ∧
      ∀ {C : CommAlg k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (aeval w b) →
        ∃ z ∈ V C, IsCoordsWithUnit L z w := by sorry

end New.Variety
