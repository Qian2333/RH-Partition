import Lib.ClassField.Places.DecompositionCyclotomic

namespace New

variable {l : ℕ}
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)

open Nat Function LinearMap Submodule Module Matrix AddSubgroup Representation MonoidAlgebra

attribute [local instance low] Fintype.ofFinite

noncomputable def cokerKerIndex : ℚ := Nat.card (B ⧸ f.range) / Nat.card f.ker

lemma cokerKerIndex_comp :

    cokerKerIndex (g ∘ₗ f) =
      g.range.cardQuot * ((f.range ⊔ g.ker).cardQuot / Nat.card (f.range ⊓ g.ker :)) /
        Nat.card f.ker ∧

    (cokerKerIndex f ≠ 0 ∨ cokerKerIndex g ≠ 0 →
     cokerKerIndex (g ∘ₗ f) = cokerKerIndex f * cokerKerIndex g) := by sorry

lemma cokerKerIndex_mul_of_exact (hf : Function.Injective f) (h_exact : Exact f g)
    (hg : Surjective g) (hA : cokerKerIndex (l : End ℤ A) ≠ 0) :
    cokerKerIndex (l : End ℤ B) = cokerKerIndex (l : End ℤ A) * cokerKerIndex (l : End ℤ C) := by sorry

lemma cokerKerIndex_natCast_eq_of_ne_zero (h : cokerKerIndex f ≠ 0) :
    cokerKerIndex (l : End ℤ A) = cokerKerIndex (l : End ℤ B) := by sorry

variable [NeZero l] [Module.Finite ℤ A]

lemma cokerKerIndex_natCast_eq_pow_finrank : cokerKerIndex (l : End ℤ A) = l ^ finrank ℤ A := by sorry

lemma cokerKerIndex_natCast_ne_zero : cokerKerIndex (l : End ℤ A) ≠ 0 := by sorry

lemma cokerKerIndex_eq_pow_finrank :
    cokerKerIndex (l : End ℤ A) ≠ 0 ∧ cokerKerIndex (l : End ℤ A) = l ^ finrank ℤ A := by sorry

variable (l)
  {Δ V Z : Type} [Group Δ] [Fintype Δ] [AddCommGroup V] [MulAction Δ Z] [Fact l.Prime]
  {σ : Representation ℤ Δ V} {τ : V →+ V}

omit [NeZero l] in

lemma card_invariants_linHom (hτ : ∀ a : V, ∑ g : Δ, σ g (τ (σ g⁻¹ a)) = a) [Module (ZMod l) V]
    {ι κ L : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup L]
    (c : Basis κ (ZMod l) V) {T : Δ → Matrix κ κ ℤ}
    (hT : ∀ (g : Δ) (i j : κ), T g i j = c.repr (σ g (τ (c j))) i) (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) :
    Nat.card (linHom ρ σ).invariants =
      Nat.card (ZMod l) ^
        ((∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly.map
            (algebraMap ℤ (ZMod l))).rootMultiplicity 1 := by sorry

omit [AddCommGroup V] [Fact l.Prime] in

private lemma charpoly_sum_kronecker_eq_of_perm {ι κ L : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype Z] [DecidableEq Z] [AddCommGroup L] (b : Basis ι ℤ L)
    (ρ : Representation ℤ Δ L) (γ : Basis Z ℝ (L →ₗ[ℤ] ℝ))
    (hγ : ∀ (g : Δ) (z : Z), (ρ g⁻¹).lcomp ℝ ℝ (γ z) = γ (g • z)) (T : Δ → Matrix κ κ ℤ) :
    (∑ g : Δ, (toMatrix b b (ρ g⁻¹))ᵀ.kronecker (T g)).charpoly =
      (∑ g : Δ, (toMatrix (MonoidAlgebra.basis Z ℤ) (MonoidAlgebra.basis Z ℤ)
        (ofMulAction ℤ Δ Z g⁻¹))ᵀ.kronecker (T g)).charpoly := by sorry

lemma card_hom_lattice_eq_card_equivariant [Finite V] (hτ : ∀ a : V, ∑ g : Δ, σ g (τ (σ g⁻¹ a)) = a)
    [Module (ZMod l) V] {ρ : Representation ℤ Δ A} {Λ : Z → A →ₗ[ℤ] ℝ}
    (hΛ : ∀ (g : Δ) (z : Z) (y : A), Λ z (ρ g⁻¹ y) = Λ (g • z) y) (h_indep : LinearIndependent ℝ Λ)
    (h_rank : finrank ℤ A ≤ Nat.card Z) :
    Nat.card {f : IntertwiningMap ρ σ // torsion ℤ A ≤ ker f.toLinearMap} =
      Nat.card {F : Z → V // ∀ (g : Δ) (z : Z), F (g • z) = σ g (F z)} := by sorry

end New

section TateIndex

open LinearMap Module End Polynomial Function GeneralLinearGroup IsCyclotomicExtension

set_option synthInstance.maxHeartbeats 200000 in

lemma New.Tate.index_formula {B C : Type} [AddCommGroup B] [AddCommGroup C] (s : B →ₗ[ℤ] C)
    (j : C →ₗ[ℤ] B) {l : ℕ} [Fact l.Prime] (σ : End ℤ B) (hC : cokerKerIndex (l : End ℤ C) ≠ 0)
    (hσ : σ ^ l = 1) (hj : Function.Injective j) (exact_j : Exact j ⇑(σ - 1))
    (exact_s : Exact ⇑(σ - 1) s) (hsj : s ∘ₗ j = l) :
    s.range.cardQuot ^ (l - 1) * cokerKerIndex (l : End ℤ B) = cokerKerIndex (l : End ℤ C) ^ l := by sorry

end TateIndex

section TateNormIndex

open Module Algebra MonoidHom Units Set IsGalois groupCohomology

lemma New.tate_index_formula_norm {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (l : ℕ) (hL : finrank K L = l) [Fact l.Prime]
    (U : Subgroup Lˣ) (V : Subgroup Kˣ) (hV : V = U.comap (Units.map (algebraMap K L)))
    (hU : ∀ g : Gal(L/K), ∀ y ∈ U, g • y ∈ U)
    (hH1 : ∀ z : Lˣ, (∀ g : Gal(L/K), g • z / z ∈ U) → ∃ x : Kˣ, x.map (algebraMap K L) / z ∈ U)
    (hqV : cokerKerIndex (l : End ℤ (Additive V)) ≠ 0) :
    (U.map (Units.map (Algebra.norm K))).relIndex V ^ (l - 1) *
        cokerKerIndex (l : End ℤ (Additive U)) =
      cokerKerIndex (l : End ℤ (Additive V)) ^ l := by sorry

end TateNormIndex
