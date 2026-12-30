import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Lib.GLn.Branching.IntegralMap

noncomputable section

namespace New.Seesaw

open NumberField MeasureTheory Matrix Space

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq ι]

lemma val_fst_blockEmb_one {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (y : GInf E (1 : ι → ℤˣ)) (k : Gf E ι) (τ : InfinitePlace E) :
    ((G.blockEmb hσ ((y, k), (1 : G E (1 : Unit → ℤˣ)))).1 τ : GL X ℂ).val =
      GL.blockScalar (fun _ : InfinitePlace E ↦ σ) (fun w : InfinitePlace E ↦ (y w : GL ι ℂ).val) 1
        τ := by sorry

lemma fst_blockEmb_one_one {σ : ι ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1) (k : Gf E ι) :
    (G.blockEmb hσ ((1, k), (1 : G E (1 : Unit → ℤˣ)))).1 = 1 := by sorry

lemma conjWeylMatrix_eq_weylRep_map_conj {E X : Type} [Field E] [CMType E] [Fintype X]
    [DecidableEq X] (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (y : GInf E (1 : X → ℤˣ)) :
    conjWeylMatrix κ e y = weylRep κ e
      fun τ : InfinitePlace E ↦ (y τ : GL X ℂ).map (starRingEnd ℂ) := by sorry

lemma map_conj_mem_uSign_one {g : GL X ℂ} (hg : g.valᴴ * g.val = 1) :
    g.map (starRingEnd ℂ) ∈ USign (1 : X → ℤˣ) := by sorry

variable {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {κ₀ : InfinitePlace E → ℕ → ℕ} {e₀ : InfinitePlace E → ℤ}

lemma isAutomorphic_algFormCoeff_blockEmb {σ : ι ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm X κ e) (u : Gf E Unit) :
    (stdSpace E ι).IsAutomorphic
      fun h : G E (1 : ι → ℤˣ) ↦ algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1, u)) := by sorry

lemma exists_eq_smul_of_intertwines {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    {A B : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (hB : ∀ y : GInf E (1 : ι → ℤˣ),
      B * conjWeylMatrix κ e (G.blockEmb hσ ((y, (1 : Gf E ι)), (1 : G E (1 : Unit → ℤˣ)))).1 =
        conjWeylMatrix κ₀ e₀ y * B) :
    ∃ C : ℂ, B = C • A := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma integral_algFormCoeff_blockEmb {s : ι → ℤˣ}
    (V : Space E ι s) [hV : V.IsStd] {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = s ⊕ᵥ 1)
    {A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (c : WeylIndex ι κ₀ → ℂ) :
    ∃ C : ℂ,
      ∀ (ψ : AlgForm X κ e) (Φ : G E s → ℂ) (u : Gf E Unit)
        (L : Gf E ι → (WeylIndex ι κ₀ → ℂ) →ₗ[ℂ] ℂ) (K : Subgroup (Gf E ι)) [IsLevel K],
      V.IsAutomorphic Φ →
      (∀ (x : GInf E s) (g : Gf E ι), Φ (x, g) = L g (conjWeylRep κ₀ e₀ x c)) →
      ∫ h : G E s, Φ h * algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1, u)) ∂V.quotMeasure =
        C / stdLevelIndex K *
          classIntegral stdRatPoints K fun g : Gf E ι ↦
            L g (A *ᵥ ψ.val (G.blockEmb hσ ((1, g), 1, u)).2) := by sorry

end New.Seesaw

end
