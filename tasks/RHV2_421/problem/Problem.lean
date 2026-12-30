import Lib.Adelic.Reduction.FiniteVolume
import Lib.Shimura.AbelianScheme.Basic
import Lib.Shimura.Transfer.MarkedPairs

noncomputable section

section TraceFormula

open Function LinearMap New Finset Variety

private lemma New.pi_sum_apply_mem_coindV_inf_levelSpace {A G Γ W : Type*} [Field A] [Group G]
    [Group Γ] [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W}
    {K : Subgroup G} {D : Set G} (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K) (h_empty : ∀ g ∈ D, S g = ∅)
    (v : W) :
    LinearMap.pi (fun g : G ↦ ∑ γ ∈ S g, ρ γ) v ∈
      ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K := by sorry

private lemma New.trace_mul_comp_proj_comp_eq_finsum_cosetFn {A G Γ W M : Type*} [Field A]
    [Group G] [Group Γ] [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M]
    [Module A M] [Module.Finite A M] {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G}
    (ι : M →ₗ[A] G → W) (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g)))
    (J : W →ₗ[A] M) (ι_J : ∀ (v : W) (g : G), ι (J v) g = ∑ γ ∈ S g, ρ γ v) :
    trace A M (T * J ∘ₗ proj r ∘ₗ ι) =
      ∑ᶠ γ : Γ, cosetFn K a (r⁻¹ * σ (e γ) * σ r) * trace A W (s * ρ γ) := by sorry

lemma New.trace_eq_weighted_sum {A G Γ W M I : Type*} [Field A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M] [Module A M] [Fintype I]
    {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G} {D : Set G}
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι_range : ι.range = ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K)
    (r : I → G) (w : I → A) (S : I → G → Finset Γ)
    (h_mem_S : ∀ (i : I) (g : G) (γ : Γ), γ ∈ S i g ↔ g⁻¹ * (e γ * r i) ∈ K)
    (h_empty : ∀ g ∈ D, ∀ i : I, S i g = ∅)
    (h_count : ∀ g ∉ D, ∑ i : I, w i * #(S i g) = 1)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g))) :
    Module.Finite A M ∧
    trace A M T =
      ∑ i : I, w i *
        ∑ᶠ γ : Γ, cosetFn K a ((r i)⁻¹ * σ (e γ) * σ (r i)) * trace A W (s * ρ γ) := by sorry

end TraceFormula

section FiniteClasses

open Matrix ComplexOrder QuotientGroup Units DoubleCoset Set New.Core

lemma New.Variety.exists_star_mul_mul_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (B : GL n ℂ) (hB : IsSelfAdjoint B.val) :
    ∃ a : GL n ℂ, (star a * B * a).val ∈ unitary (Matrix n n ℂ) := by sorry

private lemma New.Variety.exists_isCompact_gram_mkAdelicGL_mem (E n : Type) [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] :
    ∃ B : Set (GL n (𝔸 E)), IsCompact B ∧
      ∀ (J : GL n E) (x : GL n (𝔸f E)), IsFrameFor J.val x →
        ∃ a : NumberField.InfinitePlace E → GL n ℂ,
          star (mkAdelicGL (a, x)) * .map toAdele J * mkAdelicGL (a, x) ∈ B := by sorry

private lemma New.Variety.doubleCoset_mk_eq_of_isFrameFor {E n : Type} [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} {β : Matrix n n E}
    {r y : GL n (𝔸f E)} (hr : IsFrameFor β r) (hy : IsFrameFor β y)
    (h_coset : (r : GL n (𝔸f E) ⧸ V) = (y : GL n (𝔸f E) ⧸ V)) (Y : GL n E) :
    DoubleCoset.mk toFinGL.range (GU E n ⊓ V) r =
      DoubleCoset.mk toFinGL.range (GU E n ⊓ V) (toFinGL Y * y) := by sorry

lemma New.Variety.finite_isSignedFrame_classes {E n : Type} [Field E] [CMBase E] [Fintype n]
    [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} (hV : V.IsOpen) :
    (DoubleCoset.mk toFinGL.range (GU E n ⊓ V) ''
      {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ}).Finite := by sorry

end FiniteClasses

section DefiniteTrace

open Set DoubleCoset Quotient Submodule

open scoped NumberField

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] (𝔑 : 𝓞 E) {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

abbrev definiteForms : Submodule ℂ (GL n (𝔸f E) → W) :=

  ξ.coindV toFinGL ⊓

    Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥ ⊓

    levelSpace (rightRegular ℂ (GL n (𝔸f E)) W) (levelGU n 𝔑)

def definiteForms.rep : Representation ℂ (heckeAlgebra n ℂ 𝔑) (definiteForms 𝔑 ξ) :=
  Representation.subrepresentation
    ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.comp (heckeAlgebra n ℂ 𝔑).val).toMonoidHom
    (definiteForms 𝔑 ξ) fun a φ hφ ↦ by

      obtain ⟨ha_span, ha_fixed⟩ := a.prop
      obtain ⟨hφ_equivariant_support, hφ_level⟩ := hφ
      refine ⟨?_, ha_fixed hφ_level⟩

      refine (comap ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.toLinearMap.flip φ)
        (ξ.coindV toFinGL ⊓ Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥)).span_le.mpr ?_
        ha_span

      simp_all [↓image_subset_iff, isSignedFrame_mul_iff 1, GUPlus, mul_assoc, subset_def, ratConj]

variable (n) in

abbrev DefiniteClass : Type :=
  {c : DoubleCosets toFinGL.range (levelGU n 𝔑) // IsSignedFrame c.out 1}

end New.Variety

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

private lemma mem_GU_of_mem_levelGU {k : GL n (𝔸f E)} (hk : k ∈ levelGU n 𝔑) : k ∈ GU E n := by sorry

lemma finite_definiteClass (hN : IsNeat n 𝔑) : Finite (DefiniteClass n 𝔑) := by sorry

namespace DefiniteClass

def frame (j : DefiniteClass n 𝔑) : GL n (𝔸f E) := j.val.out

lemma isSignedFrame_frame (j : DefiniteClass n 𝔑) : IsSignedFrame j.frame 1 := by sorry

def coset (j : DefiniteClass n 𝔑) (y : GL n E) : GL n (𝔸f E) ⧸ levelGU n 𝔑 :=
  QuotientGroup.mk (toFinGL y * j.frame)

lemma coset_eq_mk_iff {j : DefiniteClass n 𝔑} {y : GL n E} {g : GL n (𝔸f E)} :
    j.coset y = QuotientGroup.mk g ↔ g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 := by sorry

lemma eq_and_eq_of_coset_eq (hN : IsNeat n 𝔑) {i j : DefiniteClass n 𝔑} {y z : GL n E}
    (h_coset : i.coset y = j.coset z) : i = j ∧ y = z := by sorry

lemma isSignedFrame_one_iff (g : GL n (𝔸f E)) :
    IsSignedFrame g 1 ↔
      ∃ (j : DefiniteClass n 𝔑) (y : GL n E), j.coset y = QuotientGroup.mk g := by sorry

def orbit : DefiniteClass n 𝔑 × GL n E × n →
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  fun (j, y, μ) ↦ ⟦(QuotientGroup.mk j.frame, y⁻¹, μ)⟧

lemma orbit_injective (hN : IsNeat n 𝔑) : (orbit (n := n) (𝔑 := 𝔑)).Injective := by sorry

variable (a : heckeAlgebra n ℂ 𝔑) (w : Polynomial E → n → ℂ)

lemma countTerm_orbit (j : DefiniteClass n 𝔑) (y : GL n E) (μ : n) :
    countTerm False a w (orbit (j, y, μ)) =
      heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * w (y⁻¹).val.charpoly μ := by sorry

lemma support_countTerm_subset_range_orbit : (countTerm False a w).support ⊆ range orbit := by sorry

end DefiniteClass

open DefiniteClass

lemma finite_support_countTerm_definite (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑)
    (w : Polynomial E → n → ℂ) : (countTerm False a w).support.Finite := by sorry

variable [Module.Finite ℂ W]

lemma finite_definiteForms_and_trace_eq_finsum_definiteClass (hN : IsNeat n 𝔑)
    (a : heckeAlgebra n ℂ 𝔑) :
    Module.Finite ℂ (definiteForms 𝔑 ξ) ∧
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W := by sorry

lemma finite_definiteForms (hN : IsNeat n 𝔑) : Module.Finite ℂ (definiteForms 𝔑 ξ) := by sorry

lemma trace_definiteForms_eq_finsum_definiteClass (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W := by sorry

lemma trace_definiteForms_eq_finsum_countTerm (hN : IsNeat n 𝔑) {a : heckeAlgebra n ℂ 𝔑}
    {w : Polynomial E → n → ℂ} (ha : IsRegularHecke a)
    (hw : ∀ y : GL n E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∑ i : n, w y.val.charpoly i) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n),
        countTerm False a w c := by sorry

end New.Variety

end DefiniteTrace

end
