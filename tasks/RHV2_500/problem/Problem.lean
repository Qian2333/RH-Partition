import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms

namespace New

open Finset Matrix ComplexOrder MatrixOrder «GL» Complex

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}

lemma GL.schur_conjTranspose_weylGram_schur (hF : FitsRanks n n' κ)
    (w z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    (schur κ w)ᴴ * ((weylGram n' κ).map (Int.cast : ℤ → ℂ) * schur κ z) =
      (∏ τ : Φ, ((w τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ) •
        (weylGramOver * schur κ fun τ : Φ ↦ (w τ)ᴴ * z τ) := by sorry

lemma exists_enum_prod_le {ι : Type*} [DecidableEq ι] (d : ι → NNReal) (S : Finset ι) :
    ∃ ρ : ℕ → NNReal,
      ∑ i ∈ range #S, ρ i = ∑ a ∈ S, d a ∧ ∀ A ⊆ S, ∏ a ∈ A, d a ≤ ∏ i ∈ range #A, ρ i := by sorry

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in

lemma fillingRows_injective (T : ColumnFilling n κ) (τ : Φ) (h : Fin (rankAt n τ))
    (j : Fin (κ τ h)) : Function.Injective (fillingRows T τ h j) := by sorry

omit [DecidableEq Φ] in

lemma minorsMatrix_diagonal {R : Type} [CommRing R] (x : ∀ τ : Φ, n τ → R)
    [DecidableEq (ColumnFilling n κ)] :
    minorsMatrix κ (fun τ : Φ ↦ diagonal (x τ)) =
      diagonal fun T : ColumnFilling n κ ↦ ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ∏ s : Fin h, x τ (fillingRows T τ h j s) := by sorry

lemma dotProduct_weylGram_schur_diagonal_le (d : ∀ τ : Φ, n τ → NNReal) (ρ : Φ → ℕ → NNReal)
    (h_prod : ∀ (τ : Φ) (A : Finset (n τ)), ∏ a ∈ A, d τ a ≤ ∏ i ∈ range #A, ρ τ i)
    (η : WeylIndexFamily n κ → ℂ) :
    star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η ≤
      (∏ τ : Φ, ∏ h : Fin (rankAt n τ), (∏ i ∈ range h, ρ τ i) ^ κ τ h : NNReal) *
        weylNormSq η := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in

lemma prod_pow_diagramWeight_eq (hF : FitsRanks n n' κ) (ρ : Φ → ℕ → NNReal) :
    ∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i) =
      (∏ τ : Φ, (∏ i ∈ range (rankAt n τ), ρ τ i) ^ schurDetExp n n' κ τ) *
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), (∏ i ∈ range h, ρ τ i) ^ κ τ h := by sorry

lemma weylNormSq_schur_le (hF : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    ∃ ρ : Φ → ℕ → NNReal,

      (∀ τ : Φ, (range (rankAt n τ)).sum (ρ τ) ≤ ∑ a : n' τ, ∑ b : n τ, ‖z τ a b‖ ^ 2) ∧

      ∀ ξ : WeylIndexFamily n κ → ℂ,
        weylNormSq (schur κ z *ᵥ ξ) ≤
          (∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i)) *
            weylNormSq ξ := by sorry

end New

section WeightRepBasic

open Matrix ComplexConjugate Units

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {T R S : Type} [CommRing R] [CommRing S] [Fintype T] [DecidableEq T]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ)

lemma weylRep_map {κ : T → ℕ → ℕ} {e : T → ℤ} (f : R →+* S) (g : T → GL n R) :
    weylRep κ e (fun τ : T ↦ GeneralLinearGroup.map f (g τ)) = (weylRep κ e g).map f := by sorry

lemma weylRep_entry_mem {κ : T → ℕ → ℕ} {e : T → ℤ} (A : Subring R) {g : T → GL n R}
    (h_mem_intGL : ∀ τ : T, g τ ∈ intGL n A) (i j : WeylIndexFamily (fun _ : T ↦ n) κ) :
    weylRep κ e g i j ∈ A := by sorry

lemma stdSpace_ratEmbed_apply (w : NumberField.InfinitePlace E) :
    (((stdSpace E n).ratEmbed γ).1 w).val.val = (Φ w).mapMatrix γ := by sorry

lemma stdSpace_weightRep_apply :
    (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((Φ τ).comp conj) γ) *ᵥ v := by sorry

lemma gramForm_conjWeylRep {κ : T → ℕ → ℕ} {e : T → ℤ} (x : T → USign 1) (ξ η : WeylIndex n κ → ℂ) :
    gramForm (n := n) (conjWeylRep κ e x ξ) (conjWeylRep κ e x η) = gramForm ξ η := by sorry

lemma map_weightRep (σ : ℂ →+* R) (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) :
    σ ∘ (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((σ.comp (Φ τ)).comp conj) γ) *ᵥ σ ∘ v := by sorry

lemma gramForm_map_weightRep (σ : ℂ →+* ℂ) (γ : U (stdSpace E n).J) (u v : WeylIndex n κ → ℂ) :
    gramForm (σ ∘ (stdSpace E n).weightRep κ e γ u) (σ ∘ (stdSpace E n).weightRep κ e γ v) =
      gramForm (σ ∘ u) (σ ∘ v) := by sorry

end New

end WeightRepBasic
