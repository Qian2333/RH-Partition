import New.UpperBound.Kernels.DefiniteKernelSize

namespace New.Rows

open Matrix Finset Fintype RingHom Space SiegelWeil Set

attribute [local instance low] Fintype.ofFinite

variable {E : Type} {n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {α : AutChar E} {c : NumberField.InfinitePlace E → ℕ} {𝔪 𝔪' : Modulus E}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

section Definitions

variable (n) (α : AutChar E) (c : NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E)
  (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)

noncomputable def detKernel (Ψ : Matrix n n 𝔪.ResidueRing → ℂ) : Gf E n → ℂ :=
  fun g ↦
    modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ
      (∏ τ : NumberField.InfinitePlace E, variableMinor τ id id ^ c τ)
      1 g

noncomputable def detPeriod : ℂ :=
  stdClassSum (stdLevel E n) (detKernel n α c 𝔪 fun x ↦ 𝔪.charOfTamePart ψ (det x))

end Definitions

section

omit [WeilData E]

lemma prod_range_corank_one_sub_q_pow (v : FinPlace E) (x : Matrix n n (ResField v)) :
    ∏ l ∈ .range (card n - x.rank), (1 - v.q ^ l : ℂ) = (1 : MulChar (ResField v) ℂ) x.det := by sorry

lemma liftFn_charOfTamePart_det_eq_residueDatum {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (𝔫 : Modulus E) :
    𝔫.liftFn ((fun x : Matrix n n 𝔫.ResidueRing ↦ 𝔫.charOfTamePart ψ x.det) ∘ vecToMatrix) =
      residueDatum Subtype.val fun S : (w : 𝔫.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔫.places, ψ w (S w).det := by sorry

lemma residueDatum_singleton_mul {𝔪 𝔪' : Modulus E}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    (residueDatum (fun _ : Unit ↦ v) (fun S : Unit → Matrix n n (ResField v) ↦ ψ v (S ()).det) *
        residueDatum Subtype.val fun S : (w : 𝔪.places) → Matrix n n (ResField w.1) ↦
          ∏ᶠ w : 𝔪.places, ψ w (S w).det) =
      residueDatum Subtype.val fun S : (w : 𝔪'.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔪'.places, ψ w (S w).det := by sorry

end

lemma detKernel_stdEmbFin_mul [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (Ψ : Matrix n n 𝔪.ResidueRing → ℂ) (γ : U (stdSpace E n).J) (g : Gf E n) :
    detKernel n α c 𝔪 Ψ (stdEmbFin γ * g) = detKernel n α c 𝔪 Ψ g := by sorry

lemma detPeriod_eq_stdClassSum_sum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    detPeriod n α c 𝔪 ψ =
      stdClassSum (stdLevel E n) fun g : Gf E n ↦
        ∑ y : GL n 𝔪.ResidueRing, detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) := by sorry

lemma stdLevel_le_rightStabilizer_detKernel
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    stdLevel E n ≤ rightStabilizer
      (detKernel n α c 𝔪 fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ x.det) := by sorry

lemma sum_heckePolyCoeff_smul_modDatum_eq_modDatum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) (h_split : v.IsSplit)
    (P : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns 1 1)))) :
    ∑ U : Submodule (ResField v) (n → ResField v),
        heckePolyCoeff (α.frobValue n v)⁻¹ U • pairWeil (stdSpace E n) (stdSpace E n) α α
          ((1, 1), 1, ofSplitPlace h_split (transposeGL (basicCosetRep U)))
          (modDatum (stdSpace E n) (stdSpace E n) 𝔪 (𝔪.charOfTamePart ψ ·.det) P) =
      modDatum (stdSpace E n) (stdSpace E n) 𝔪' (𝔪'.charOfTamePart ψ ·.det) P := by sorry

lemma detPeriod_insert [h : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (v : FinPlace E) (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    detPeriod n α c 𝔪' ψ =
      qPochhammer v.q (Fintype.card n) (α.frobValue n v)⁻¹ * detPeriod n α c 𝔪 ψ := by sorry

end New.Rows
