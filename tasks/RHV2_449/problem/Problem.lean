import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.Weil.MixedModel.NamedData
import Lib.Weil.MixedModel.RealTheta

noncomputable section

namespace New.Space.Splitting

open Matrix IsDualFamily NumberField Heisenberg.IsVacuum ContinuousLinearMap

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (x) (f : 𝒮 V)

lemma isContPeriodic_along_k (y : n₀ → 𝔸 E) :
    IsContPeriodic (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by sorry

lemma exists_zeroTerm :
    ∃ L : 𝒮 V →L[ℂ] 𝒮 V₀, ∀ (f : 𝒮 V) (y : n₀ → 𝔸 E), L f y =
      quotMean (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by sorry

noncomputable def zeroTerm : 𝒮 V →L[ℂ] 𝒮 V₀ := D.exists_zeroTerm.choose

lemma zeroTerm_apply (y : n₀ → 𝔸 E) : D.zeroTerm f y =
    quotMean (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by sorry

lemma zeroTerm_rho_kAdelic : D.zeroTerm (V.ϱ (D.kAdelic *ᵥ x) f) = D.zeroTerm f := by sorry

lemma zeroTerm_rho_iAdelic : D.zeroTerm (V.ϱ (D.iAdelic *ᵥ x) f) = V₀.ϱ x (D.zeroTerm f) := by sorry

noncomputable def slice (x : p → 𝔸 E) : 𝒮 V →L[ℂ] 𝒮 V₀ := D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)

lemma slice_zero : D.slice 0 = D.zeroTerm := by sorry

@[simp]
lemma isMixedLaw_slice : D.IsMixedLaw D.slice := by sorry

end New.Space.Splitting

namespace New.Space

open Matrix Splitting

variable {E n n₀ p n₁ q : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] {s₀ : n₀ → ℤˣ}
  (V : Space E n s) (V₀ : Space E n₀ s₀) [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

@[simp]
lemma ratMap_mul_toAdele (i : Matrix n n₀ E) (k : Matrix n₀ p E) :
    V.ratMap V₀ i * (V₀.x⁻¹.val * k.map toAdele) = V.x⁻¹.val * (i * k).map toAdele := by sorry

lemma ratMap_mul_ratMap (i : Matrix n n₀ E) (k : Matrix n₀ n₁ E) :
    V.ratMap V₀ i * V₀.ratMap V₁ k = V.ratMap V₁ (i * k) := by sorry

variable [Fintype p] [DecidableEq p] {V V₀} (D : V.Splitting V₀ p) (D' : V₀.Splitting V₁ q)

omit [DecidableEq p] [Fintype q] [DecidableEq q] in
lemma map_mulVec_mem_ratVectors (c : Matrix q p E) :
    ∀ b ∈ New.ratVectors E p, c.map toAdele *ᵥ b ∈ New.ratVectors E q := by sorry

namespace Splitting

lemma comp_kAdelic : (D.comp D').kAdelic = D.kAdelic.fromCols (D.iAdelic * D'.kAdelic) := by sorry

lemma zeroTerm_comp [WeilData E]
    (f : 𝒮 V) : (D.comp D').zeroTerm f = D'.zeroTerm (D.zeroTerm f) := by sorry

lemma kAdelic_mul_kCoord_mul_kAdelic (D : V.Splitting V₀ p) (D' : V.Splitting V₀ q)
    (h_lCoord : D.lCoord * D'.kAdelic = 0) (h_iCoord : D'.iCoord = D.iCoord) :
    D.kAdelic * (D.kCoord * D'.kAdelic) = D'.kAdelic := by sorry

lemma zeroTerm_congr [WeilData E] (D : V.Splitting V₀ p) (D' : V.Splitting V₀ q)
    (hk : D.kᴴ * V.J * D'.k = 0) (hi : D'.i = D.i) : D'.zeroTerm = D.zeroTerm := by sorry

end Splitting

end New.Space

namespace New.Space.Splitting

section MixedModelNames

open MeasureTheory Matrix stdLattice Prod Finset IsIntMatrix RingHom Complex Fock

variable {E n n₀ p : Type*} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (S : Set (FinPlace E)) (g : G E s)
  (t : GL p (𝔸 E)) (Ψ : (n → 𝔸f E) → ℂ) (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)

def finFrameVector : n → 𝔸f E := (D.frameAt g t).map Prod.snd *ᵥ (a ⊕ᵥ b ⊕ᵥ w)

def sliceDatum (x : p → 𝔸f E) (y : n₀ → 𝔸f E) : ℂ :=
  ∫ b : p → 𝔸f E in integralBox p Sᶜ, selfDualAddChar E (star x ⬝ᵥ idem S • b) *
    Ψ (D.finFrameVector g t x y b) ∂latticeMeasure E p

omit [WeilData E] in
@[local simp]
lemma smul_finFrameVector (c : 𝔸f E) :
    c • D.finFrameVector g t a w b = D.finFrameVector g t (c • a) (c • w) (c • b) := by sorry

omit [WeilData E] in

lemma adjoint_mulVec_finFrameVector :
    ((D.frameAt g t).map Prod.snd)ᴴ *ᵥ D.finFrameVector g t a w b = b ⊕ᵥ a ⊕ᵥ w := by sorry

omit [WeilData E] in

lemma exists_eq_finFrameVector (y : n → 𝔸f E) :
    ∃ (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E), y = D.finFrameVector g t a w b := by sorry

omit [WeilData E] in

@[local simp]
lemma star_dot_finFrameVector (a' : p → 𝔸f E) (w' : n₀ → 𝔸f E) (b' : p → 𝔸f E) :
    star (D.finFrameVector g t a w b) ⬝ᵥ D.finFrameVector g t a' w' b' =
      star a ⬝ᵥ b' + star b ⬝ᵥ a' + star w ⬝ᵥ w' := by sorry

omit [WeilData E] in

lemma IsAdapted.finFrameVector_mem_integralBox {D : V.Splitting V₀ p} {g : G E s}
    {t : GL p (𝔸 E)} (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) (hg : D.IsAdapted g t)
    (S : Set (FinPlace E)) :
    D.finFrameVector g t a w b ∈ integralBox n S ↔
      a ∈ integralBox p S ∧ w ∈ integralBox n₀ S ∧ b ∈ integralBox p S := by sorry

universe u_1 u_2 u_3 u_4

lemma IsMixedLaw.apply_omega_rho_finFrameVector
    {E : Type u_1} {n : Type u_3} {n₀ : Type u_2} {p : Type u_4} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {g : G E s} {t : GL p (𝔸 E)} (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)
    {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.ϱ (finVec (D.finFrameVector g t a w b)) f)) =
      selfDualAddChar E (half * star b ⬝ᵥ (x + (x + a))) •
        V₀.ϱ (finVec w) (T (t.val⁻¹ᴴ *ᵥ finVec (x + a)) (V.ω g f)) := by sorry

lemma IsAdapted.omega_projOn_of_isMixedLaw
    {E : Type u_1} {n : Type u_3} {n₀ : Type u_2} {p : Type u_4} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {S : Set (FinPlace E)} {g : G E s} {t : GL p (𝔸 E)} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}
    (hg : D.IsAdapted g t) (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) =
      boxIndicator p S.conjClosure x •
        V₀.projOn S (T (t.val⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f))) := by sorry

lemma IsAdapted.omega_projOn_adelic_of_isMixedLaw {E : Type u_1} {n : Type u_2} {n₀ : Type u_3}
    {p : Type u_4} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {S : Set (FinPlace E)} {g : G E s} {t : GL p (𝔸 E)} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}
    (h_adapted : D.IsAdapted g t) (hT : D.IsMixedLaw T) (y : p → 𝔸 E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ y) (V.ω g (V.projOn S f)) =
      boxIndicator p S.conjClosure (finCoord y) •
        V₀.projOn S (T (t.val⁻¹ᴴ *ᵥ (y - finVec (idem S.conjClosure • finCoord y)))
          (V.ω g (V.projOn S f))) := by sorry

lemma IsAdapted.exists_omega_vacElem_of_isMixedLaw {E : Type u_1} {n : Type u_3} {n₀ : Type u_2}
    {p : Type u_4} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {g : G E s} {t : GL p (𝔸 E)}
    {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (h_adapted : D.IsAdapted g t) (hT : D.IsMixedLaw T) :
    ∃ c : ℂ, ∀ x : p → 𝔸 E,
      T x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by sorry

lemma IsAdapted.omega_schrodingerOp_of_isMixedLaw
    {E : Type u_1} {n : Type u_2} {n₀ : Type u_3}
    {p : Type u_4} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {S : Set (FinPlace E)}
    {g : G E s} {t : GL p (𝔸 E)} {Ψ : (n → 𝔸f E) → ℂ} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}
    (h : D.IsAdapted g t) (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V)
    (hS : S.IsConjDisjoint) (hΨ : IsSchwartzBruhat S Ψ) :
    T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.schrodingerOp S Ψ f)) =
      V₀.schrodingerOp S (D.sliceDatum S g t Ψ x)
        (T (t.val⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f))) := by sorry

end MixedModelNames

section RationalSums

open Matrix IsDualFamily NumberField Heisenberg.IsVacuum ContinuousLinearMap

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (f : 𝒮 V)

lemma exists_tsum_slice_le :
    ∃ B : Set (p → 𝔸 E), IsCompact B ∧
      ∃ M : NNReal, ∀ {ι : Type _} [AddGroup ι] (φ : ι →+ (p → 𝔸 E)) (f : 𝒮 V),
        ∑' ξ : ι, ‖D.slice (φ ξ) f‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖f‖ₑ := by sorry

lemma tsum_enorm_slice_le :
    ∃ M : NNReal, ∀ f : 𝒮 V, ∑' ξ : p → E, ‖D.slice (toAdele ∘ ξ) f‖ₑ ≤ M * ‖f‖ₑ := by sorry

lemma summable_norm_slice : Summable fun ξ : p → E ↦ ‖D.slice (toAdele ∘ ξ) f‖ := by sorry

lemma hasSum_theta_slice :
    HasSum (fun x : p → E ↦ V₀.θ (D.slice (toAdele ∘ x) f)) (V.θ f) := by sorry

lemma zeroTerm_ne_zero : D.zeroTerm ≠ 0 := by sorry

lemma IsAdapted.slice_omega_vacElem {g : G E s} {t : GL p (𝔸 E)} (h_adapted : D.IsAdapted g t) :
    ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by sorry

lemma IsAdapted.slice_omega_eq_integral {g : G E s} {t : GL p (𝔸 E)}
    (h_adapted : D.IsAdapted g t) :
    ∃ c ≠ (0 : ℂ), ∀ (f : 𝒮 V) (x : p → 𝔸 E),
      D.slice x (V.ω g f) = c • ∫ y : n → 𝔸 E,
        (V.dataInner (V.ϱ y V.vacElem) f *
          ((adelicHeisenberg E 1).β (x + (x + D.lCoord *ᵥ g.adeleMatrix *ᵥ y))
            (D.kCoord *ᵥ g.adeleMatrix *ᵥ y) *
            ‖vacuumFn (t.valᴴ *ᵥ (x + D.lCoord *ᵥ g.adeleMatrix *ᵥ y))‖ ^ 2)) •
          V₀.ϱ (D.iCoord *ᵥ g.adeleMatrix *ᵥ y) V₀.vacElem ∂vacuumMeasure := by sorry

end RationalSums

end New.Space.Splitting

end
