import Lib.Weil.MixedModel.ZeroTerm

noncomputable section

namespace New.Space.Splitting

section MixedModelIntegrable

open MeasureTheory Equiv

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p)

@[fun_prop]
lemma continuous_slice (f : 𝒮 V) : Continuous fun x : p → 𝔸 E ↦ D.slice x f := by sorry

@[fun_prop]
lemma integrable_slice (f : 𝒮 V) : Integrable fun x : p → 𝔸 E ↦ D.slice x f := by sorry

end MixedModelIntegrable

open Exchange MeasureTheory Matrix ComplexOrder WeilData Fock Finset Complex G Circle
  Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {g : G E s}
  (g₀ : G E s₀) (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix) (a : GL p (𝔸 E))
  (hk : D.ActsOnFrame g a.val)

lemma exists_hyperbolic_levi_multiplier_nonneg :
    ∃ g₁ : G E (hyperbolicSigns p), 0 ≤ weilMultiplier g₁ * υ.val a.det ∧
      g₁.adeleMatrix = (hyperbolicSpace E p).x⁻¹.val * fromBlocks a⁻¹.valᴴ 0 0 a.val *
        (hyperbolicSpace E p).x := by sorry

lemma integrable_dataInner_slice (f f' : 𝒮 V) :
    Integrable fun x : p → 𝔸 E ↦ V₀.dataInner (D.slice x f) (D.slice x f') := by sorry

lemma integral_dataInner_slice :
    ∃ C : ℂ, ∀ f f' : 𝒮 V,
      ∫ x : p → 𝔸 E, V₀.dataInner (D.slice x f) (D.slice x f') = C * V.dataInner f f' := by sorry

include hk hi in

lemma exists_zeroTerm_omega_eq_smul :
    ∃ c : ℂ, ∀ f : 𝒮 V, D.zeroTerm (V.ω g f) = c • V₀.ω g₀ (D.zeroTerm f) := by sorry

omit [WeilData E] in

lemma integral_comp_conjTranspose_mulVec (a : GL p (𝔸 E)) {F : (p → 𝔸 E) → ℝ} (hF : Continuous F) :
    ∫ x : p → 𝔸 E, F (a.valᴴ *ᵥ x) = (ideleAbs a.det)⁻¹ * ∫ x : p → 𝔸 E, F x := by sorry

lemma weilMultiplier_conj_levi {k : G E s} {e : (p ⊕ p) ⊕ n₀ ≃ n} {g₁ : G E (hyperbolicSigns p)}
    (hs : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀)
    (h_frame : D.frameAt 1 1 * fromBlocks (o := n₀) (hyperbolicSpace E p).x.val 0 0 1 =
      k.adeleMatrix.submatrix id e)
    (hg₁ : g₁.adeleMatrix = (hyperbolicSpace E p).x⁻¹.val * fromBlocks a⁻¹.valᴴ 0 0 a.val *
      (hyperbolicSpace E p).x) :
    weilMultiplier (k⁻¹ * D.levi (a, g₀) * k) = weilMultiplier g₁ * weilMultiplier g₀ := by sorry

lemma eq_inv_chiAdelic_of_norm_sq_of_phase {c m : ℂ} {I J : ℝ} (hI : 0 < I) (hJ : 0 ≤ J)
    (h_abs : ‖c‖ ^ 2 = ideleAbs a.det) (h_phase : c * J * star m = I)
    (h_sign : 0 ≤ m * υ.val a.det) :
    c = (chiAdelic a.det)⁻¹ := by sorry

omit [WeilData E] in

lemma levi_mulVec_lAdelic_mulVec_conjTranspose_mulVec (x : p → 𝔸 E) :
    (D.levi (a, g₀)).adeleMatrix *ᵥ D.lAdelic *ᵥ a.valᴴ *ᵥ x = D.lAdelic *ᵥ x := by sorry

seal Finset.sum in

lemma zeroTerm_omega_levi (f : 𝒮 V) :
    D.zeroTerm (V.ω (D.levi (a, g₀)) f) = (chiAdelic a.det)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by sorry

lemma slice_omega_levi (x : p → 𝔸 E) (f : 𝒮 V) :
    D.slice x (V.ω (D.levi (a, g₀)) f) =
      (chiAdelic a.det)⁻¹ • V₀.ω g₀ (D.slice (a.valᴴ *ᵥ x) f) := by sorry

include hi in

lemma zeroTerm_omega {a : Matrix p p (𝔸 E)} (hk : D.ActsOnFrame g a) (d : (𝔸 E)ˣ)
    (h_det : a.det = d.val) (f : 𝒮 V) :
    D.zeroTerm (V.ω g f) = (chiAdelic d)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by sorry

lemma slice_omega_radicalElement_zero {z : Matrix p p (𝔸 E)} (hz : zᴴ = z) (x : p → 𝔸 E) (f : 𝒮 V) :
    D.slice x (V.ω (D.radicalElement 0 z) f) =
      (stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x)) : ℂ) • D.slice x f := by sorry

end New.Space.Splitting

namespace New.Space

section RationalInvariance

open Matrix Splitting Exchange

variable {E : Type*} [Field E] [CMType E] {n p : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} [Fintype p] [WeilData E]

variable (V) in

noncomputable def thetaStabilizer : Subgroup (U V.J) where
  carrier := {γ : U V.J | ∀ f : 𝒮 V, V.θ (V.ω (V.ratEmbed γ) f) = V.θ f}
  one_mem' f := by simp
  mul_mem' {γ δ} hγ hδ f := by rw [map_mul, ← rep_apply_apply, hγ, hδ]
  inv_mem' {γ} hγ f := by simpa [rep_apply_apply] using (hγ (V.ω (V.ratEmbed γ⁻¹) f)).symm

lemma theta_omega_ratEmbed_of_mul_k (γ : U V.J) [DecidableEq p]
    (D : V.Splitting (stdSpace E Empty) p) (a : GL p E) (hk : γ.val.val * D.k = D.k * a.val)
    (f : 𝒮 V) :
    V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by sorry

lemma theta_omega_ratEmbed_of_splitting (γ : U V.J) [DecidableEq p]
    (D : V.Splitting (stdSpace E Empty) p) (f : 𝒮 V) :
    V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by sorry

variable (V) in

noncomputable def diagonalSplitting : (V.sum V.neg).Splitting (stdSpace E Empty) n where
  k := fromRows 1 1
  l := fromRows ((2⁻¹ : E) • V.J⁻¹) (-((2⁻¹ : E) • V.J⁻¹))
  i := 0
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, V.isHermitian_J.inv.eq]
  gram_lk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, V.isHermitian_J.inv.eq, ← two_smul E,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_J)]
  gram_ii := Subsingleton.elim _ _
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp [two_mul]

variable {m : Type*} [Fintype m] [DecidableEq m] {t : m → ℤˣ} {V' : Space E m t}

lemma exists_theta_boxProd_eq_mul (y : 𝒮 V') :
    ∃ c : ℂ, ∀ f : 𝒮 V, (V.sum V').θ (boxProd signs_comp_refl f y) = c * V.θ f := by sorry

variable (V V') in

lemma exists_theta_boxProd_ne_zero :
    ∃ (f : 𝒮 V) (y : 𝒮 V'), (V.sum V').θ (boxProd signs_comp_refl f y) ≠ 0 := by sorry

lemma theta_omega_ratEmbed (γ : U V.J) (f : 𝒮 V) : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by sorry

lemma omega_ratEmbed_apply (γ : U V.J) (f : 𝒮 V) (x : n → 𝔸 E) :
    V.ω (V.ratEmbed γ) f x = f ((V.ratEmbed γ)⁻¹.adeleMatrix *ᵥ x) := by sorry

end RationalInvariance

end New.Space

end
