import Lib.GaloisRep.Main.SelmerModules
import Lib.General.NumberTheory.FrobeniusOrbits

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod QuotientAddGroup
  HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring Cohomology NeZero Fact Ideal

variable {r m p : ℕ} [NeZero r] [hp : Fact p.Prime] {B : ClosurePlace}

noncomputable def floorDiff (c : ℕ) (x : QZ) : ℤ := ⌊c * x.fracRep⌋ - ⌊c * (-x).fracRep⌋

lemma sum_floorDiff (h_cop : m.Coprime r) (x : QZ) {v : ZMod r} (hv : IsUnit v) :
    ∑ b : ZMod r, floorDiff m (x + ofZMod r (v * b)) = floorDiff m (r • x) := by sorry

lemma isOfFinOrder_of_norm_eq_one {x : Ω} (h_mem : ∀ A : ClosurePlace, x ∈ A)
    (h_norm : ∀ τ : Ω →+* ℂ, ‖τ x‖ = 1) : IsOfFinOrder x := by sorry

lemma exists_galUnitsRep_gaussSum_eq {ψ : AddChar (ZMod p) (𝓞 Ω)}
    {χ : AddChar (ZMod r) (MulChar (ZMod p) (𝓞 Ω))}
    (g : ZMod r → DiscreteUnits Ω) (hg : ∀ t : ZMod r, (g t).toMul.val = gaussSum (χ t) ψ) :
    ∃ K : Gal(Ω/ℚ) → ZMod r →+ DiscreteUnits Ω, ∀ (σ : Gal(Ω/ℚ)) (t : ZMod r),
      galUnitsRep σ (g t) = (K σ + g) (cyclotomicCharMod Ω r σ * t) := by sorry

lemma mk_centrePrime_eq_one_of_pow_eq_one (hB : B.valuation p < 1) {x : 𝓞 Ω} (hx : x ^ p = 1) :
    ↑x = (1 : 𝓞 Ω ⧸ centrePrime Ω B) := by sorry

lemma stickelberger (hB : B.valuation p < 1) {ψ : AddChar (ZMod p) (𝓞 Ω)}
    {χ : AddChar (ZMod r) (MulChar (ZMod p) (𝓞 Ω))} (g : ZMod r → DiscreteUnits Ω)
    (hg : ∀ t : ZMod r, (g t).toMul.val = gaussSum (χ t) ψ) (hψ : ψ.IsPrimitive)
    (hχ : χ.IsPrimitive) (h_cop : p.Coprime r) :
    ∃ S : ZMod r →+ QZ, (⇑S).Injective ∧ ∀ t : ZMod r, (S t).fracRep = ordRat ℚ B (g t) := by sorry

lemma isOfFinAddOrder_distribution (hB : B.valuation p < 1) {c M : ℕ} [NeZero M]
    {J : QZ → DiscreteUnits Ω}
    (h_gal : ∀ x : QZ, M • x = 0 → ∀ (σ : Gal(Ω/ℚ)) (a : ℕ),
      (cyclotomicCharMod Ω M σ).val = a → galUnitsRep σ (J x) = J (a • x))
    (h_unit : ∀ x : QZ, M • x = 0 → ∀ A : ClosurePlace, A.valuation p = 1 →
      A.valuation (J x).toMul.val = 1)
    (h_ord : ∀ x : QZ, M • x = 0 → ordRat ℚ B (J x) = floorDiff c x)
    (h_abs : ∀ x : QZ, M • x = 0 → ∀ τ : Ω →+* ℂ, ‖τ (J x).toMul.val‖ = 1) {x : QZ} (hx : M • x = 0)
    (hr : r ∣ M) (hc : c.Coprime r) :
    IsOfFinAddOrder (∑ b : ZMod r, J (x + ofZMod r b) - J (r • x)) := by sorry

structure IsJacobiFamily (p : ℕ) (B : ClosurePlace) (c M : ℕ) [NeZero M]
    (J : QZ → DiscreteUnits Ω) : Prop where

  isOfFinAddOrder_sum_sub {x : QZ} (hx : M • x = 0) (r : ℕ) [NeZero r] (hr : r ∣ M)
    (hc : c.Coprime r) : IsOfFinAddOrder (∑ b : ZMod r, J (x + ofZMod r b) - J (r • x))

  galUnitsRep_apply {x : QZ} (hx : M • x = 0) (σ : Gal(Ω/ℚ)) (a : ℕ)
    (ha : (cyclotomicCharMod Ω M σ).val = a) : galUnitsRep σ (J x) = J (a • x)

  valuation_eq_one {x : QZ} (hx : M • x = 0) (A : ClosurePlace) (hA : A.valuation p = 1) :
    A.valuation (J x).toMul.val = 1

  ordRat_eq {x : QZ} (hx : M • x = 0) : ordRat ℚ B (J x) = floorDiff c x

  norm_eq_one {x : QZ} (hx : M • x = 0) (τ : Ω →+* ℂ) : ‖τ (J x).toMul.val‖ = 1

  sub_mem_principalUnits {x : QZ} (hx : M • x = 0) (q : ℕ) [Fact q.Prime] (A : ClosurePlace)
    (b : QZ) (hb : q • b = 0) (hq : q ∣ p - 1) (hA : A.valuation q < 1) :
    J (x + b) - J x ∈ principalUnits A

lemma gaussSum_dvd_natCast_of_isPrimitive {ψ : AddChar (ZMod p) (𝓞 Ω)} (hψ : ψ.IsPrimitive)
    (χ₀ : MulChar (ZMod p) (𝓞 Ω)) :
    gaussSum χ₀ ψ ∣ p := by sorry

lemma valuation_gaussSum_eq_one_of_valuation_eq_one {A : ClosurePlace} (hA : A.valuation p = 1)
    {ψ : AddChar (ZMod p) (𝓞 Ω)} (hψ : ψ.IsPrimitive) (χ₀ : MulChar (ZMod p) (𝓞 Ω)) :
    A.valuation ((gaussSum χ₀ ψ : 𝓞 Ω) : Ω) = 1 := by sorry

lemma exists_apply_eq_and_nsmul_eq_zero_of_injective {S : ZMod r →+ QZ} (hS : (⇑S).Injective)
    {x : QZ} (hx : m • x = 0) (h_dvd : m ∣ r) : ∃ t : ZMod r, S t = x ∧ m • t = 0 := by sorry

lemma exists_addChar_isPrimitive_and_mulChar_isPrimitive :
    ∃ (ψ : AddChar (ZMod p) (𝓞 Ω)) (χ : AddChar (ZMod p.pred) (MulChar (ZMod p) (𝓞 Ω))),
      ψ.IsPrimitive ∧ χ.IsPrimitive := by sorry

lemma gaussSum_add_sub_gaussSum_mem_centrePrime_of_nsmul_eq_zero {n q : ℕ} [Fact q.Prime]
    {A : ClosurePlace} (hA : A.valuation q < 1) (ψ : AddChar (ZMod p) (𝓞 Ω))
    (χ : AddChar (ZMod n) (MulChar (ZMod p) (𝓞 Ω))) (w u : ZMod n) (hu : q • u = 0) :
    gaussSum (χ (w + u)) ψ - gaussSum (χ w) ψ ∈ centrePrime Ω A := by sorry

lemma exists_isJacobiFamily (hB : B.valuation p < 1) (c : ℕ) :
    ∃ J : QZ → DiscreteUnits Ω,
      ∀ (M : ℕ) [NeZero M], p ≡ 1 [MOD M] → IsJacobiFamily p B c M J := by sorry

end New.OddPart
