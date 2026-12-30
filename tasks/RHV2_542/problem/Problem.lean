import Lib.Weil.DualPair.FiniteAction

noncomputable section

namespace New

open Matrix ComplexConjugate WeilData stdLattice Submodule Unitary Complex Space

unseal finitePart

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} (σ : ℂ →+* ℂ) (g : Gf E n)

noncomputable def multiplierRatio : ℂ := σ (finMultiplier g) / finMultiplier g

lemma map_finMultiplier_mul_conj :
    σ (finMultiplier g) * σ (conj (finMultiplier g)) =
      finMultiplier g * conj (finMultiplier g) := by sorry

lemma multiplierRatio_sq :
    multiplierRatio σ g ^ 2 = upsilonU1.val (detFin 1 g) / σ (upsilonU1.val (detFin 1 g)) := by sorry

lemma map_finMultiplier_div_norm_sq :
    σ (finMultiplier g / ‖finMultiplier g‖ ^ 2) =
      multiplierRatio σ g * (finMultiplier g / ‖finMultiplier g‖ ^ 2) := by sorry

variable {σ}

lemma v_eq_one_of_map_selfDualAddChar {t : 𝔸f E}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E (t * z))
    (w : FinPlace E) : Valued.v (t w) = 1 := by sorry

lemma exists_unitary_mul_unit {b : 𝔸f E} {R : Set (FinPlace E)} (hR : R.IsConjDisjoint)
    (hb : ∀ w : FinPlace E, Valued.v ((b * star b) w) = 1) :
    ∃ (u : unitary (𝔸f E)) (a : (Ô E)ˣ), b = u.val * a.val ∧ idem R * a.val = idem R := by sorry

omit [WeilData E] in
lemma scalarFin_mulVec (u : unitary (𝔸f E)) (x : n → 𝔸f E) :
    (scalarFin n u).val.val *ᵥ x = u.val • x := by sorry

lemma Space.finsum_finHeisenbergOp_unit_smul (a : (Ô E)ˣ) (g : Gf E n) :
    ∑ᶠ q : stdLattice E n ⧸
        ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n),
      V.finHeisenbergOp (a.val.val • g.val.val *ᵥ q.out.val) V.vacElem =
    ∑ᶠ q : stdLattice E n ⧸
        ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n),
      V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem := by sorry

structure Space.ScalesTranslations (V : Space E n s) (σ : ℂ →+* ℂ) (b : 𝔸f E)
    (L : 𝒮 V →ₛₗ[σ] 𝒮 V) : Prop where

  map_selfDualAddChar (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z)

  map_mem {f : 𝒮 V} (hf : f ∈ V.finitePart) : L f ∈ V.finitePart

  map_rho {f : 𝒮 V} (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.ϱ (finVec x) f) = V.ϱ (finVec (b • x)) (L f)

namespace Space.ScalesTranslations

variable {V : Space E n s} {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V} {f : 𝒮 V}

lemma map_finHeisenbergOp (hL : V.ScalesTranslations σ b L) (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.finHeisenbergOp x f) = V.finHeisenbergOp (b • x) (L f) := by sorry

lemma omega_inv_comp {u : unitary (𝔸f E)} {a : 𝔸f E} (hL : V.ScalesTranslations σ (u * a) L) :
    V.ScalesTranslations σ a ((V.ω (1, (scalarFin n u)⁻¹)).toLinearMap ∘ₛₗ L) := by sorry

lemma exists_map_vacElem_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) :
    ∃ c : ℂ, L V.vacElem = c • V.vacElem := by sorry

lemma map_omega_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) (g : Gf E n)
    (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by sorry

omit [DecidableEq n] in

lemma _root_.New.map_schrodingerAct_boxIndicator {a : 𝔸f E} {R : Set (FinPlace E)}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E (a * star a * z))
    (ha : idem R * a = idem R) (y : n → 𝔸f E) :
    σ ∘ schrodingerAct R y (boxIndicator n R) = schrodingerAct R (a • y) (boxIndicator n R) := by sorry

lemma map_schrodingerOp_of_map_vacElem {a : 𝔸f E} (hL : V.ScalesTranslations σ a L)
    {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) (ha : idem R * a = idem R) {c : ℂ}
    (hc : L V.vacElem = c • V.vacElem) {Ψ : (n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat R Ψ) :
    L (V.schrodingerOp R Ψ V.vacElem) = c • V.schrodingerOp R (σ ∘ Ψ) V.vacElem := by sorry

lemma exists_eq_unitary_mul_unit (hL : V.ScalesTranslations σ b L) {R : Set (FinPlace E)}
    (hR : R.IsConjDisjoint) :
    ∃ (u : unitary (𝔸f E)) (a : (Ô E)ˣ), b = u.val * a.val ∧ idem R * a.val = idem R := by sorry

lemma isUnit (hL : V.ScalesTranslations σ b L) : IsUnit b := by sorry

theorem map_omega (hL : V.ScalesTranslations σ b L) (g : Gf E n) (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by sorry

theorem exists_map_schrodingerOp (hL : V.ScalesTranslations σ b L) {R : Set (FinPlace E)}
    (hR : R.IsConjDisjoint) :
    ∃ (c : ℂ) (u : unitary (𝔸f E)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f E) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by sorry

end Space.ScalesTranslations

end New

end
