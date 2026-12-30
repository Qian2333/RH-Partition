import Lib.SiegelWeil.Formula.LagrangianZeroTerms
import Lib.SiegelWeil.SingularForms.UnimodularCoefficients

section EqualRankConstant

open New Matrix WeilData Space Splitting G Gf MulAction Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {s₀ : m → ℤˣ} {W : Space E n s} {W₀ : Space E m s₀}
  (H : W.Splitting W₀ Unit)

lemma New.Exchange.exists_torus_mul_quasiReflection_fixes {D : G E s → ℂ}
    (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s), D (H'.radicalElement c z * g) = D g)
    (R : Set (FinPlace E)) (hJ : IsUnit W₀.J) (v : m → E) (σ : Eˣ)
    (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s,
      D (closurePart R (H.levi (a, W₀.ratEmbed (quasiReflection W₀.conjTranspose_J hJ v σ hσ))) * g)
        = D g := by sorry

lemma New.Exchange.exists_torus_mul_rational_fixes {D : G E s → ℂ}
    (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s), D (H'.radicalElement c z * g) = D g)
    (R : Set (FinPlace E)) (γ : U W₀.J) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s, D (closurePart R (H.levi (a, W₀.ratEmbed γ)) * g) = D g := by sorry

seal Finset.sum in

lemma New.Exchange.IsAutFunction.apply_eq_apply_one {S : Set (FinPlace E)}
    {D : G E s → ℂ} (hD : IsAutFunction W D) (hS : S.Nonempty)
    (h_on : HasLevel D (Gf.supportedOn n S)) (hK : HasLevel D (stdLevel E n ⊓ Gf.trivialOn n S))

    (h_torus : (∀ (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (g : G E s),
        D (H.radicalElement c z * g) = D g) →
      ∃ F : G E s₀ → ℂ, ∀ (t : GL Unit (𝔸 E)) (g : G E s₀), D (H.levi (t, g)) = F g) :
    ∀ g : G E s, D g = D 1 := by sorry

end EqualRankConstant
