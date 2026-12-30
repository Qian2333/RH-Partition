import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.Weil.MixedModel.AdaptedSplitting

noncomputable section

namespace New.Exchange

section LineParabolic

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s}
  (D : V'.Splitting V Unit)

abbrev lineRadical (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) : G E t :=
  D.radicalElement (V.x⁻¹.val * q.1) (toAdele (2 : E) • q.2)

def lineLevi : (𝔸 E)ˣ × G E s →* G E t :=
  D.levi.comp (((Matrix.GeneralLinearGroup.scalar Unit).comp invMonoidHom).prodMap (.id (G E s)))

end LineParabolic

section TwoLineTerms

open Matrix Kronecker Fintype WeilData Space Splitting Function

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

noncomputable def lineTerm (β : Bool) (a : 𝔸 E) : 𝒮 (W'.hom V') →L[ℂ] 𝒮 (W.hom V) :=
  if β then (X.homTarget W).zeroTerm ∘L A.homSlice V' (a • X.kAdelic)
  else (A.homSource V).zeroTerm ∘L (X.homTarget W').zeroTerm ∘L
    ϱ (W'.hom V') (matrixToVec (a • X.lAdelic * A.lCoord))

section

omit [WeilData E]

lemma iCoord_levi_iAdelic (m : GL Unit (𝔸 E)) (g : G E s) :
    A.iCoord * ((A.levi (m, g)).adeleMatrix * A.iAdelic) = g.adeleMatrix := by sorry

lemma lineLevi_inv_mul_kAdelic_mul_levi (u c : (𝔸 E)ˣ) (g : G E s) (h : G E t) :
    (lineLevi X (c, h))⁻¹.adeleMatrix *
        (X.kAdelic * (A.kCoord * (A.levi (GeneralLinearGroup.scalar Unit u, g)).adeleMatrix)) =
      (↑(c * u) : 𝔸 E) • (X.kAdelic * A.kCoord) := by sorry

lemma lineLevi_inv_mul_lAdelic_mul_levi (u c : (𝔸 E)ˣ) (g : G E s) (h : G E t) :
    (lineLevi X (c, h))⁻¹.adeleMatrix *
        (X.lAdelic * (A.lCoord * (A.levi (GeneralLinearGroup.scalar Unit u, g)).adeleMatrix)) =
      star (↑(c * u)⁻¹ : 𝔸 E) • (X.lAdelic * A.lCoord) := by sorry

end

lemma lineTerm_pairWeil_levi {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n) (a : AutChar E) (β : Bool)
    (ξ : 𝔸 E) (g : G E s) (c : (𝔸 E)ˣ) (h : G E t) (f : 𝒮 (W'.hom V')) :
    let x : (𝔸 E)ˣ := c * u
    lineTerm A X β ξ (pairWeil W' V' (a * upsilonU1) (a * upsilonU1)
        (A.levi (GeneralLinearGroup.scalar Unit u, g), lineLevi X (c, h)) f) =
      (√(ideleAbs u) ^ (2 * card r + 2) /
          ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + (if β then 0 else 2))) : ℂ) •
        pairWeil W V a a (g, h) (lineTerm A X β (ξ * (if β then ↑x else star ↑x⁻¹)) f) := by sorry

abbrev LineIndex (n r : Type) : Type := (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit

instance : DecidableEq (LineIndex n r) := inferInstance

noncomputable def planeSplitting :
    (W'.hom V').Splitting (hyperbolicSum (Unit × Unit) (W.hom V))
      (Unit × (n ⊕ Unit) ⊕ r × Unit) := by

  use fromCols (X.k ⊗ₖ (fromRows (W.J * (W.J⁻¹ * A.iᴴ * W'.J)) (A.kᴴ * W'.J))ᵀ)
      ((X.i * V.J⁻¹) ⊗ₖ (A.kᴴ * W'.J)ᵀ),
    fromCols (X.l ⊗ₖ (fromRows (W.J⁻¹ * A.iᴴ * W'.J) (A.lᴴ * W'.J))ᵀ) (X.i ⊗ₖ (A.lᴴ * W'.J)ᵀ),
    fromCols (fromCols (X.k ⊗ₖ (A.lᴴ * W'.J)ᵀ) (X.l ⊗ₖ (A.kᴴ * W'.J)ᵀ))
      (X.i ⊗ₖ (W.J⁻¹ * A.iᴴ * W'.J)ᵀ)
  all_goals
    simp [hom, hyperbolicSum, conjTranspose_J, ← W'.J⁻¹.mul_assoc, ← Matrix.mul_assoc _ (i _),
      conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki, gram_ll, gram_li, gram_il,
      gram_ii, gram_lk, gram_kl, gram_ik, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]

  all_goals simp [← ext_iff, A.card_eq, X.card_eq, Matrix.mul_assoc, ↓gram_ik, ↓gram_ii, ↓gram_il,
    fromBlocks_one]
  ring

variable (W V) in

noncomputable def planeModel (β : Bool) :
    (hyperbolicSum (Unit × Unit) (W.hom V)).Splitting (W.hom V) (Unit × Unit) :=
  cond β (removePlanes (Unit × Unit) (W.hom V)) (removePlanes (Unit × Unit) (W.hom V)).symm

lemma planeSplitting_iAdelic_mul_planeModel_lAdelic (β : Bool) :
    (planeSplitting A X).iAdelic * (planeModel W V β).lAdelic =
      cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ) := by sorry

lemma lineTerm_eq_comp_zeroTerm (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a =
      (planeModel W V β).slice (matrixToVec (scalar Unit a)) ∘L (planeSplitting A X).zeroTerm := by sorry

lemma tsum_lineTerm (β : Bool) (f : 𝒮 (W'.hom V')) :
    ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) f) := by sorry

noncomputable def lineTermSplitting (β : Bool) : (W'.hom V').Splitting (W.hom V) (LineIndex n r) :=
  (planeSplitting A X).comp (planeModel W V β)

variable (W V) in

noncomputable def lineTermBasis : GL (LineIndex n r) (𝔸 E) :=
  blockGL (blockGL (kroneckerGL 1 (transposeGL (blockGL (star W.x, 1))), adaptedHomBasis Unit V), 1)

lemma lineTerm_eq_slice (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a = (lineTermSplitting A X β).slice
      ((lineTermBasis W V)⁻¹.valᴴ *ᵥ (0 ⊕ᵥ matrixToVec (scalar Unit a))) := by sorry

lemma frameAt_lineTermSplitting (β : Bool) :
    (lineTermSplitting A X β).frameAt 1 (lineTermBasis W V) =
      ((((X.lAdelic ⊗ₖ fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols
            (cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols
          (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E s')ᵀ A.lCoordᵀ).fromCols
              ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols
            (cond β (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols
        (X.iAdelic ⊗ₖ A.iCoordᵀ) := by sorry

lemma isAdapted_lineTermSplitting [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] (β : Bool) :
    (lineTermSplitting A X β).IsAdapted 1 (lineTermBasis W V) := by sorry

end TwoLineTerms

end New.Exchange

end
