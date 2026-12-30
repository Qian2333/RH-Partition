import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.SiegelWeil.Tower.RealConeIntegral

noncomputable section

namespace New.Exchange

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

section TargetZeroTerm

open Matrix Kronecker NumberField Fintype Fock Space Splitting WeilData

variable (W) in

def adaptedTargetBasis : GL (Unit × n) (𝔸 E) :=
  kroneckerGL 1 (transposeGL W.dualFrame⁻¹)

variable (W) in
omit [WeilData E] in

lemma frameAt_homTarget :
    (X.homTarget W).frameAt 1 (adaptedTargetBasis W) =
      ((X.lAdelic ⊗ₖ stdForm E s).fromCols (X.kAdelic ⊗ₖ 1)).fromCols (X.iAdelic ⊗ₖ 1) := by sorry

variable (W) in
omit [WeilData E] in

lemma isAdapted_homTarget [IsBaseAdapted X] :
    (X.homTarget W).IsAdapted 1 (adaptedTargetBasis W) := by sorry

variable (W) in

def realTargetZeroTerm [IsBaseAdapted X] : PairFock E s t' →L[ℂ] PairFock E s t :=
  (isAdapted_homTarget W X).mixedModel.slice 0

lemma homSlice_integrated_of_real [IsBaseAdapted A] {x : Matrix r' Unit (𝔸 E)}
    (hx : ∀ (i : r') (j : Unit), (x i j).2 = 0) (v : PairFock E s' t') (f : 𝒮 (W'.hom V')) :
    A.homSlice V' (scaleIdele E • x) ((W'.hom V').integrated v f) =
      (W.hom V').integrated (realSlice A V' x v)
        ((A.homSource V').zeroTerm ((W'.hom V').projReal f)) := by sorry

lemma lineTermReal_true_eq_realTargetZeroTerm [IsBaseAdapted A] [IsBaseAdapted X]
    (a : InfinitePlace E → ℂ) (v : PairFock E s' t') :
    lineTermReal A X true a v =
      realTargetZeroTerm W X (realSlice A V' (((a, 0) : 𝔸 E) • X.kAdelic) v) := by sorry

open Norms.Elementwise in

lemma exists_realTargetZeroTerm_eq [IsBaseAdapted X] {v : PairFock E s t}
    (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s t', IsSchwartzVector v' ∧ realTargetZeroTerm W X v' = v := by sorry

end TargetZeroTerm

section RealSliceLaws

open Matrix NumberField Fintype Fock Space Splitting WeilData

omit [WeilData E] in

lemma realPairWeil_target_eq_smul (γ δ : InfinitePlace E → ℤ) (h : GInf E t) (v : PairFock E s t) :
    realPairWeil γ 0 (1, h) v =
      (∏ w : InfinitePlace E, (h w : Matrix r r ℂ).det ^ (γ w - δ w)) •
        realPairWeil δ 0 (1, h) v := by sorry

lemma realSlice_realPairWeil [IsBaseAdapted A] (γ : InfinitePlace E → ℤ) (h : GInf E t')
    (x : Matrix r' Unit (𝔸 E)) (v : PairFock E s' t') :
    realSlice A V' x (realPairWeil (fun w : InfinitePlace E ↦ γ w + 1) 0 (1, h) v) =
      realPairWeil γ 0 (1, h) (realSlice A V' (G.adeleMatrix ((h, 1) : G E t')⁻¹ * x) v) := by sorry

def lineVector (w : InfinitePlace E) : r' → ℂ := fun i : r' ↦ (X.kAdelic i ()).1 w

lemma exists_real_block_of_actsOnFrame {g : GInf E t'} {m : Matrix Unit Unit (𝔸 E)}
    (h_frame : X.ActsOnFrame (g, 1) m) :
    ∃ h : GInf E t,
      X.iCoord * (G.adeleMatrix ((g, 1) : G E t') * X.iAdelic) = G.adeleMatrix
        ((h, 1) : G E t) := by sorry

lemma exists_realTargetZeroTerm_realPairWeil [IsBaseAdapted X] (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) {g : GInf E t'} {a : (InfinitePlace E → ℂ)ˣ}
    (hg : ∀ w : InfinitePlace E,
      (g w : Matrix r' r' ℂ) *ᵥ lineVector X w = a.val w • lineVector X w) :
    ∃ h : GInf E t, ∀ v : PairFock E s t',
      realTargetZeroTerm W X (realPairWeil (targetWeight n μ) 0 (1, g) v) =
        ((∏ w : InfinitePlace E, (a.val w / ‖a.val w‖) ^ (-2 * μ w)) *
            √(ideleAbs (realIdele a)) ^ card n) •
          realPairWeil (targetWeight n μ) 0 (1, h) (realTargetZeroTerm W X v) := by sorry

end RealSliceLaws

end New.Exchange

end
