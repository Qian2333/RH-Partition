import New.UpperBound.Objects.AuxiliaryPair

noncomputable section

namespace New.DescentPair

open Matrix Space ComplexConjugate ComplexOrder

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

lemma conjKernel_apply (g : G E O.signs) (h : Gf E n) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.conjKernel g h ξ =
      conj (pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ξ)) (g, 1, h)) := by sorry

lemma normalizedDescent_apply (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ g = stdClassSum O.levelGroup fun h : Gf E n ↦ O.conjKernel g h (Ξ h) := by sorry

def vectorKernel (g : G E O.signs) (h : Gf E n) : WeylIndex n O.columnCount → ℂ :=
  weylGramOver⁻¹ *ᵥ fun i : WeylIndex n O.columnCount ↦ conj (O.conjKernel g h (Pi.single i 1))

lemma gramForm_vectorKernel (g : G E O.signs) (h : Gf E n) (ζ : WeylIndex n O.columnCount → ℂ) :
    gramForm ζ (O.vectorKernel g h) =
      pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ζ)) (g, 1, h) := by sorry

lemma gramForm_vectorKernel_left (g : G E O.signs) (h : Gf E n)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    gramForm (O.vectorKernel g h) ξ = O.conjKernel g h ξ := by sorry

lemma vectorKernel_equivariant (γ : U (stdSpace E n).J) (k : O.levelGroup) (g : G E O.signs)
    (x : Gf E n) :
    O.vectorKernel g (stdEmbFin γ * x * k.val) =
      O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ (O.vectorKernel g x) := by sorry

lemma vectorKernel_rational_mul (γ : U (stdSpace E n).J) (g : G E O.signs) (x : Gf E n) :
    O.vectorKernel g (stdEmbFin γ * x) =
      (stdSpace E n).weightRep O.columnCount O.detExp γ (O.vectorKernel g x) := by sorry

lemma vectorKernel_mul_level (k : O.levelGroup) (g : G E O.signs) (x : Gf E n) :
    O.vectorKernel g (x * k.val) = O.levelChar k • O.vectorKernel g x := by sorry

def vectorKernelForm (g : G E O.signs) : O.FormV :=
  have h_level (k : O.levelGroup) :
      rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ) k.val (O.vectorKernel g) =
        O.levelChar k • O.vectorKernel g :=
    funext (O.vectorKernel_mul_level k g)
  ⟨⟨O.vectorKernel g, mem_smoothFunctions_of_eigen O.levelChar isOpen_levelOf h_level,
      fun (γ : U (stdSpace E n).J) (x : Gf E n) ↦ O.vectorKernel_rational_mul γ g x⟩,
    fun k : O.levelGroup ↦ Subtype.ext (h_level k)⟩

lemma vectorKernelForm_apply (g : G E O.signs) (h : Gf E n) :
    O.vectorKernelForm g h = O.vectorKernel g h := by sorry

lemma normalizedDescent_eq_inner_vectorKernelForm (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ g = inner ℂ (O.vectorKernelForm g) Ξ := by sorry

end New.DescentPair

end
