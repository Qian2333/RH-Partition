import New.Spanning.Unfolding.Climbing
import New.UpperBound.Seesaw.AdmissibleCombinations

namespace New

open Filling Matrix Seesaw Space
variable {E X ι : Type _} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N (X ⊕ Unit) s)
  {a π : (𝔸f E)ˣ}

lemma Grading.exists_inclXFin_sub_one_eq {u : unitary (𝔸f E)} (hL : Y.SpansLattice a π u) :
    ∃ R : Matrix (X ⊕ Unit) ι (𝔸f E), IsIntMatrix (Ô E) R ∧ ∀ h : Gf E (X ⊕ Unit),
      (Y.inclXFin h).val.val - 1 = Rᴴ * ((if Odd s then
        scaleAt π⁻¹.val (Sum.inr ()) * ((h.val.val - 1) * scaleAt (star π⁻¹.val) (Sum.inr ()))
        else h.val.val - 1) * R) := by sorry

lemma Grading.inclXFin_mem_stdLevel {P : Finset (FinPlace E)} {u : unitary (𝔸f E)}
    {h : Gf E (X ⊕ Unit)} (hL : Y.SpansLattice a π u) (hπ : IsSplitSquarefree P N π)
    (h_cong : h.val ∈ congruenceGL (Ô E ∙ π.val) Sum.inr) :
    Y.inclXFin h ∈ stdLevel E ι := by sorry

omit [CMType E] in

lemma mem_levelOf_bot [NumberField E] [NumberField.IsCMField E] {I : Type} {w : I → FinPlace E}
    {g : Gf E ι} :
    g ∈ levelOf w ⊥ ↔ g ∈ stdLevel E ι ∧
      ∀ (i : I) (b c : ι), Valued.v (evalAt (w i) ((g.val.val - 1) b c)) < 1 := by sorry

lemma Grading.inclXFin_mem_levelOf {P : Finset (FinPlace E)} {u : unitary (𝔸f E)}
    {h : Gf E (X ⊕ Unit)} {I : Type} {w : I → FinPlace E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (h_cong : h.val ∈ congruenceGL (Ô E ∙ π.val) Sum.inr)
    (hw : ∀ i : I, w i ∉ P) (hw_star : ∀ i : I, star (w i) ∉ P) (h_level : h ∈ levelOf w ⊥) :
    Y.inclXFin h ∈ levelOf w ⊥ := by sorry

end New
