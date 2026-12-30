import Lib.Adelic.TraceFormula.ChangingSigns

open NumberField Finset Matrix Polynomial Lagrange MulAction Quotient ConjAct

namespace New.Variety

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {x g : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ} {y : GL n E} {𝔑 : 𝓞 E} {f : heckeAlgebra n ℂ 𝔑}

lemma ratConj_eigenReflection {ε : Prop} {μ : n} (z : GL n E) :
    ratConj z (eigenReflection ε y μ) = eigenReflection ε (z * y * z⁻¹) μ := by sorry

lemma isSignedFrame_mul_iff (z : GL n E) (hg_GU : g ∈ GU E n) :
    IsSignedFrame (x * g) ℓ ↔ IsSignedFrame (toFinGL z * x) (ratConj z ℓ) := by sorry

lemma finsum_countTerm_eq_sum {ε : Prop} (w : E[X] → n → ℂ)
    (h_fin : (countTerm ε f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm ε f w c =
      ∑ c ∈ h_fin.toFinset, countTerm ε f 1 c * w c.out.2.1.val.charpoly c.out.2.2 := by sorry

private lemma exists_conj_diagonal_markedReflection (hy_sep : y.val.charpoly.Separable) :
    ∃ k : GL n ℂ,
      y.val.map (Φ v₀) = toConjAct k • diagonalAlgHom ℂ (numberedRoots (Φ v₀) y.val.charpoly) ∧
      ∀ i : n, markedReflection y i = toConjAct k • (diagonal (Pi.single i 2) - 1) := by sorry

lemma isReflection_markedReflection (hy_sep : y.val.charpoly.Separable) (i : n) :
    IsReflection (markedReflection y i) := by sorry

lemma exists_eq_markedReflection_iff_of_ratConj_eq (hy_sep : y.val.charpoly.Separable)
    {J : Matrix n n ℂ} (hJ : IsReflection J) (h_fix : ratConj y J = J) :
    ∃ i : n, y.val.map (Φ v₀) * (J + 1) = numberedRoots (Φ v₀) y.val.charpoly i • (J + 1) ∧
      ∀ j : n, J = markedReflection y j ↔ i = j := by sorry

lemma isReflection_markedReflection_and_exists_eq_iff (hy_sep : y.val.charpoly.Separable) :
    (∀ i : n, IsReflection (markedReflection y i)) ∧
    ∀ J : Matrix n n ℂ, IsReflection J → ratConj y J = J →
      ∃ i : n, y.val.map (Φ v₀) * (J + 1) = numberedRoots (Φ v₀) y.val.charpoly i • (J + 1) ∧
        ∀ j : n, J = markedReflection y j ↔ i = j := by sorry

private lemma _root_.Representation.coeff_ofMulAction_smul {G H k : Type*} [Group G] [MulAction G H]
    [Semiring k] (g : G) (v : MonoidAlgebra k H) (q : H) :
    (Representation.ofMulAction k G H g v).coeff (g • q) = v.coeff q := by sorry

lemma heckeAlgebra.heckeCosetFn_conj (hx_level : x ∈ levelGU n 𝔑) :
    heckeCosetFn f (x⁻¹ * g * x) = heckeCosetFn f g := by sorry

lemma heckeAlgebra.mem_GUPlus_of_ne_zero (hg_ne : heckeCosetFn f g ≠ 0) : g ∈ GUPlus E n := by sorry

open scoped Classical in

lemma countTerm_mk {ε : Prop} {μ : n} {w : E[X] → n → ℂ} :
    countTerm ε f w ⟦(x, y, μ)⟧ =
      if IsSignedFrame x (eigenReflection ε y μ) then
        heckeCosetFn f (invAutInFrame y x) * w y.val.charpoly μ
      else 0 := by sorry

end New.Variety
