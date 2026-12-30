import Lib.Adelic.TraceFormula.CuspidalComparison
import Lib.Adelic.TraceFormula.CuspidalType
import New.Determinant.Norms.AdjointThetaLift

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

lemma exists_isPrimitivePolynomial
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    ∃ x : (i : Fin 2) × D.ChosenPlace i, IsPrimitivePolynomial (Fintype.card D.RowIndex) (c x) := by sorry

lemma exists_heckeAlgebra_inner_eq_inner_translate {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by sorry

lemma exists_rallisTerm_eq_inner (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W), D.rallisTerm ϑ j W z y i = inner ℂ z (p.val W y) := by sorry

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

lemma exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) {a a' : ℂ}
    {B : D.principalForms V → D.principalForms V → ℂ}
    {B' : D.principalForms V' → D.principalForms V' → ℂ}
    (hB : ∀ z y : D.principalForms V, HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a * D.rallisTerm ϑ j V z y i) (B z y))
    (hB' : ∀ z y : D.principalForms V', HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a' * D.rallisTerm ϑ j V' z y i) (B' z y)) :
    ∃ p : D.heckeAlgebra,
      (∀ z y : D.principalForms V, B z y = a * inner ℂ z (p.val V y)) ∧
      ∀ z y : D.principalForms V', B' z y = a' * inner ℂ z (p.val V' y) := by sorry

open scoped Classical in

lemma trace_heckeOnGood_eq_sum [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) = ∑ c ∈ D.goodTupleFamilies,
      trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) := by sorry

open scoped Classical in

lemma trace_mul_tupleIdem_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra)
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) =
      trace ℂ (D.principalForms V')
        (T.val V' * (D.principalRep V').asAlgebraHom (tupleIdem D.RowIndex c)) := by sorry

theorem trace_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) =
      trace ℂ (D.goodForms V') (D.heckeOnGood V' T) := by sorry

theorem charpoly_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).charpoly = (D.heckeOnGood V' T).charpoly := by sorry

theorem det_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).det = (D.heckeOnGood V' T).det := by sorry

theorem exists_hecke_eq_rallisOperator [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    ∃ p : D.heckeAlgebra,
      p.val V = D.rallisOperator ϑ j V ∧ p.val V' = D.rallisOperator ϑ j V' := by sorry

noncomputable def rallisOnGood [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) : End ℂ (D.goodForms V) :=
  (D.rallisOperator ϑ j V).restrict fun y hy ↦ by
    obtain ⟨p, hp, -⟩ := D.exists_hecke_eq_rallisOperator V V ϑ j
    rw [← hp]
    exact (D.heckeOnGood V p ⟨y, hy⟩).prop

lemma coe_rallisOnGood_apply [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (y : D.goodForms V) :
    (D.rallisOnGood V ϑ j y : D.principalForms V) = D.rallisOperator ϑ j V y := by sorry

theorem det_rallisOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    (D.rallisOnGood V ϑ j).det = (D.rallisOnGood V' ϑ j).det := by sorry

open scoped Classical in

lemma trace_heckeOnGood_eq_finrank [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    {T : D.heckeAlgebra} {q : FinPlace D.E × ℕ → ℂ}
    (hT : ∀ d : FinPlace D.E × ℕ → ℂ, ∀ y ∈ D.eigenPart V d, T.val V y = if d = q then y else 0) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) =
      finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) := by sorry

theorem finrank_goodForms_inf_eigenPart_eq
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (q : FinPlace D.E × ℕ → ℂ) :
    finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) =
      finrank ℂ (D.goodForms V' ⊓ D.eigenPart V' q : Submodule ℂ (D.principalForms V')) := by sorry

lemma goodForms_inf_eigenPart_eq_bot_of_eq_bot
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.goodForms V' ⊓ D.eigenPart V' q = ⊥) : D.goodForms V ⊓ D.eigenPart V q = ⊥ := by sorry

theorem targetDim_eq_finrank_goodForms_spaceW (j : D.LiftIndex) :
    D.targetDim = finrank ℂ (D.goodForms (D.spaceW j)) := by sorry

end Data

end New
