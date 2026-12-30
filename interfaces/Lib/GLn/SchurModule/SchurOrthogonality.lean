import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.GLn.SchurModule.GramMatrix

noncomputable section

section CompactRep

open Matrix Finset Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) {s : n → ℤˣ}

abbrev conjWeylMatrix :
    (Φ → USign s) →* Matrix (WeylIndexFamily (fun _ ↦ n) κ) (WeylIndexFamily (fun _ ↦ n) κ) ℂ :=
  (weylRep κ e).comp
    (MonoidHom.pi
      ((GeneralLinearGroup.map (starRingEnd ℂ)).comp <|
        (USign s).subtype.comp <| Pi.evalMonoidHom _ ·))

def conjWeylRep : Representation ℂ (Φ → USign s) (WeylIndex n κ → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (conjWeylMatrix κ e)

def decreasingPosition (l : n → ℤ) (i : n) : ℕ := #{j : n | l i < l j}

def highestVector : WeylIndex n κ → ℂ := weylEval _ κ
  (permArray fun τ i ↦ decreasingPosition (l τ) i)

def hcParameter (N : ℕ) (w : Φ) (p : ℕ) : ℤ :=
  2 * (e w + diagramWeight (fun _ ↦ N) κ (w, p)) + N - 1 - 2 * p

def IsHCParam : Prop :=
  ∀ w : Φ,
    (l w).Injective ∧ ∀ i : n, ∃ p < Fintype.card n, l w i = hcParameter κ e (Fintype.card n) w p

variable {κ}

def gramForm : (WeylIndex n κ → ℂ) →ₗ⋆[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ weylGramOver.mulVecLin ∘ₛₗ (starLinearEquiv ℂ).toLinearMap

lemma gramForm_apply (ξ η : WeylIndex n κ → ℂ) : gramForm ξ η = star ξ ⬝ᵥ weylGramOver *ᵥ η := by sorry

omit [DecidableEq Φ] in

lemma Exchange.nablaBasis_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (j : WeylIndexFamily (fun _ : Φ ↦ n) κ) :
    nablaBasis R (fun _ : Φ ↦ n) κ j = 1 := by sorry

lemma Exchange.schur_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (z : Φ → Matrix n n R) : schur κ z = 1 := by sorry

end New

end CompactRep

section SchurOrthogonality

open MeasureTheory Matrix ComplexConjugate Finset Fintype Fin Norms.Operator New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} {s : n → ℤˣ}

instance : Nonempty (WeylIndex n κ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Φ", "n", "inst._@.Lib.GLn.SchurModule.SchurOrthogonality.1398041459._hygCtx._hyg.4", "inst._@.Lib.GLn.SchurModule.SchurOrthogonality.1398041459._hygCtx._hyg.7", "inst._@.Lib.GLn.SchurModule.SchurOrthogonality.1398041459._hygCtx._hyg.10", "inst._@.Lib.GLn.SchurModule.SchurOrthogonality.1398041459._hygCtx._hyg.13", "κ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [DecidableEq Φ] in

lemma star_highestVector : star (highestVector κ l) = highestVector κ l := by sorry

lemma conj_gramForm (ξ η : WeylIndex n κ → ℂ) : conj (gramForm ξ η) = gramForm η ξ := by sorry

open ComplexOrder in

lemma ext_gramForm_left {ξ η : WeylIndex n κ → ℂ}
    (h : ∀ ζ : WeylIndex n κ → ℂ, gramForm ζ ξ = gramForm ζ η) : ξ = η := by sorry

omit [DecidableEq n] in

lemma exists_equiv_decreasingPosition {l : n → ℤ} (hl : l.Injective) :
    ∃ e : n ≃ Fin (Fintype.card n), ∀ a : n,
      decreasingPosition l a = e a ∧ decreasingPosition (-l) a = (e a).rev := by sorry

@[fun_prop]
lemma continuous_conjWeylRep (ξ : WeylIndex n κ → ℂ) :
    Continuous (conjWeylRep (s := s) κ e · ξ) := by sorry

lemma exists_intertwining_mean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [Measure.IsHaarMeasure ν]
    (S : G →* Matrix Φ Φ ℂ) (R : G →* Matrix n n ℂ) (M : Matrix Φ n ℂ)
    (h_cont : Continuous fun g : G ↦ S g * M * R g⁻¹) :
    ∃ B : Matrix Φ n ℂ,
      (∀ y : G, B * R y = S y * B) ∧
      ∀ L : Matrix Φ n ℂ →ₗ[ℂ] ℂ, ∫ g : G, L (S g * M * R g⁻¹) ∂ν = L B := by sorry

lemma weightMinors_add_sum_ite {N : ℕ} (p : n → Fin N) {x : Matrix n n ℂ} (hx : x.det ≠ 0) (c : ℤ)
    (k : Fin N → ℕ) (t : Finset (Fin N)) :
    weightMinors (fun i : n ↦ c + ∑ h ∈ t, if p i < h then (k h : ℤ) else 0) x =
      x.det ^ c * ∏ h ∈ t, principalMinor x (p · < h) ^ k h := by sorry

lemma weylRep_coeff_eq_prod_weightMinors {n : Φ → Type} [∀ τ, Fintype (n τ)]
    [∀ τ, DecidableEq (n τ)] (p : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (g : (τ : Φ) → GL (n τ) ℂ) :
    let v := weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (p τ i : ℕ))
    v ⬝ᵥ weylGramOver *ᵥ weylRep κ e g *ᵥ v =
      ∏ τ : Φ, weightMinors (fun i : n τ ↦ e τ + diagramWeight (rankAt n) κ ⟨τ, p τ i⟩) (g τ) := by sorry

lemma schur_orthogonality (e : Φ → ℤ) (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (a b c : WeylIndex n κ → ℂ) :
    ∫ x : Φ → USign (1 : n → ℤˣ),
        f (conjWeylRep κ e x c) * gramForm a (conjWeylRep κ e x⁻¹ b) =
      (Fintype.card (WeylIndex n κ) : ℂ)⁻¹ * gramForm a c * f b := by sorry

lemma gramForm_highestVector_self (hl : ∀ w : Φ, (l w).Injective) :
    gramForm (highestVector κ l) (highestVector κ l) = 1 := by sorry

end New

end SchurOrthogonality

end
