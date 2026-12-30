import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Weil.DualPair.Defs
import Lib.Weil.MixedModel.RealTheta

noncomputable section

namespace New

open NumberField MvPolynomial Nat Finsupp Finset Fock

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} (V : Space E n s)

class Space.IsStd (V : Space E n s) where

  signs_eq_one : s = 1

  point_eq_one : V.x = 1

instance : (stdSpace E n).IsStd := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Construction.ThetaJets.129247883._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.ThetaJets.129247883._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.Construction.ThetaJets.129247883._hygCtx._hyg.14", "inst._@.Lib.Weil.Construction.ThetaJets.129247883._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : ((stdSpace E n).hom (stdSpace E n')).IsStd := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.3", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.6", "n", "n'", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.14", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.17", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.20", "inst._@.Lib.Weil.Construction.ThetaJets.2796781731._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simps! -isSimp apply]
def Space.jetSeries (a : ℂ) : 𝒮 V →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
  LinearMap.pi fun α ↦
    (a ^ α.degree / α.prod fun _ k ↦ (k ! : ℂ)) •
      (V.θ ∘L V.integrated (polyVector (realSigns E s) (monomial α 1))).toLinearMap

@[simp]
lemma Space.jet_jetSeries_eq_theta (f : 𝒮 V) (P : MvPolynomial (InfinitePlace E × n) ℂ) (a : ℂ) :
    jet ℂ P (V.jetSeries a f) =
      V.θ
        (V.integrated (polyVector (realSigns E s) (aeval (fun i : InfinitePlace E × n ↦ a • X i) P))
          f) := by sorry

abbrev boxes {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ τ : Φ, ∑ h ∈ Finset.range N, h * κ τ h

def schurJet {Φ R : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R] (κ : Φ → ℕ → ℕ) :
    MvPowerSeries (Φ × n' × n) R →ₗ[R]
      Matrix (WeylIndexFamily (fun _ : Φ ↦ n') κ) (WeylIndexFamily (fun _ : Φ ↦ n) κ) R :=

  (LinearMap.mapMatrixLinear R ∘ₗ (jet R).flip).flip
    (schur κ fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ X (τ, b, c))

end New

namespace New.Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}

abbrev IsJetConjugate (σ : ℂ →+* ℂ) (π : Equiv.Perm (NumberField.InfinitePlace E)) (t t' : ℂ)
    (f f' : 𝒮 V) : Prop :=
  (V.jetSeries t f).map σ = (V.jetSeries t' f').rename (Prod.map π.symm id)

@[simp]
lemma constantCoeff_jetSeries (t : ℂ) (f : 𝒮 V) :
    (V.jetSeries t f).constantCoeff = V.θ (V.projReal f) := by sorry

end New.Space

namespace New

open NumberField Complex Finset WeilData Space ComplexConjugate stdLattice Heisenberg ThetaTori
  Fock

variable {E n : Type} [Field E] [CMType E] [WeilData E] (γ : n → E)

noncomputable def realImage (p : InfinitePlace E × n) : ℂ := realCoord (toAdele ∘ γ) p

lemma denseRange_finiteImage : DenseRange (α := n → E) finiteImage := by sorry

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

lemma exists_finiteImage_approx {V : Space E n ε} {F : 𝒮 V} (hF : F ∈ V.finitePart) (x : n → 𝔸f E) :
    ∃ γ : n → E,
      finiteImage γ - x ∈ stdLattice E n ∧ V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F := by sorry

lemma vecAtPoint_eq_adelicSum (V : Space E n ε) [V.IsStd] :
    V.vecAtPoint γ = (adelicSum E ε).equiv (realImage γ, finiteImage γ) := by sorry

lemma entireTheta_translate_finiteImage (V : Space E n ε)
    {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) [V.IsStd] (f : 𝒮 V) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) f) = thetaShift B (-realImage γ) (entireTheta f) := by sorry

omit [Fintype n] [DecidableEq n] in
lemma realImage_smul_apply (c : E) (p : InfinitePlace E × n) :
    realImage (c • γ) p = Φ p.1 c * realImage γ p := by sorry

omit [Fintype n] [DecidableEq n] in
lemma finiteImage_smul_apply (c : E) (j : n) :
    finiteImage (c • γ) j = algebraMap E (𝔸f E) c * finiteImage γ j := by sorry

lemma semichar_finiteImage {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (WeilData.traceOne : E)) * u x)
    {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) :
    semichar (finiteImage γ) = (canonicalMultiplier B b (-realImage γ))⁻¹ := by sorry

end New

end
