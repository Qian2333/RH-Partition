import Lib.Adelic.Unitary.GramMatrix

namespace New

open NumberField Topology U

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

lemma G.isClosedEmbedding_adeleMatrix : IsClosedEmbedding
  (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by sorry

lemma G.ext_adeleMatrix {g g' : G E s} (h : g.adeleMatrix = g'.adeleMatrix) : g = g' := by sorry

lemma G.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → G E s} :
    Continuous f ↔ Continuous fun x : X ↦ (f x).adeleMatrix := by sorry

instance {E : Type*} [Field E] [CMType E] (W : Space E n 1) : DiscreteTopology W.Γf := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.Adelic.Unitary.WeakApproximation.4044495917._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.WeakApproximation.4044495917._hygCtx._hyg.16", "E", "inst._@.Lib.Adelic.Unitary.WeakApproximation.4044495917._hygCtx._hyg.28", "inst._@.Lib.Adelic.Unitary.WeakApproximation.4044495917._hygCtx._hyg.31", "W"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

namespace New.Space

open Matrix Topology Filter G Exchange Function Gf RingHom Algebra

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

instance : Infinite (unitary E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.WeakApproximation.2417604522._hygCtx._hyg.4", "inst._@.Lib.Adelic.Unitary.WeakApproximation.2417604522._hygCtx._hyg.7"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

noncomputable def _root_.New.cayleyTransform {K : Type*} [Field K] (A : Matrix n n K) :
    Matrix n n K :=
  (1 - A) * (1 + A)⁻¹

lemma _root_.New.cayleyTransform_cayleyTransform {K : Type*} [Field K] (h_two : (2 : K) ≠ 0)
    {A : Matrix n n K} (hA : (1 + A).det ≠ 0) :
    (1 + cayleyTransform A).det ≠ 0 ∧ cayleyTransform (cayleyTransform A) = A := by sorry

lemma _root_.New.cayleyTransform_eq_inv_mul {K : Type*} [Field K] (A : Matrix n n K) :
    cayleyTransform A = (1 + A)⁻¹ * (1 - A) := by sorry

lemma _root_.New.cayleyTransform_mul_eq_neg {K : Type*} [Field K] {A B J : Matrix n n K}
    (h_gram : B * J * A = J) (hJ : J.det ≠ 0) (hA : (1 + A).det ≠ 0) :
    (1 + B).det ≠ 0 ∧ cayleyTransform B * J = -(J * cayleyTransform A) := by sorry

lemma _root_.New.map_nonsing_inv {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix n n K) : A⁻¹.map φ = (A.map φ)⁻¹ := by sorry

lemma _root_.New.cayleyTransform_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix n n K) : (cayleyTransform A).map φ = cayleyTransform (A.map φ) := by sorry

lemma _root_.New.continuousAt_cayleyTransform {K : Type*} [NormedField K] {A : Matrix n n K}
    (hA : (1 + A).det ≠ 0) : ContinuousAt cayleyTransform A := by sorry

noncomputable def formSkewPart (C : Matrix n n E) : Matrix n n E :=
  (2 : E)⁻¹ • (C - V.J⁻¹ * Cᴴ * V.J)

lemma conjTranspose_formSkewPart_mul (C : Matrix n n E) :
    (V.formSkewPart C)ᴴ * V.J = -(V.J * V.formSkewPart C) := by sorry

lemma smul_cayleyTransform_isometry (c : unitary E) {u : Matrix n n E}
    (hu : uᴴ * V.J = -(V.J * u)) (h_det : (1 + u).det ≠ 0) :
    (c.1⁻¹ • cayleyTransform u)ᴴ * V.J * (c.1⁻¹ • cayleyTransform u) = V.J := by sorry

open scoped Classical in

noncomputable def cayleyMap (c : unitary E) (A : Matrix n n E) : G E s :=
  let u : Matrix n n E := V.formSkewPart (cayleyTransform (c.1 • A))
  V.ratEmbed (if h : (1 + u).det ≠ 0 then
    U.of V.isUnit_J (c.1⁻¹ • cayleyTransform u)
      (V.smul_cayleyTransform_isometry c (V.conjTranspose_formSkewPart_mul _) h)
  else 1)

lemma eventually_tendsto_cayleyMap (g : G E s) (e : 𝔸 E) {K : Type*} [NormedField K]
    (f : 𝔸 E →+* K) (hf : Continuous f) (hf_zero : f e = 0 ∧ f (star e) = 0) :
    ∀ᶠ c : unitary E in cofinite,
      Tendsto (fun p : Matrix n n E × Matrix n n (𝔸 E) ↦ (V.cayleyMap c p.1).adeleMatrix.map f)
        (comap (fun p : Matrix n n E × Matrix n n (𝔸 E) ↦ p.1.map toAdele + e • p.2)
          (𝓝 (V.toRatCoords g)))
        (𝓝 (g.adeleMatrix.map f)) := by sorry

lemma _root_.New.idem_mul_eq_sum_singleAdele {T : Set (FinPlace E)} (hT : T.Finite) (y : 𝔸f E) :
    idem T * y = ∑ w ∈ hT.toFinset, singleAdele w (evalAt w y) := by sorry

lemma _root_.New.G.tendsto_componentOn {S : Set (FinPlace E)} (hS : S.Finite) {ι : Type*}
    {l : Filter ι} {x : ι → G E s} {g : G E s}
    (h_inf : ∀ w : NumberField.InfinitePlace E,
      Tendsto (fun i : ι ↦ (x i).adeleMatrix.map fun a : 𝔸 E ↦ a.1 w) l
        (𝓝 (g.adeleMatrix.map fun a : 𝔸 E ↦ a.1 w)))
    (h_fin : ∀ w ∈ S.conjClosure,
      Tendsto (fun i : ι ↦ (x i).adeleMatrix.map fun a : 𝔸 E ↦ evalAt w a.2) l
        (𝓝 (g.adeleMatrix.map fun a : 𝔸 E ↦ evalAt w a.2))) :
    Tendsto (fun i : ι ↦ ((x i).1, componentOn n S (x i).2) : ι → G E s) l
      (𝓝 (g.1, componentOn n S g.2)) := by sorry

lemma weak_approximation {S : Set (FinPlace E)} (hS : S.Finite) :
    DenseRange fun p : V.Γ × trivialOn n S ↦ (p.1 : G E s) * (1, (p.2 : Gf E n)) := by sorry

end New.Space
