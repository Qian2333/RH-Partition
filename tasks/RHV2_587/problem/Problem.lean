import Lib.SiegelWeil.SingularForms.UnimodularCoefficients
import Lib.SiegelWeil.Tower.LineTerms
import Lib.SiegelWeil.Tower.PrincipalIdeles
import Lib.Weil.DualPair.ThetaIntegrals

noncomputable section

namespace New.Exchange

open Matrix MeasureTheory Measure Units MulAction Space Splitting Submodule Pointwise Function Equiv
  WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  (a b : AutChar E)

abbrev radicalMeasure : Measure (Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :=
  (ratMatrices E n Unit).quotMeasure.prod (ratMatrices E Unit Unit).quotMeasure

open scoped Classical in

def constTermAt (x : Matrix r Unit E) (f : 𝒮 (W'.hom V)) : ℂ :=
  if xᴴ * V.J * x = 0 then
    ⨍ y : Matrix n Unit (𝔸 E), A.thetaTerm V 1 1 f (lineRadical A (y, 0)) x 1
      ∂(ratMatrices E n Unit).quotMeasure
  else 0

lemma thetaTerm_lineRadical (x : Matrix r Unit E) (f : 𝒮 (W'.hom V))
    (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :
    A.thetaTerm V a b f (lineRadical A q) x 1 =
      (stdAddChar E (q.2 * (xᴴ * V.J * x).map toAdele).trace : ℂ) *
        A.homSlice V (V.x⁻¹.val * x.map toAdele) f
          (matrixToVec (V.x⁻¹.val * x.map toAdele * (W.x⁻¹.val * q.1)ᴴ * stdForm E s)) := by sorry

lemma constTermAt_eq_integral (x : Matrix r Unit E) (f : 𝒮 (W'.hom V)) :
    constTermAt A x f = ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      A.thetaTerm V a b f (lineRadical A q) x 1 ∂radicalMeasure := by sorry

lemma hasSum_constTermAt {f : 𝒮 (W'.hom V)} :
    HasSum (fun x : r → E ↦ constTermAt A (replicateCol Unit x) f)
      (∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        pairTheta W' V a b f (lineRadical A q, 1) ∂radicalMeasure) := by sorry

lemma constTermAt_zero (f : 𝒮 (W'.hom V)) :
    constTermAt A 0 f = θ (W.hom V) (A.homSlice V 0 f) := by sorry

lemma constTermAt_smul_k {ξ : E} (hξ : ξ ≠ 0) {f : 𝒮 (W'.hom V')} :
    constTermAt A (ξ • X.k) f = θ (W.hom V) (lineTerm A X true (toAdele ξ) f) := by sorry

lemma integral_thetaIntegral_lineRadical {f : 𝒮 (W'.hom V)} (hf : IsTargetBounded W' V f)
    (g : G E s') :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        thetaIntegral W' V a b f (lineRadical A q * g) ∂radicalMeasure =
      ∫ h : G E t, ∑' x : r → E, constTermAt A (replicateCol Unit x) (pairWeil W' V a b (g, h) f)
        ∂V.quotMeasure := by sorry

abbrev RadicalCoord (E r : Type) [Field E] [CMType E] : Type :=
  Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))

def hermitianPart (b : Matrix Unit Unit (𝔸 E)) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
  ⟨_, .add_star_self (toAdele (2⁻¹ : E) • b)⟩

def radicalPoint (p : RadicalCoord E r) : G E t' := X.radicalElement p.1 p.2.val

omit [WeilData E] in
lemma coe_hermitianPart (b : Matrix Unit Unit (𝔸 E)) :
    (hermitianPart b).val = toAdele (2⁻¹ : E) • (b + bᴴ) := by sorry

seal Finset.sum in

lemma radicalPoint_hermitianPart (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    radicalPoint X (c, hermitianPart b) = X.radicalElement c b := by sorry

lemma isClosedEmbedding_radicalPoint : Topology.IsClosedEmbedding (radicalPoint X) := by sorry

lemma radicalPoint_mul (x q : RadicalCoord E r) :
    radicalPoint X x * radicalPoint X q = radicalPoint X
      (x.1 + q.1, x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * q.1) + q.2) := by sorry

def radicalSubgroup : Subgroup (G E t') :=
  Subgroup.ofDiv (Set.range (radicalPoint X)) (Set.range_nonempty (radicalPoint X)) <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [radicalPoint, radicalPoint, radicalElement_inv, radicalElement_mul]
    exact ⟨_, radicalPoint_hermitianPart X _ _⟩

lemma mem_radicalSubgroup_iff (g : G E t') :
    g ∈ radicalSubgroup X ↔
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)), X.radicalElement c b = g := by sorry

lemma radicalElement_mem_radicalSubgroup (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    X.radicalElement c b ∈ radicalSubgroup X := by sorry

lemma isClosed_radicalSubgroup : IsClosed (radicalSubgroup X : Set (G E t')) := by sorry

def radicalHomeomorph : RadicalCoord E r ≃ₜ radicalSubgroup X :=
  (isClosedEmbedding_radicalPoint X).toHomeomorph

def radicalHaar : Measure (radicalSubgroup X) :=
  (volume.prod addHaar).map (radicalHomeomorph X)

instance isHaarMeasure_radicalHaar : IsHaarMeasure (radicalHaar X) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.3", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.6", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.9", "r", "r'", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.28", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.31", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.34", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.3291458032._hygCtx._hyg.37", "t", "t'", "V", "V'", "X"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma lintegral_radicalHaar (f : G E t' → ENNReal) :
    ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X =
      ∫⁻ q : RadicalCoord E r, f (radicalPoint X q) ∂volume.prod addHaar := by sorry

lemma lintegral_radicalHaar_conj_lineLevi (p : (𝔸 E)ˣ × G E t) (f : G E t' → ENNReal)
    (hf : Measurable f) :
    ∫⁻ n : radicalSubgroup X, f (lineLevi X p * n * (lineLevi X p)⁻¹) ∂radicalHaar X =
      ENNReal.ofReal (ideleAbs p.1 ^ (Fintype.card r + 1)) *
        ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma eq_one_of_levi_mem_radical {p : (𝔸 E)ˣ × G E t}
    (hp : lineLevi X p ∈ radicalSubgroup X) : p = 1 := by sorry

section

omit [WeilData E]

lemma lintegral_levi_unfold (f : (𝔸 E)ˣ × G E t → ENNReal) (hf : Measurable f) :
    ∫⁻ m : (𝔸 E)ˣ × G E t, f m ∂(haar.prod volume) =
      ∫⁻ m : (𝔸 E)ˣ × G E t, ∑' d : principalAdeleUnits E × V.Γ,
        f (Prod.map (principalAdeleUnits E).subtype V.Γ.subtype d * m)
        ∂((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure := by sorry

def splittingLine : Submodule E (r' → E) := E ∙ X.k.col ()

def lineStabilizer : Subgroup (G E t') :=
  (stabilizer (U V'.J) (splittingLine X)).map V'.ratEmbed

lemma mem_lineStabilizer_iff (g : G E t') :
    g ∈ lineStabilizer X ↔
      g ∈ V'.Γ ∧ ∃ ξ : Eˣ, X.ActsOnFrame g (scalar Unit (toAdele ξ.val)) := by sorry

instance : DiscreteTopology (lineStabilizer X) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.3", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.6", "r", "r'", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.28", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.31", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.34", "inst._@.Lib.SiegelWeil.Tower.ConstantTerm.1857571367._hygCtx._hyg.37", "t", "t'", "V", "V'", "X"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

seal Finset.sum Finset.prod Finset.univ in

lemma continuous_lineLevi : Continuous (lineLevi X) := by sorry

end

lemma exists_eq_radicalElement_mul_lineLevi_mul (g : G E t') :
    ∃ (c : Matrix r Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (m : (𝔸 E)ˣ × G E t)
      (κ : maxCompact E t'), g = X.radicalElement c z * lineLevi X m * κ := by sorry

omit [WeilData E] in

lemma lineLevi_mem_lineStabilizer {u : (𝔸 E)ˣ} (hu : u ∈ principalAdeleUnits E) {g₀ : G E t}
    (hg₀ : g₀ ∈ V.Γ) : lineLevi X (u, g₀) ∈ lineStabilizer X := by sorry

lemma exists_radicalElement_eq_mul_lineLevi {g : G E t'} (hg : g ∈ lineStabilizer X) :
    ∃ u ∈ principalAdeleUnits E, ∃ g₀ ∈ V.Γ,
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)),
        X.radicalElement c b = g * lineLevi X (u, g₀) := by sorry

lemma isCocompact_lineStabilizer_subgroupOf :
    ((lineStabilizer X).subgroupOf (radicalSubgroup X)).IsCocompact := by sorry

lemma exists_integral_lineStabilizer :
    ∃ c ≠ (0 : ℝ), ∀ F : G E t' → ℂ, Measurable F →
      (∀ (x : Matrix r Unit (𝔸 E)) (y : Matrix Unit Unit (𝔸 E)) (h : G E t'),
        F (X.radicalElement x y * h) = F h) →
      (lineStabilizer X).FixesLeft F →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * F (lineLevi X (u, h) * κ)
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      Integrable Θ ν →
        Integrable F ((lineStabilizer X).quotMeasure volume) ∧
        ∫ h : G E t', F h ∂(lineStabilizer X).quotMeasure volume = c * integral ν Θ := by sorry

section Lines

variable (f : 𝒮 (W'.hom V')) (g : G E s')

def lineSum (y : Submodule E (r' → E)) (h : G E t') : ℂ :=
  ∑' x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
    constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f)

lemma lineSum_splittingLine (h : G E t') :
    lineSum A a b f g (splittingLine X) h =
      ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (pairWeil W' V' a b (g, h) f)) := by sorry

lemma lineSum_smul (γ : U V'.J) (y : Submodule E (r' → E)) (h : G E t') :
    lineSum A a b f g (γ • y) (V'.ratEmbed γ * h) = lineSum A a b f g y h := by sorry

lemma measurable_lineSum (y : Submodule E (r' → E)) : Measurable (lineSum A a b f g y) := by sorry

lemma lineTerm_pairWeil_radicalElement (ξ : 𝔸 E) (x : Matrix r Unit (𝔸 E))
    (y : Matrix Unit Unit (𝔸 E)) :
    lineTerm A X true ξ (pairWeil W' V' a b (1, X.radicalElement x y) f) =
      lineTerm A X true ξ f := by sorry

lemma splittingLine_mem_orbit {h : G E t'}
    (h_zero : constTermAt A 0 (pairWeil W' V' a b (g, h) f) = 0) {y : Submodule E (r' → E)}
    (hy : lineSum A a b f g y h ≠ 0) : splittingLine X ∈ orbit (U V'.J) y := by sorry

end Lines

lemma exists_unfold_constant_term :
    ∃ c ≠ (0 : ℝ), ∀ (a b : AutChar E) (f : 𝒮 (W'.hom V')) (g : G E s'),
      let F (h : G E t') : 𝒮 (W'.hom V') := pairWeil W' V' a b (g, h) f
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * ∑' ξ : Eˣ,
          θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (F (lineLevi X (u, h) * κ)))
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      (∀ h : G E t', constTermAt A 0 (F h) = 0) → Integrable Θ ν →
        ∫ h : G E t', ∑' x : r' → E, constTermAt A (replicateCol Unit x) (F h) ∂V'.quotMeasure =
          c * integral ν Θ := by sorry

end New.Exchange

end
