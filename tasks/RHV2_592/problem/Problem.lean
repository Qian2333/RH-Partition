import Lib.Adelic.QuotientMeasure.UnfoldingInStages
import Lib.SiegelWeil.SingularForms.UnimodularCoefficients
import Lib.Weil.DualPair.ThetaIntegrals

namespace New.SiegelWeil

open Space Fock

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

def DescentsVanish (W : Space E n s) (V : Space E m t) (a : AutChar E) (S : Set (FinPlace E))
    (Y : G E t → ℂ) : Prop :=
  ∀ f : 𝒮 (W.hom V), projOn (W.hom V) S f = f → lift (pairThetaKer W V a 1).swap f Y = 0

variable {W : Space E n s} {a : AutChar E}

lemma DescentsVanish.comp_mul_right {V : Space E m t} {S : Set (FinPlace E)} {Y : G E t → ℂ}
    (h_vanish : DescentsVanish W V a S Y) (hY : V.IsAutomorphic Y) {h₀ : G E t}
    (hh₀ : ∀ w ∈ S, h₀.2.atPlace w ∈ localIntGL m w) :
    DescentsVanish W V a S fun h : G E t ↦ Y (h * h₀) := by sorry

lemma DescentsVanish.of_schrodingerOp {V : Space E m 1} {A : Set (FinPlace E)}
    (hA : A.IsConjDisjoint) {Y : G E 1 → ℂ} (hY : V.IsAutomorphic Y)
    (h_special : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
      (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ],
      lift (pairThetaKer W V a 1).swap
        (integrated (W.hom V) (polyVector (realSigns E (homSigns s 1)) P)
          (schrodingerOp (W.hom V) A Ψ (vacElem (W.hom V)))) Y = 0) :
    DescentsVanish W V a A.conjClosureᶜ Y := by sorry

end New.SiegelWeil

namespace New.Space.Splitting

open Matrix MeasureTheory

instance (priority := low) {m p M R : Type*} [Monoid M] [MulAction M (m → R)] :
    MulAction M (Matrix m p R) :=
  (Equiv.piComm _).mulAction M

lemma _root_.New.U.smul_matrix_eq_mul {m p E : Type*} [CommRing E] [StarRing E] [Fintype m]
    [DecidableEq m] {J : Matrix m m E} (γ : U J) (x : Matrix m p E) :
    γ • x = (γ : Matrix m m E) * x := by sorry

section Stabilizer

variable {E m p : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {t : m → ℤˣ} {V : Space E m t}

noncomputable def _root_.New.Space.ratStabilizer (V : Space E m t) (x : Matrix m p E) :
    Subgroup (G E t) :=
  (MulAction.stabilizer (U V.J) x).map V.ratEmbed

lemma _root_.New.Space.mem_ratStabilizer {x : Matrix m p E} {k : G E t} :
    k ∈ V.ratStabilizer x ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x = x ∧ V.ratEmbed γ = k := by sorry

instance (x : Matrix m p E) : DiscreteTopology (V.ratStabilizer x) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "m", "p", "inst._@.Lib.Weil.Periods.DescentVanishing.2129327873._hygCtx._hyg.5", "inst._@.Lib.Weil.Periods.DescentVanishing.2129327873._hygCtx._hyg.8", "inst._@.Lib.Weil.Periods.DescentVanishing.2129327873._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.DescentVanishing.2129327873._hygCtx._hyg.14", "t", "V", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Stabilizer

lemma _root_.New.Space.gram_eq_iff_mem_orbit {E m p : Type} [Field E] [CMType E] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] {t : m → ℤˣ} {V : Space E m t} {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) (z : Matrix m p E) :
    zᴴ * V.J * z = xᴴ * V.J * x ↔ x ∈ MulAction.orbit (U V.J) z := by sorry

variable {E n n₀ m p : Type} [Field E] [CMType E] [H : WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {t : m → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀} (D : W.Splitting W₀ p)
  {V : Space E m t} {a b : AutChar E} {f : 𝒮 (W.hom V)} {g : G E s} {y : G E t → ℂ}

lemma radicalCentre_apply (z : Matrix p p (𝔸 E)) :
    D.radicalCentre z = D.radicalElement 0 (-toAdele (H.j * 2 : E) • z) := by sorry

lemma hasSum_thetaTerm (h : G E t) :
    HasSum (fun x : Matrix m p E ↦ D.thetaTerm V a b f g x h) (pairTheta W V a b f (g, h)) := by sorry

lemma thetaTerm_radicalCentre_mul (z : Matrix p p (𝔸 E)) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f (D.radicalCentre z * g) x h =
      stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace * D.thetaTerm V a b f g x h := by sorry

lemma thetaTerm_mul_ratEmbed_mul (hΓ : V.Γ.FixesLeft y) (γ : U V.J) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f g ((γ : Matrix m m E) * x) (V.ratEmbed γ * h) * y (V.ratEmbed γ * h) =
      D.thetaTerm V a b f g x h * y h := by sorry

lemma fixesLeft_thetaTerm_mul (hΓ : V.Γ.FixesLeft y) (x : Matrix m p E) :
    (V.ratStabilizer x).FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x h * y h := by sorry

lemma integral_pairTheta_radicalCentre_mul (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (z : Matrix p p (𝔸 E)) :
    ∫ h : G E t, pairTheta W V a b f (D.radicalCentre z * g, h) * y h ∂V.quotMeasure =
      ∑' x : Matrix m p E, stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace *
        ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂V.quotMeasure := by sorry

lemma centreCoeff_integral_eq_tsum (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (β : Matrix p p E) :
    D.centreCoeff (H.j • β)
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∑' x : {x : Matrix m p E | xᴴ * V.J * x = β},
        ∫ h : G E t, D.thetaTerm V a b f g (x : Matrix m p E) h * y h ∂V.quotMeasure := by sorry

lemma centreCoeff_eq_integral_ratStabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) :
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x h * y h) (V.ratStabilizer x).quotMeasure ∧
    D.centreCoeff (H.j • (xᴴ * V.J * x))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂(V.ratStabilizer x).quotMeasure := by sorry

lemma centreCoeff_eq_integral_stabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x₀ : Matrix m p E}
    (h_gram : IsUnit (x₀ᴴ * V.J * x₀)) {S : Subgroup (G E t)}
    (hS : ∀ k : G E t, k ∈ S ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x₀ = x₀ ∧ V.ratEmbed γ = k) :
    (S.FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) ∧
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) S.quotMeasure ∧
    D.centreCoeff (H.j • (x₀ᴴ * V.J * x₀))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x₀ h * y h ∂S.quotMeasure := by sorry

end New.Space.Splitting

namespace New.SiegelWeil

open Matrix MeasureTheory Measure WeilData Space Gf Exchange G Splitting Subgroup
  ContinuousMap AddChar

lemma exists_continuousMap_comp_eq {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T4Space X] (p : C(K, X)) (f : C(K, ℂ))
    (h_fibre : ∀ a b : K, p a = p b → f a = f b) :
    ∃ χ : C(X, ℂ), ∀ a : K, χ (p a) = f a := by sorry

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

variable (E) in

noncomputable def firstFrame : Matrix n n₁ (𝔸 E) := (inclMatrix E (o ∘ .inl)).map toAdele

noncomputable def movedFrame (h : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) :=
  h⁻¹.adeleMatrix * firstFrame E o

noncomputable def secondBlock : G E (1 : n₂ → ℤˣ) →* G E (1 : n → ℤˣ) :=
  (blockEmb hs).comp (.inr (G E (1 : n₁ → ℤˣ)) (G E (1 : n₂ → ℤˣ)))

noncomputable def blockPeriod (Y : G E (1 : n → ℤˣ) → ℂ) (h₁ : G E (1 : n₁ → ℤˣ))
    (h : G E (1 : n → ℤˣ)) : ℂ :=
  ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂) * h) ∂(stdSpace E n₂).quotMeasure

noncomputable def frameChar [WeilData E]
    (T : Set (FinPlace E)) (x : Matrix n n₁ (𝔸 E)) (u : n × n₁ → 𝔸 E) :
    Circle :=
  stdAddChar E (invDifferentIdele E * ((1 - idemAdele T.conjClosure) * u ⬝ᵥ matrixToVec x : 𝔸 E))

noncomputable def frameWeight [WeilData E] (x : Matrix n n₁ (𝔸 E)) : ℝ :=
  ‖vacuumFn ((scaleIdele E : 𝔸 E) • matrixToVec x)‖ ^ 2

lemma blockEmb_mul_firstFrame (g : G E (1 : n₁ → ℤˣ) × G E (1 : n₂ → ℤˣ)) :
    (blockEmb hs g).adeleMatrix * firstFrame E o = firstFrame E o * g.1.adeleMatrix := by sorry

lemma mem_range_secondBlock {g : G E (1 : n → ℤˣ)} :
    g ∈ (secondBlock o hs).range ↔ g.adeleMatrix * firstFrame E o = firstFrame E o := by sorry

lemma movedFrame_secondBlock_mul (v : G E (1 : n₂ → ℤˣ)) (h : G E (1 : n → ℤˣ)) :
    movedFrame o (secondBlock o hs v * h) = movedFrame o h := by sorry

lemma comap_Gamma_secondBlock : (stdSpace E n).Γ.comap (secondBlock o hs) = (stdSpace E n₂).Γ := by sorry

lemma blockEmb_eq_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (h₂ : G E (1 : n₂ → ℤˣ)) :
    blockEmb hs (h₁, h₂) = secondBlock o hs h₂ * blockEmb hs (h₁, 1) := by sorry

lemma inv_blockEmb_mul_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (v : G E (1 : n₂ → ℤˣ))
    (g : G E (1 : n → ℤˣ)) :
    (blockEmb hs (h₁, 1))⁻¹ * (secondBlock o hs v * g) =
      secondBlock o hs v * ((blockEmb hs (h₁, 1))⁻¹ * g) := by sorry

omit [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
@[fun_prop] lemma continuous_movedFrame : Continuous (movedFrame (E := E) o) := by sorry

omit [DecidableEq n] [DecidableEq n₁] in
@[fun_prop] lemma continuous_frameChar [WeilData E] (T : Set (FinPlace E)) :
    Continuous (frameChar (n := n) (n₁ := n₁) T) := by sorry

@[fun_prop] lemma continuous_frameWeight [WeilData E] :
    Continuous (frameWeight (E := E) (n := n) (n₁ := n₁)) := by sorry

omit [DecidableEq n] [DecidableEq n₁] in

lemma frameWeight_ne_zero_iff [WeilData E] {x : Matrix n n₁ (𝔸 E)} :
    frameWeight x ≠ 0 ↔ ∀ (a : n) (b : n₁), (x a b).2 ∈ Ô E := by sorry

omit [Fintype n₂] [DecidableEq n₂] in

lemma exists_movedFrame_eq [WeilData E] {h : G E (1 : n → ℤˣ)}
    (h_weight : frameWeight (movedFrame o h) ≠ 0) :
    ∃ γ : G E (1 : n → ℤˣ), γ.2 ∈ stdLevel E n ∧ movedFrame o γ = movedFrame o h := by sorry

lemma smul_eq_of_frameChar_eq [WeilData E] {T : Set (FinPlace E)} {x x' : Matrix n n₁ (𝔸 E)}
    (h_char_eq : frameChar T x = frameChar T x') :
    (1 - idemAdele T.conjClosure) • x = (1 - idemAdele T.conjClosure) • x' := by sorry

noncomputable abbrev blockQuotMeasure : Measure (G E (1 : n → ℤˣ)) :=
  cosetMeasure volume volume (secondBlock (E := E) o hs)

lemma isClosedEmbedding_secondBlock : Topology.IsClosedEmbedding (secondBlock (E := E) o hs) := by sorry

lemma continuous_blockPeriod {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) :
    Continuous (blockPeriod o hs Y h₁) := by sorry

lemma blockPeriod_eq_of_movedFrame_eq {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) {a b : G E (1 : n → ℤˣ)}
    (hab : movedFrame o a = movedFrame o b) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by sorry

lemma mem_map_Gamma_secondBlock (k : G E (1 : n → ℤˣ)) :
    k ∈ (stdSpace E n₂).Γ.map (secondBlock o hs) ↔
      ∃ γ : U (stdSpace E n).J,
        (γ : Matrix n n E) * inclMatrix E (o ∘ .inl) = inclMatrix E (o ∘ .inl) ∧
          (stdSpace E n).ratEmbed γ = k := by sorry

lemma movedFrame_inv_blockEmb_mul (h₁ : G E (1 : n₁ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
    movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g) = g⁻¹.adeleMatrix *
      (firstFrame E o * h₁.adeleMatrix) := by sorry

variable [WeilData E]

lemma hasIntegrableTerms_hyperbolicSplitting_of_isRapid {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY : (stdSpace E n).IsRapid Y) (a : AutChar E)
    (f : 𝒮 ((hyperbolicSpace E n₁).hom (stdSpace E n))) (g : G E (hyperbolicSigns n₁)) :
    (hyperbolicSplitting E n₁).HasIntegrableTerms (stdSpace E n) a 1 f g Y := by sorry

lemma exists_theta_homSlice_eq_mul_frameChar (T : Set (FinPlace E)) (u : n × n₁ → 𝔸 E) :
    let V : Space E n 1 := stdSpace E n
    let A : (hyperbolicSpace E n₁).Splitting (stdSpace E Empty) n₁ := hyperbolicSplitting E n₁
    let f : 𝒮 ((hyperbolicSpace E n₁).hom V) := ((hyperbolicSpace E n₁).hom V).ϱ
      (((A.homSource V).kAdelic * (adaptedHomBasis n₁ V).val) *ᵥ
        (scaleIdele E).val • star ((1 - idemAdele T.conjClosure) • u))
      ((hyperbolicSpace E n₁).hom V).vacElem
    ∃ c ≠ (0 : ℂ), ∀ x : Matrix n n₁ (𝔸 E),
      ((stdSpace E Empty).hom V).θ (A.homSlice V ((scaleIdele E).val • x) f) =
        c * (frameChar T x u * frameWeight x) := by sorry

lemma DescentsVanish.integral_frameChar_eq_zero {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let ν : Measure (G E (1 : n → ℤˣ)) :=
      ((stdSpace E n₂).Γ.map (secondBlock o hs)).quotMeasure
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • Y g) ν ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • Y g ∂ν = 0 := by sorry

lemma DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero {T : Set (FinPlace E)}
    {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y)
    (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let I (g : G E (1 : n → ℤˣ)) : ℂ := blockPeriod o hs Y h₁ ((blockEmb hs (h₁, 1))⁻¹ * g)
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • I g)
        (blockQuotMeasure o hs) ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • I g
        ∂blockQuotMeasure o hs = 0 := by sorry

lemma blockPeriod_eq_of_frameChar_eq {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) {a b : G E (1 : n → ℤˣ)}
    (ha : a.2 ∈ stdLevel E n) (hb : b.2 ∈ stdLevel E n)
    (hab : frameChar T (movedFrame o a) = frameChar T (movedFrame o b)) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by sorry

lemma exists_continuousMap_eq_conj_blockPeriod (o : n₁ ⊕ n₂ ≃ n)
    (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) :
    ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ h : G E (1 : n → ℤˣ),
      frameWeight (movedFrame o h) ≠ 0 →
        χ (frameChar T (movedFrame o h)) = star (blockPeriod o hs Y h₁ h) := by sorry

omit [DecidableEq n] [DecidableEq n₁] in

lemma integral_continuousMap_frameChar_eq_zero {T : Set (FinPlace E)} {Z : Type}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {ν : Measure Z}
    {x : Z → Matrix n n₁ (𝔸 E)} (hx : Continuous x) {w : Z → ℂ}
    (hw_int : ∀ u : n × n₁ → 𝔸 E, Integrable (fun g : Z ↦ frameChar T (x g) u * w g) ν)
    (hw_zero : ∀ u : n × n₁ → 𝔸 E, ∫ g : Z, frameChar T (x g) u * w g ∂ν = 0)
    (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
    Integrable (fun g : Z ↦ χ (frameChar T (x g)) * w g) ν ∧
      ∫ g : Z, χ (frameChar T (x g)) * w g ∂ν = 0 := by sorry

lemma integral_blockEmb_eq_zero_of_descentsVanish {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T))
    (o : n₁ ⊕ n₂ ≃ n) (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (h₁ : G E (1 : n₁ → ℤˣ)) :
    ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂)) ∂(stdSpace E n₂).quotMeasure = 0 := by sorry

end New.SiegelWeil
