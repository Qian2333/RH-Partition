import Lib.SiegelWeil.SingularForms.CentreCoefficients
import Lib.Weil.DualPair.FiniteAction
import Lib.Weil.DualPair.KernelDecay
import Lib.Weil.DualPair.MixedModel

namespace New.Space.Splitting

open Complex Matrix ENNReal ContinuousLinearMap

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₀ p : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₀ : n₀ → ℤˣ}
  {S : Space E n s} {S₀ : Space E n₀ s₀} (D : S.Splitting S₀ p) (T : Space E n' s')
  (a b : AutChar E) (f : 𝒮 (S.hom T)) (g : G E s) (γ : U T.J) (x : Matrix n' p E) (h : G E s')

noncomputable def thetaTerm : ℂ :=
  θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) (pairWeil S T a b (g, h) f))

abbrev HasIntegrableTerms (y : G E s' → ℂ := fun _ : G E s' ↦ 1) : Prop :=
  ∫⁻ h : G E s', ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x h * y h‖ₑ ∂T.quotMeasure < ⊤

lemma thetaTerm_ratEmbed_mul :
    D.thetaTerm T a b f g ((γ : Matrix n' n' E) * x) (T.ratEmbed γ * h) =
      D.thetaTerm T a b f g x h := by sorry

open scoped Matrix.Norms.L2Operator in

lemma _root_.New.exists_mem_norm_pairWeil_le_mul_height_pow (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) (g : G E s) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ h : G E s', ∃ γ ∈ T.Γ,
      ‖pairWeil S T a b (g, γ * h)‖ ≤ C * T.height h ^ B := by sorry

lemma exists_tsum_thetaTerm_le :
    ∃ (C : ℝ) (B : ℕ), ∀ (f : 𝒮 (S.hom T)) (h : G E s'),
      ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x h‖ₑ ≤
        ENNReal.ofReal (|C| * ‖f‖ * T.height h ^ B) := by sorry

lemma theta_homSlice_rho_ratMap {y : Matrix n' n E} (hy : y * D.k = 0) :
    θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele)
        (ϱ (S.hom T) (matrixToVec (T.ratMap S y)) f)) =
      θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) f) := by sorry

lemma theta_homSlice_rho_ratMap_frame (c : E) (z : Matrix n' (p ⊕ n₀) E) :
    θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele)
        (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * (c • D.k.fromCols D.i)ᴴ * S.J))) f)) =
      θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) f) := by sorry

omit [WeilData E] in

lemma _root_.New.Space.exists_smul_col_mem_latticeBall {q : Type} [Fintype q] (c : Matrix n q E) :
    ∃ (d : ℕ) (Z : ℝ), d ≠ 0 ∧ ∀ j : q, ((d : E) • c).col j ∈ (S.move g).latticeBall Z := by sorry

omit [WeilData E] in

lemma _root_.New.Space.coordMatrix_mul_natCast_smul_ne_zero {q : Type} [Fintype q] [DecidableEq q]
    {R : Type*} [CommRing R] [Nontrivial R] (φ : 𝔸f E →+* R) {x : Matrix n' Unit E} (hx : x ≠ 0)
    (k : G E s') {g : G E s} {c : Matrix n q E} {d : ℕ} (hd : d ≠ 0) {y : n' × n → 𝔸f E}
    (hy : HasLeftInv ((vecToMatrix y * (S.coordMatrix g c).map Prod.snd).map φ)ᵀ) :
    ((T.coordMatrix k x).map Prod.snd)ᴴ *
      (vecToMatrix y * (S.coordMatrix g ((d : E) • c)).map Prod.snd) ≠ 0 := by sorry

lemma exists_tsum_thetaTerm_schrodingerOp_le {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    {v : Fock.fockSpace (realSigns E (homSigns s s'))} {R : Type*} [CommRing R] [Nontrivial R]
    (φ : 𝔸f E →+* R) (hv : Exchange.IsSchwartzVector v) {g : G E s}
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 →
      HasLeftInv ((vecToMatrix y * (S.coordMatrix g (D.k.fromCols D.i)).map Prod.snd).map φ)ᵀ) :
    ∃ C : NNReal, ∀ k : G E s',
      ∑' x : Matrix n' p E, ‖D.thetaTerm T a b
        (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T)))) g x k‖ₑ ≤ C := by sorry

lemma hasIntegrableTerms_integrated_schrodingerOp {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    {v : Fock.fockSpace (realSigns E (homSigns s s'))} {R : Type*} [CommRing R] [Nontrivial R]
    (φ : 𝔸f E →+* R) (hv : Exchange.IsSchwartzVector v) {g : G E s}
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 →
      HasLeftInv ((vecToMatrix y * (S.coordMatrix g (D.k.fromCols D.i)).map Prod.snd).map φ)ᵀ) :
    D.HasIntegrableTerms T a b (integrated (S.hom T) v
      (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
      g := by sorry

end New.Space.Splitting

namespace New.Exchange

open Matrix MeasureTheory Space CompactlyCoherentSpace

variable {E : Type} {n n' : Type} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s) (T : Space E n' s')

  {v : Fock.fockSpace (realSigns E (homSigns s s'))} [SemilocalField F]
  {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ} {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)}
  (𝔠 : SplitTameChar E μ)

section

omit [WeilData E]

lemma map_evalPlaces_eq_atPlaces {P : Finset (FinPlace E)} (g : Gf E n) :
    g.val.val.map (evalPlaces P) = (atPlaces P g).val := by sorry

lemma transpose_map_star_eq_atPlaces_inv {P : Finset (FinPlace E)} (g : Gf E n) :
    (g.val.val.map ((evalPlaces P).comp (starRingEnd (𝔸f E))))ᵀ = (atPlaces P g⁻¹).val := by sorry

lemma atPlaces_star {P : Finset (FinPlace E)} (g : Gf E n) :
    (g.val.val.map ((evalPlaces P).comp (starRingEnd (𝔸f E))))ᵀ = (atPlaces P g⁻¹).val ∧
    g.val.val.map (evalPlaces P) = (atPlaces P g).val := by sorry

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in

lemma ReadsAt.isSchwartzBruhat (h_read : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U) :
    IsSchwartzBruhat A fun x : n' × n → 𝔸f E ↦ φ ((vecToMatrix x).map π) := by sorry

end

noncomputable abbrev thetaLarge
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s'))))
    (Φ : Matrix n' n (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral S T (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
    (localDatum S T v Φ 𝔠.readsAt)

def IsTargetBounded (f : 𝒮 (S.hom T)) : Prop :=
  ∃ (B : ℕ) (C : ℝ), ∀ (α β : AutChar E) (g : G E s) (h : G E s'),
    ‖pairTheta S T α β f (g, h)‖ ≤ C * S.height g ^ B

lemma exists_linear_thetaIntegral (α β : AutChar E) :
    ∃ Λ : 𝒮 (S.hom T) →ₗ[ℂ] G E s → ℂ, ∀ {f : 𝒮 (S.hom T)}, IsTargetBounded S T f →
      Λ f = thetaIntegral S T α β f := by sorry

instance : Nontrivial (LocProd 𝔠.ramifiedPlaces) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.DualPair.ThetaIntegrals.3562159033._hygCtx._hyg.6", "inst._@.Lib.Weil.DualPair.ThetaIntegrals.3562159033._hygCtx._hyg.9", "μ", "𝔠"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {S T} {α β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

lemma ReadsAt.pairWeil_localDatum_of_mem_stdLevel (r : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U)
    (hg : g ∈ stdLevel E n) (hh : h ∈ stdLevel E n') :
    pairWeil S T α β (g, h) (localDatum S T v φ r) =
      (α.val (detFin s' h) * (β.val (detFin s g))⁻¹).val •
        localDatum S T v (fun x : Matrix n' n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π))
          r := by sorry

lemma thetaIntegral_pairWeil (p : G E s × G E s') (g : G E s) :
    thetaIntegral S T α β (pairWeil S T α β p f) g = thetaIntegral S T α β f (g * p.1) := by sorry

lemma IsTargetBounded.isAutFunction_thetaIntegral (hf : IsTargetBounded S T f) :
    IsAutFunction S (thetaIntegral S T α β f) := by sorry

lemma ReadsAt.isTargetBounded (r : ReadsAt A π) [Nontrivial F] (hv : IsSchwartzVector v)
    (hφ : φ ∈ schwartzBruhat fun x : Matrix n' n F ↦ HasLeftInv xᵀ) :
    IsTargetBounded S T (localDatum S T v φ r) := by sorry

end New.Exchange
