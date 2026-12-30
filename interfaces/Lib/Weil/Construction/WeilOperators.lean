import Lib.Weil.Construction.HeisenbergModel

noncomputable section

namespace New.Heisenberg.IsVacuum

open MeasureTheory Heisenberg.Rep ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

def weilOp : Model H →L[ℂ] Model H := B.Δ g • (heisenbergRep.moveBy B g).integrated.flip vacElem

lemma integrated_moveBy_integrated (x v w : Model H) :
    (heisenbergRep.moveBy B g).integrated ((heisenbergRep.moveBy B k).integrated w v) x =
      (heisenbergRep.moveBy B (g * k)).integrated w
        ((heisenbergRep.moveBy B g).integrated v x) := by sorry

lemma map_integrated_moveBy (T : Model H →L[ℂ] ℂ) :
    T ((heisenbergRep.moveBy B g).integrated w v) =
      ∫ y : W, w (g⁻¹ • y) * T (heisenbergOp y v) ∂μ := by sorry

@[simp]
lemma modelInner_vacElem : he.modelInner vacElem v = v 0 := by sorry

lemma integrated_moveBy_vacElem_eq_smul (T : Model H →L[ℂ] Model H)
    (hT_surj : Function.Surjective T)
    (hT_inner : ∀ v w : Model H, modelInner (T v) (T w) = modelInner v w)
    (hT_heis : ∀ (y : W) (w : Model H), T (heisenbergOp y w) = heisenbergOp (g • y) (T w)) :
    (heisenbergRep.moveBy B g).integrated v vacElem = starRingEnd ℂ (T vacElem 0) • T v := by sorry

lemma weilOp_inv_mul_weilOp_mul_weilOp : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h = c g h •
  1 := by sorry

omit [μ.IsAddHaarMeasure] in

lemma norm_integrated_flip_le (R : H.Rep (Model H)) : ‖R.integrated.flip v‖ ≤ ‖v‖ := by sorry

lemma weilOp_one : weilOp B 1 = 1 := by sorry

lemma weilOp_mul (hc_one : ∀ g : G, c g 1 = 1) (h : G) :
    weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by sorry

@[simp]
lemma modelInner_weilOp (hc_one : c g 1 = 1) :
    modelInner (weilOp B g v) (weilOp B g w) = modelInner v w := by sorry

def cocycleRadical (h1 : ∀ g : G, c g 1 = 1) : Subgroup G :=
  have h_assoc (g h k : G) := mul_assoc (weilOp B g) (weilOp B h) (weilOp B k)

  have h_cocycle (g h k : G) : c g h * c (g * h) k = c h k * c g (h * k) := by
    simpa [weilOp_mul, h1, he.apply_zero, mul_assoc g] using
      congr(modelInner (weilOp B (g * h * k) vacElem) ($(h_assoc g h k) vacElem))
  { carrier := {s : G | ∀ g : G, c g s = 1}
    one_mem' := h1
    mul_mem' {s t} hs ht g := by simpa [hs g, ht _] using (h_cocycle g s t).symm
    inv_mem' {s} hs g := by simpa [hs _, h1] using h_cocycle g s⁻¹ s }

def weilRep : G →* Model H →L[ℂ] Model H :=
  MonoidHom.mk ⟨weilOp A, weilOp_one A⟩ (by simp [weilOp_mul])

lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) = modelInner v w := by sorry

attribute [simp] weilOp modelInner_weilRep

lemma weilRep_heisenbergOp :
    weilRep A g (heisenbergOp x v) = heisenbergOp (g • x) (weilRep A g v) := by sorry

lemma weilRep_eq_integral :
    weilRep A g v = A.Δ g • ∫ y : W, v (g⁻¹ • y) • heisenbergOp y vacElem ∂μ := by sorry

lemma weilRep_apply_eq_integral :
    weilRep A g v x = A.Δ g * ∫ y : W, v y * (H.β (g • y) x * e (x - g • y)) ∂μ := by sorry

lemma weilRep_apply_of_vacuum_smul (hg : ∀ y : W, e (g • y) = e y) (x : W) :
    weilRep A g v x = A.Δ g * v (g⁻¹ • x) := by sorry

lemma conj_delta_mul_weilRep_vacElem : starRingEnd ℂ (A.Δ g) * weilRep A g vacElem 0 = 1 := by sorry

lemma norm_weilRep_le : ‖weilRep A g‖ ≤ ‖he.vacElem‖ * ‖A.Δ g‖ := by sorry

@[fun_prop]
lemma continuous_weilRep [FirstCountableTopology G] :
    Continuous ↿(fun (g : G) (v : Model H) ↦ weilRep A g v) := by sorry

attribute [irreducible] weilRep

end New.Heisenberg.IsVacuum

namespace New.Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

structure OrthogonalSum (H : Heisenberg W) (H₁ : Heisenberg W₁) (H₂ : Heisenberg W₂) (e : W → ℂ)
    [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where

  equiv : W₁ × W₂ ≃ₜ+ W

  beta_equiv (x y : W₁ × W₂) : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2

  vac_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

lemma IsVacuum.wiener_bound [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (hu : u 0 ≠ 0)
    (κ : W₁ →ₜ+ W) {g : W₁ → X} (hg : Integrable g μ₁) (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (x : W₁), ‖T (heisenbergOp (z + κ x) u)‖ₑ = ‖g (t z + x)‖ₑ) :
    ∃ B : Set W₁,
      IsCompact B ∧
      ∃ M : NNReal, ∀ {I : Type*} [AddGroup I] (φ : I →+ W₁) (v : Model H),
        ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by sorry

@[local simp]
def Rep.left : H₁.Rep X where
  ρ x := R.ρ (S.equiv (x, 0))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

@[local simp]
def Rep.right : H₂.Rep X where
  ρ x := R.ρ (S.equiv (0, x))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisenbergRep.left S).integrated.flip ∘L (heisenbergRep.right S).integrated.flip vacElem).flip

lemma OrthogonalSum.isVacuum [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] :
    H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by sorry

lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ := by sorry

omit [CompleteSpace X] in
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (f : W → X) :
    ∫ x : W, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ := by sorry

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in

@[local simp]
lemma OrthogonalSum.tmul_apply : S.tmul v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by sorry

open scoped ComplexConjugate in

lemma OrthogonalSum.modelInner_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (v v' : Model H₁) (w w' : Model H₂) :
    modelInner (S.tmul v w) (S.tmul v' w') = modelInner v v' * modelInner w w' := by sorry

lemma OrthogonalSum.norm_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : ‖S.tmul v w‖ = ‖v‖ * ‖w‖ := by sorry

lemma OrthogonalSum.weilRep_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁]
    [DistribMulAction G₁ W₁] [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] (A : H.MultiplierAction μ e G)
    (A₁ : H₁.MultiplierAction μ₁ e₁ G₁) (A₂ : H₂.MultiplierAction μ₂ e₂ G₂) {g : G} {g₁ : G₁}
    {g₂ : G₂} (h_delta_eq : Δ A g = Δ A₁ g₁ * Δ A₂ g₂)
    (h_smul_equiv : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) (v : Model H₁)
    (w : Model H₂) :
    weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) := by sorry

lemma Rep.integrated_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] :
    R.integrated (S.tmul v w) f = (R.left S).integrated v ((R.right S).integrated w f) := by sorry

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in

lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem := by sorry

lemma OrthogonalSum.heisenbergOp_tmul :
    IsVacuum.heisenbergOp x (S.tmul v w) =
      S.tmul (IsVacuum.heisenbergOp (S.equiv.symm x).1 v)
        (IsVacuum.heisenbergOp (S.equiv.symm x).2 w) := by sorry

lemma OrthogonalSum.heisenbergOp_equiv_vacElem (a : W₁) (b : W₂) :
    IsVacuum.heisenbergOp (S.equiv (a, b)) vacElem =
      S.tmul (IsVacuum.heisenbergOp a vacElem) (IsVacuum.heisenbergOp b vacElem) := by sorry

lemma OrthogonalSum.exists_restriction :
    ∃ r : Model H →L[ℂ] Model H₂,
      (∀ (u : Model H) (b : W₂), r u b = u (S.equiv (0, b))) ∧
      ∀ (v : Model H₁) (u : Model H), (heisenbergRep.left S).integrated v u = S.tmul v (r u) := by sorry

end New.Heisenberg

section ModelTransport

open MeasureTheory Measure Complex

namespace New.Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W']
  {H : Heisenberg W} {μ : Measure W} {e : W → ℂ} {H' : Heisenberg W'} {μ' : Measure W'}
  {e' : W' → ℂ} [IsAddHaarMeasure μ] [IsAddHaarMeasure μ'] [he : IsVacuum H μ e]
  [he' : IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ] {φ : W' ≃ₜ+ W}

include he he'

variable (H H') in

lemma measurePreserving_equiv (hφ : ∀ x : W', e (φ x) = e' x) : MeasurePreserving φ μ' μ := by sorry

variable (H H') in

lemma map_integral_eq_integral_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (f : W → ℂ) :
    σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ' := by sorry

omit he in
variable (H' μ') in
omit [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [IsTopologicalAddGroup W'] [BorelSpace W'] [IsAddHaarMeasure μ'] in

lemma map_vacuum_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (x : W') : σ (e (φ x)) = e' x := by sorry

lemma map_integral_and_map_vacuum (_hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) :
    (∀ f : W → ℂ, σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ') ∧
      ∀ x : W', σ (e (φ x)) = e' x := by sorry

variable [SecondCountableTopology W']

noncomputable def transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) : Model H →SL[σ] Model H' :=
  have h_pres : MeasurePreserving φ μ' μ := measurePreserving_equiv H H' hφ
  let σL : ℂ →SL[σ] ℂ := σ.toSemilinearMap.mkContinuous 1 (by simp)
  LinearMap.mkContinuous
    { toFun v :=
        ⟨fun x ↦ σL ((v.1 ∘ φ) x), σL.integrable_comp (h_pres.integrable_comp_of_integrable v.2.1),

          fun x ↦ by
            simpa [σL, map_integral_and_map_vacuum hβ hφ, ← map_sub, hβ] using
              congrArg σ (v.2.2 (φ x))⟩
      map_add' := by aesop
      map_smul' := by aesop }
    1 fun v ↦ by

      refine le_of_eq ?_
      rw [norm_eq_integral_norm, norm_eq_integral_norm, one_mul,
        ← h_pres.integral_comp φ.measurableEmbedding]
      exact integral_congr_ae (.of_forall fun _ ↦ RingHomIsometric.norm_map)

@[simp]
lemma transport_apply (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) (x : W') :
    transport hβ hφ v x = σ (v (φ x)) := by sorry

lemma norm_transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) : ‖transport hβ hφ v‖ = ‖v‖ := by sorry

end New.Heisenberg.IsVacuum

end ModelTransport

end
