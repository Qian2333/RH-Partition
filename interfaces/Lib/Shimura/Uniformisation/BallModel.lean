import Lib.Shimura.ThetaModuli.PELThetaTori
import Lib.Shimura.Transfer.MarkedPairs

noncomputable section

section PeriodSignature

open Pi ComplexOrder New.Variety

lemma New.ThetaTori.PeriodMap.isSignedFrameFor {E : Type} [Field E] [CMBase E] {V : Type}
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : PeriodMap D g ℓ V) :
    IsSignedFrameFor g ℓ x.formMatrix := by sorry

end PeriodSignature

namespace New.Variety

open ThetaTori PeriodMap IsAppellHumbert

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

structure AnalyticFamily (D : PEL E) where

  domain : TopologicalSpace.Opens (BallBase D.Index)

  isConnected : IsConnected domain.1

  frame : GL D.Index (𝔸f E)

  reflection : BallBase D.Index → Matrix D.Index D.Index ℂ

  torus (b : BallBase D.Index) : ThetaTorus D frame (reflection b) (BallFibre E D.Index)

  analyticAt : ∀ b₀ ∈ domain, ∀ w : RealVectors E D.Index, AnalyticAt ℂ (torus · |>.realEquiv w) b₀

  eq_zero_of_linear : ∀ b ∈ domain, ∀ v : BallBase D.Index,
    let d (y : BallFibre E D.Index) := fderiv ℂ (torus · |>.realEquiv ((torus b).realEquiv.symm y))
      b v
    (∀ y : BallFibre E D.Index, d (Complex.I • y) = Complex.I • d y) → v = 0

  form_const (b' b : BallBase D.Index) :
      (torus b).formMatrix = (torus b').formMatrix ∧
      ∀ w : RealVectors E D.Index, (torus b).automorphyForm ((torus b).realEquiv w) =
        (torus b').automorphyForm ((torus b').realEquiv w)

  re_pos (b : BallBase D.Index) : ∀ u ≠ (0 : BallFibre E D.Index),
    0 < ((torus b).automorphyForm u u).re

attribute [local fun_prop] analyticAt_fst analyticAt_snd ContinuousLinearMap.analyticAt

private lemma eventually_isUnit_of_analyticAt_of_apply_ne_zero {c : BallBase D.Index → ℂ}
    {φ : BallBase D.Index → BallFibre E D.Index → ℂ} {b₀ : BallBase D.Index}
    {w : BallFibre E D.Index}
    (h_an : AnalyticAt ℂ (fun p : BallBase D.Index × BallFibre E D.Index ↦ (c p.1 • φ p.1) p.2)
      (b₀, w))
    (h_ne : (c b₀ • φ b₀) w ≠ 0) :
    ∀ᶠ b : BallBase D.Index in nhds b₀, IsUnit (c b) := by sorry

lemma AnalyticFamily.exists_analytic_thetaCoord (f : AnalyticFamily D) {b₀ : BallBase D.Index}
    (hb₀ : b₀ ∈ f.domain) :
    ∃ c : BallBase D.Index → ℂ,
      (∀ (z : BallFibre E D.Index) (t : D.dualTorsion),
        AnalyticAt ℂ
          (fun p : BallBase D.Index × BallFibre E D.Index ↦
            (c p.1 • fun s : D.dualTorsion ↦ (f.torus p.1).thetaCoord s p.2) t)
          (b₀, z)) ∧
      ∀ᶠ b : BallBase D.Index in nhds b₀, IsUnit (c b) := by sorry

end New.Variety

section BallModel

open Topology Matrix Polynomial ComplexOrder Complex LinearMap Real Fintype Finset

namespace New.Variety

section PeriodsOnTheBall

variable (E : Type)
  {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n] [DecidableEq n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) (H : Matrix n n ℂ)

@[simp]
def ballPeriod : ℂ × BallBase n →ₗ[ℂ] RealVectors E n →ₗ[ℝ] BallFibre E n := by
  apply mk₂' ℂ ℝ fun q w ↦
    ((e.symm q ⬝ᵥ H *ᵥ (w · v₀)) • (1, 0) + q.1 • e (star (w · v₀)) - (e (star (w · v₀))).1 • q,
      fun v ↦ q.1 • (w · v))

  all_goals
    intros
    ext <;> simp [-smul_eq_mul, ← Pi.smul_def, smul_smul, ← Pi.add_def, mulVec_add,
      ← Complex.coe_smul, mulVec_smul] <;> ring

abbrev positiveBall : Set (BallBase n) :=
  {b : BallBase n | 0 < (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))).re}

abbrev formReflection (u : n → ℂ) : Matrix n n ℂ :=
  vecMulVec u ((2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H) - 1

end PeriodsOnTheBall

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

lemma exists_eq_formReflection [DecidableEq n]
    (hH : H.IsHermitian) {J : Matrix n n ℂ} (hHJ : (H * J).PosDef)
    (hJ : IsReflection J) : ∃ u : n → ℂ, 0 < star u ⬝ᵥ H *ᵥ u ∧ J = formReflection H u := by sorry

lemma re_form_lt_of_mem_positiveBall (hH : H.IsHermitian)
    (hneg : ∀ y ≠ (0 : n → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0) {b : BallBase n}
    (hb : b ∈ positiveBall e H) {y : n → ℂ} (hy : y ≠ 0) :
    (star y ⬝ᵥ H *ᵥ y).re < 2 * ((e (star y)).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ y)).re := by sorry

private def ballFormAt (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (v : NumberField.InfinitePlace E) :
    RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index →ₗ[ℂ] ℂ := by
  apply mk₂' ℝ ℂ fun w p ↦ 2 * π * (Φ v D.ξ).im *
    if h : v = v₀ then
      (e (star (w · v))).1 * p.1.1 - e.symm (p.1 - p.1.1 • (1, 0)) ⬝ᵥ H *ᵥ (w · v)
    else star (w · v) ⬝ᵥ β.map (Φ v) *ᵥ p.2 ⟨v, h⟩

  all_goals as_aux_lemma =>
    intros
    split <;> simp [-smul_eq_mul, -Prod.smul_mk, ← Pi.add_def, mulVec_add, ← Complex.coe_smul,
      ← Pi.smul_def, mulVec_smul, smul_smul] <;> ring

private lemma ballFormAt_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E) (b : BallBase D.Index)
    (v : NumberField.InfinitePlace E) (y z : RealVectors E D.Index) :
    ballFormAt e H β v y (ballPeriod E e H (1, b) z) = 2 * π * (Φ v D.ξ).im *
      if v = v₀ then
        (e (star (y · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (z · v)) +
          (e (star (z · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (y · v)) - star (z · v) ⬝ᵥ H *ᵥ (y · v)
      else star (y · v) ⬝ᵥ β.map (Φ v) *ᵥ (z · v) := by sorry

lemma exists_form_along_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ}
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ,
      (∀ b ∈ positiveBall e H, ∀ w ≠ (0 : RealVectors E D.Index),
        0 < (A w (ballPeriod E e H (1, b) w)).re) ∧
      (∀ (b : BallBase D.Index) (y z : RealVectors E D.Index),
        A y (ballPeriod E e H (1, b) z) - A z (ballPeriod E e H (1, b) y) =
          2 * π * Complex.I * polarisationForm D β y z) ∧
      ∀ (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index),
        A (cmEmbedding c • y) (ballPeriod E e H (1, b) z) =
          A y (ballPeriod E e H (1, b) (cmEmbedding (star c) • z)) := by sorry

lemma _root_.Set.Nonempty.exists_retraction {α : Type*} {S : Set α} (hS : S.Nonempty) :
    ∃ r : α → α, (∀ b : α, r b ∈ S) ∧ ∀ b ∈ S, r b = b := by sorry

private lemma injective_of_re_pos {P : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index}
    {A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ}
    (hA : ∀ w ≠ 0, 0 < (A w (P w)).re) : Function.Injective P := by sorry

private lemma re_comp_symm_apply_self_pos {P : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index}
    {Q : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index}
    (hQ : ∀ w : RealVectors E D.Index, Q w = P w)
    {A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ}
    (hA : ∀ w ≠ 0, 0 < (A w (P w)).re) :
    ∀ u ≠ 0, 0 < ((A ∘L Q.symm) u u).re := by sorry

private lemma hasFDerivAt_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (w : RealVectors E D.Index) (b : BallBase D.Index) :
    HasFDerivAt (fun b' : BallBase D.Index ↦ ballPeriod E e H (1, b') w)
      (((ballPeriod E e H).flip w).toContinuousLinearMap ∘L .inr ℂ ℂ (BallBase D.Index)) b := by sorry

lemma finrank_realVectors_eq_finrank_ballFibre :
    Module.finrank ℝ (RealVectors E D.Index) = Module.finrank ℝ (BallFibre E D.Index) := by sorry

private lemma isPeriodMap_formReflection_of_apply_eq_ballPeriod
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {H : Matrix D.Index D.Index ℂ}
    {b : BallBase D.Index} (hx : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0)
    {Q : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index}
    (hQ : ∀ w : RealVectors E D.Index, Q w = ballPeriod E e H (1, b) w) :
    IsPeriodMap (formReflection H (star (e.symm (1, b)))) Q := by sorry

open ThetaTori in

lemma exists_analyticFamily_positiveBall (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ} (hS : IsConnected (positiveBall e H))
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ f : AnalyticFamily D,
      f.domain.carrier = positiveBall e H ∧
      f.frame = g ∧
      ∀ b ∈ f.domain,
        f.reflection b = formReflection H (star (e.symm (1, b))) ∧
        ⇑(f.torus b).realEquiv = ⇑(ballPeriod E e H (1, b)) := by sorry

lemma exists_ball_chart (hH : H.IsHermitian) {u : n → ℂ} {a : ℂ} (ha : star u ⬝ᵥ H *ᵥ u = a)
    (hu : 0 < a) :
    ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      StarConvex ℝ 0 (positiveBall e H) ∧
      (∀ y : n → ℂ, a * (e y).fst = y ⬝ᵥ H *ᵥ u) ∧
      e.symm (1, 0) = star u := by sorry

open scoped Classical in

lemma exists_charpoly_roots_eq_erase [DecidableEq n]
    {K : Type*} [Field K] (ν : K) (Y : Module.End K (K × (n → K)))
    (hY_first : Y (1, 0) = (ν, 0)) (hY_second : ∀ w : n → K, (Y (0, w)).1 = 0) :
    ∃ N : Matrix n n K,
      (∀ x : K × (n → K), Y x = (ν * x.fst, N *ᵥ x.snd)) ∧
        N.charpoly.roots = Y.charpoly.roots.erase ν := by sorry

@[simp]
def AnalyticFamily.ballPoint {ν : ℕ} (f : AnalyticFamily D) (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
    ModuliPoint E D.Index ν :=
  ModuliPoint.mk f.frame (f.reflection p.1) ((f.torus p.1).realEquiv.symm ∘ p.2 + P)
    ⟨(f.torus p.1).formMatrix, (f.torus p.1).isSignedFrameFor⟩ (f.torus p.1).reflection

seal Finset.sum in

def AnalyticFamily.heckeTranslate (f : AnalyticFamily D) (γ : GUPlus E D.Index) :
    AnalyticFamily D := by

  have h_similitude : ∃ c : ℚ, 0 < c ∧ IsFrameFor ((c : E) • 1) γ.val :=
    (mem_GUPlus_iff.1 γ.prop).left
  choose c hc hγ using h_similitude
  exact
    { domain := f.domain
      isConnected := f.isConnected
      frame := f.frame * γ
      reflection := f.reflection
      torus b :=
        let x : ThetaTori.ThetaTorus D f.frame (f.reflection b) (BallFibre E D.Index) :=
          f.torus b
        { formMatrix := (c : E) • x.formMatrix
          realEquiv := x.realEquiv
          automorphyForm := c • x.automorphyForm
          isFrameFor := x.isFrameFor.mul_iff.2 hγ
          isPeriodMap := x.isPeriodMap
          re_symm := by simp [x.re_symm]
          riemannForm_eq := by
            simp [map_rat_smul, x.riemannForm_eq, Rat.smul_def, mul_left_comm, polarisationForm,
              PEL.xi_im_pos_and_re_eq_zero, mul_sum, map_smul', smul_mulVec]
          isPosRiemann := isPosRiemann_of_re_pos (by simpa [hc, Prod.ext_iff] using f.re_pos b)
          reflection := x.reflection
          adjoint := by simpa [hc.ne', ThetaTori.PeriodMap.intAction] using x.adjoint
          exists_std_equiv := x.exists_std_equiv }
      analyticAt := f.analyticAt
      eq_zero_of_linear := f.eq_zero_of_linear
      form_const := by simp [f.form_const 0]
      re_pos := by simpa [hc, Prod.ext_iff] using f.re_pos }

lemma AnalyticFamily.exists_ballPoint_eq {ν : ℕ} (f : AnalyticFamily D)
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {ℓ : Matrix D.Index D.Index ℂ}
    {β : Matrix D.Index D.Index E} (hβ : IsSignedFrameFor f.frame ℓ β)
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ β.map (Φ v₀) *ᵥ y < 0)
    (hU : f.domain.carrier = positiveBall e (β.map (Φ v₀)))
    (hℓ : ∀ b ∈ f.domain, f.reflection b = formReflection (β.map (Φ v₀)) (star (e.symm (1, b))))
    (a : ModuliPoint E D.Index ν) (ha : a.frame = f.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a := by sorry

private def fibreEnd (μ : ℂ) (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ)
    (z : GL D.Index E) (a : E) : Module.End ℂ (BallFibre E D.Index) :=
  ((mulLeft ℂ (Φ v₀ a * μ)).prodMap (star (Φ v₀ a) • N).toLin').prodMap
    (piMap fun v : {v // v ≠ v₀} ↦ (Φ v.val a • z.val.map (Φ v.val)).toLin')

private def ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) :
    Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)) :=
  (star μ⁻¹ • N).toLin'.prodMap (piMap fun i : Fin ν ↦ fibreEnd μ N z (α i))

private lemma det_one_sub_smul_ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) (t : ℂ) :
    LinearMap.det (1 - t • ballEnd μ N z α) =
      (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star μ⁻¹ * r).prod *
        ∏ i : Fin ν, (1 - t * (Φ v₀ (α i : E) * μ)) *
          (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star (Φ v₀ (α i : E)) * r).prod *
          ∏ v : {v // v ≠ v₀},
            ((z.val.charpoly.map (Φ v)).roots.map
              fun r : ℂ ↦ 1 - t * Φ v.val (α i : E) * r).prod := by sorry

private lemma eval_localTerm_eq_mul_det {ν : ℕ} {z : GL D.Index E} {j : D.Index}
    {α : Fin ν → NumberField.RingOfIntegers E} {μ : ℂ}
    {N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ}
    (hz : z.val.charpoly.Separable) (hμ : μ = numberedRoots (Φ v₀) z.val.charpoly j) (hμ_ne : μ ≠ 0)
    (hnorm : ∀ r ∈ (z.val.charpoly.map (Φ v₀)).roots, r * star r = μ * star μ)
    (hN_roots : N.charpoly.roots = (z.val.charpoly.map (star (Φ v₀))).roots.erase (star μ))
    (t : ℂ) :
    (localTerm α z.val.charpoly j).eval t =
      (localTerm α z.val.charpoly j).eval 0 * LinearMap.det (1 - t • ballEnd μ N z α) := by sorry

structure IsBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) (f : AnalyticFamily D) : Prop where

  zero_mem : 0 ∈ f.domain

  ballPoint_zero : f.ballPoint o.markedPoint 0 = o

  exists_ballPoint_eq (a : ModuliPoint E D.Index ν) (ha : a.frame = o.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a

  exists_linear_isLevelIso {g : GUPlus E D.Index} {α : Fin ν → NumberField.RingOfIntegers E}
    {z : GL D.Index E} {j : D.Index} (hz : z.val.charpoly.Separable)
    (h_refl : o.reflection = markedReflection z j)
    (h_iso : (o.act g α).IsLevelIso (levelGU D.Index D.level) z o) :
    ∃ K : Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)),
      (∀ᶠ q in 𝓝 0, ((f.ballPoint o.markedPoint q).act g α).IsLevelIso (levelGU D.Index D.level) z
        (f.ballPoint o.markedPoint (K q))) ∧
      ∀ t : ℂ, (localTerm α z.val.charpoly j).eval t = (localTerm α z.val.charpoly j).eval 0 *
        (1 - t • K).det

theorem exists_isBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) :
    ∃ f : AnalyticFamily D, IsBallFamily o f := by sorry

end New.Variety

end BallModel

end
