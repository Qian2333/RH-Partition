import Lib.DiscreteSeries.Haar.TotalMass
import Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
import Lib.General.Analysis.HolomorphicIntegrals

noncomputable section

namespace New

open Complex Matrix NormedSpace Topology U Norms.L2Operator VectorField ContDiff Ring Module

section

section SmoothMatrixFunctions

variable {n : Type} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (n E) in

def smoothMatrixFunctions : Submodule ℂ (Matrix n n ℂ → E) where
  carrier := {f : Matrix n n ℂ → E | ContDiff ℝ ∞ f}
  add_mem' := ContDiff.add (n := ∞)
  zero_mem' := contDiff_const (n := ∞)
  smul_mem' c _ := ContDiff.const_smul (n := ∞) c

theorem smoothMatrixFunctions.differentiable_coe (f : smoothMatrixFunctions n E) :
    Differentiable ℝ f.val := by sorry

end SmoothMatrixFunctions

open smoothMatrixFunctions IsHermitianInvolution ContinuousLinearMap

section Exponential

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
@[simp]
theorem expU_zero : expU (0 : unitaryLie J) = (1 : U J) := by sorry

@[fun_prop]
theorem U.continuous_mat : Continuous fun g : U J ↦ (g.val.val : Matrix n n ℂ) := by sorry

@[fun_prop]
theorem continuous_expU [IsHermitianInvolution J] : Continuous (expU (J := J)) := by sorry

theorem hasDerivAt_expU (Y : unitaryLie J) (g : U J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val) ((g * expU (t • Y)).val.val * Y) t := by sorry

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

section Action

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev smoothMatrixFunctions.restrictU : smoothMatrixFunctions n E →ₗ[ℂ] USign ε → E :=
  LinearMap.funLeft ℂ E (fun g : USign ε ↦ g.val.val) ∘ₗ (smoothMatrixFunctions n E).subtype

abbrev SmoothU : Submodule ℂ (USign ε → E) := LinearMap.range (restrictU ε E)

section Range

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Type*} [AddCommGroup N] [Module ℂ N]

@[irreducible] def GlModule.onRange (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ X : Matrix n n ℂ, ι.ker ≤ ι.ker.comap (ρ X)) :
    GlModule n ι.range where
  ρ :=
    { toFun X := ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker (ρ X) (h_ker X))
      map_add' X Y := by
        ext y
        obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
        simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image]
      map_smul' c X := by
        ext y
        obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
        simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image] }
  map_bracket X Y := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image, map_bracket]

omit [DecidableEq n] in

theorem GlModule.onRange_apply (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ X : Matrix n n ℂ, ι.ker ≤ ι.ker.comap (ρ X)) (X : Matrix n n ℂ) (x : M) :
    ρ.onRange ι h_ker X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) := by sorry

omit [DecidableEq n] in

theorem GlModule.exists_action_on_range (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ (X : Matrix n n ℂ) (x : M), ι x = 0 → ι (ρ X x) = 0) :
    ∃ σ : GlModule n ι.range, ∀ (X : Matrix n n ℂ) (x : M),
      σ X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) := by sorry

end Range

def unitaryLiePart (X : Matrix n n ℂ) : unitaryLie (signMatrix ε) :=
  ⟨(2⁻¹ : ℝ) • (X - (signMatrix ε)⁻¹ * Xᴴ * signMatrix ε), by
    simp [unitaryLie, isHermitian.inv.eq, isHermitian.eq, mul_assoc, sub_mul, det_ne_zero, mul_sub]⟩

theorem eq_unitaryLiePart_add_I_smul (X : Matrix n n ℂ) :
    X = unitaryLiePart ε X + I • (unitaryLiePart ε (-I • X) : Matrix n n ℂ) := by sorry

def smoothMatrixFunctions.mulRightDeriv (Y : Matrix n n ℂ) : End ℂ (smoothMatrixFunctions n E) where
  toFun f :=
    ⟨fun x ↦ fderiv ℝ f.val x ((mul ℝ (Matrix n n ℂ)).flip Y x),
      (contDiff_infty_iff_fderiv.1 f.property).right.clm_apply
        ((mul ℝ (Matrix n n ℂ)).flip Y).contDiff⟩
  map_add' f g := by
    ext x
    simp [fderiv_add (differentiable_coe f x) (differentiable_coe g x)]
  map_smul' c f := by
    ext x
    simp [fderiv_const_smul (differentiable_coe f x)]

def rightDerivMatrix : GlModule n (smoothMatrixFunctions n E) where
  ρ :=
    { toFun X :=
        mulRightDeriv (n := n) E (unitaryLiePart ε X) +
          I • mulRightDeriv (n := n) E (unitaryLiePart ε (-I • X))
      map_add' X Y := by
        ext f
        simp [mulRightDeriv, unitaryLiePart, smul_sub, mul_add, add_mul, mul_assoc]
        module
      map_smul' := fun ⟨a, b⟩ X ↦ by

        ext f
        simp [mulRightDeriv, unitaryLiePart, mk_eq_add_mul_I, add_smul, smul_sub, mul_smul,
          smul_smul I, @smul_comm ℂ, mul_add, add_mul, mul_assoc]
        module }
  map_bracket X Y := by

    refine .trans ?_ (lie_def ..)
    ext f

    simp +decide [mulRightDeriv, lieBracket, -flip_apply,
      ← fderiv_apply_lieBracket (contDiffAt (n := ∞) f.property)]
    simp [unitaryLiePart, smul_sub, smul_smul I, @smul_comm ℂ, mul_sub, sub_mul, mul_assoc, mul_add,
      add_mul, det_ne_zero]
    module

theorem rightDerivMatrix_apply_apply (X : Matrix n n ℂ) (f : smoothMatrixFunctions n E)
    (x : Matrix n n ℂ) :
    (rightDerivMatrix ε E X f).val x =
      fderiv ℝ f.val x (x * unitaryLiePart ε X) +
        I • fderiv ℝ f.val x (x * unitaryLiePart ε (-I • X)) := by sorry

theorem restrictU_rightDerivMatrix_eq_zero (X : Matrix n n ℂ) (f : smoothMatrixFunctions n E)
    (hf : restrictU ε E f = 0) : restrictU ε E (rightDerivMatrix ε E X f) = 0 := by sorry

def rightDeriv : GlModule n (SmoothU ε E) :=
  (rightDerivMatrix ε E).onRange (restrictU ε E) (restrictU_rightDerivMatrix_eq_zero ε E)

theorem rightDeriv_restrictU (X : Matrix n n ℂ) (F : smoothMatrixFunctions n E) :
    rightDeriv ε E X ((restrictU ε E).rangeRestrict F) =
      (restrictU ε E).rangeRestrict (rightDerivMatrix ε E X F) := by sorry

end Action

section Properties

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[fun_prop] theorem SmoothU.continuous (f : SmoothU ε E) : Continuous f.val := by sorry

theorem hasDerivAt_curve (f : SmoothU ε E) {γ : ℝ → USign ε} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ f.val (γ s)) ((rightDeriv ε E X f).val (γ t)) t := by sorry

theorem hasDerivAt_rightDeriv_expU (f : SmoothU ε E) (g : USign ε)
    (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
      ((rightDeriv ε E Y f).val (g * expU (t • Y))) t := by sorry

theorem rightDeriv_apply_eq_of_hasFDerivAt {f : SmoothU ε E} {F : Matrix n n ℂ → E} {g : USign ε}
    {D : Matrix n n ℂ →L[ℂ] E} (hF : HasFDerivAt F D g.val.val)
    (h_restrict : ∀ x : USign ε, F x.val.val = f.val x) (X : Matrix n n ℂ) :
    (rightDeriv ε E X f).val g = D (g.val.val * X) := by sorry

theorem rightDeriv_comp_clm {X : Matrix n n ℂ} {f : SmoothU ε E} {f' : SmoothU ε ℂ} {g : USign ε}
    (L : E →L[ℂ] ℂ) (h_germ : f'.val =ᶠ[𝓝 g] L ∘ f.val) :
    (rightDeriv ε ℂ X f').val =ᶠ[𝓝 g] L ∘ (rightDeriv ε E X f).val := by sorry

end Properties

end

end New

section BumpConvolution

open MeasureTheory ContinuousLinearMap Set Matrix Norms.L2Operator

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

abbrev Bumps : Submodule ℂ (SmoothU ε ℂ) where
  carrier := {β : ↥(SmoothU ε ℂ) | HasCompactSupport β.val}
  add_mem' := HasCompactSupport.add
  zero_mem' := HasCompactSupport.zero
  smul_mem' _ _ := HasCompactSupport.smul_left

variable {ε}

def bumpDeriv : GlModule n ↥(Bumps ε) :=
  (rightDeriv ε ℂ).restrictTo (Bumps ε) fun _ f hf ↦

    HasCompactSupport.intro hf fun _ hg ↦
      (rightDeriv_comp_clm (f := f) 0 (notMem_tsupport_iff_eventuallyEq.1 hg)).eq_of_nhds

open scoped Pointwise NNReal in

theorem norm_bump_smul_sub_le_indicator (F : USign ε → E) (α : Bumps ε)
    {A : smoothMatrixFunctions n ℂ}
    (hA : smoothMatrixFunctions.restrictU ε ℂ A = α.val.val) {N : Set (USign ε)} {L : ℝ≥0}
    (hL : LipschitzOnWith L A.val
      ((fun x : USign ε ↦ x.val.val) '' (tsupport α.val.val * N⁻¹ * N)))
    (y : USign ε) {g g₀ : USign ε} (hg : g ∈ N) (hg₀ : g₀ ∈ N) :
    ‖α.val.val (y⁻¹ * g) • F y - α.val.val (y⁻¹ * g₀) • F y‖ ≤
      (tsupport α.val.val * N⁻¹)⁻¹.indicator (fun z : USign ε ↦ ‖F z‖ * L * ‖z⁻¹.val.val‖) y *
        ‖g.val.val - g₀.val.val‖ := by sorry

theorem integrable_bump_inv_smul (F : USign ε → E) (α : Bumps ε)
    (hF : Continuous F := by fun_prop) :
    Integrable fun y : USign ε ↦ α.val.val y⁻¹ • F y := by sorry

@[simps]
def smear (F : USign ε → E) (hF : Continuous F := by fun_prop) : Bumps ε →ₗ[ℂ] USign ε → E where
  toFun α g := ∫ y : USign ε, α.val.val y⁻¹ • F (g * y)
  map_add' := by
    simp [add_smul, integral_add, funext_iff,
      fun g β ↦ integrable_bump_inv_smul (fun y ↦ F (g * y)) β]
  map_smul' := by simp [mul_smul, integral_smul, funext_iff]

theorem smear_apply_eq_integral_inv_mul (F : USign ε → E) (hF : Continuous F) (β : Bumps ε)
    (g : USign ε) :
    smear F hF β g = ∫ y : USign ε, β.val.val (y⁻¹ * g) • F y := by sorry

open scoped Pointwise NNReal Topology in

theorem hasDerivAt_smear (F : USign ε → E) (α : Bumps ε) (hF : Continuous F)
    {γ : ℝ → USign ε} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ smear F hF α (γ s)) (smear F hF (bumpDeriv X α) (γ t)) t := by sorry

theorem rightDeriv_smear (F : USign ε → E) (hF : Continuous F) {α : Bumps ε} {f : SmoothU ε E}
    (hf : smear F hF α = f.val) (X : Matrix n n ℂ) :
    smear F hF (bumpDeriv X α) = (rightDeriv ε E X f).val := by sorry

end New.DiscreteSeries

end BumpConvolution

end
