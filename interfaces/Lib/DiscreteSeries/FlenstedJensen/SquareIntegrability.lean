import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration

noncomputable section

section RegularRepL2

open MeasureTheory ContinuousLinearMap LinearIsometry

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

noncomputable def New.rightRegularL2 :
    USign ε →* (USign ε →₂[volume] ℂ) →L[ℂ] USign ε →₂[volume] ℂ where

  toFun x := (DomMulAct.mk ∘ MulOpposite.op) x • 1
  map_one' := by simp
  map_mul' x y := ContinuousLinearMap.ext fun f ↦
    (inferInstance : MulAction (USign ε)ᵐᵒᵖᵈᵐᵃ _).mul_smul ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ f

theorem New.isUnitaryRep_rightRegularL2 :
    IsUnitaryRep (A := 0) (rightRegularL2 (ε := ε)) (innerSL ℂ) := by sorry

end RegularRepL2

namespace New

section BlockDiagonalDet

open Matrix Norms.L2Operator MatrixOrder CStarAlgebra Finset Real Unitary Complex U CStarRing

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

theorem norm_det_blockDiagPart (σ : ℤˣ) (g : USign ε) :
    ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · = σ)‖ ^ 2 := by sorry

@[simp]
theorem U.principalMinor_sign_ne_zero (σ : ℤˣ) (g : USign ε) : principalMinor g (ε · = σ) ≠ 0 := by sorry

seal Finset.sum in

theorem sq_le_norm_det_blockDiagPart (g : USign ε) [Nonempty n] :
    (‖g.val.val‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖ := by sorry

end BlockDiagonalDet

section PsiDecay

open Matrix MeasureTheory Finset Real ComplexOrder Norms.L2Operator PosDef U

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

theorem weightMinors_pos {z : Matrix n n ℂ} (hz : z.PosDef) (w : n → ℤ) : 0 < weightMinors w z := by sorry

theorem norm_principalMinor_blockDiagPart_le {μ v : n → ℤ} (h_le : ∀ i : n, μ i ≤ v i) (t : ℤ)
    (h_sign : ∀ i j : n, μ i < t → t ≤ v i → μ j < t → t ≤ v j → ε i = ε j) {g : USign ε}
    (hg_pos : g.val.val.PosDef) (ha_pos : (blockDiagPart ε g).PosDef) :
    ‖principalMinor (blockDiagPart ε g) (t ≤ v ·)‖ ≤
      ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ *
        (‖principalMinor g (t ≤ μ ·)‖ * ‖principalMinor g (v · < t)‖) := by sorry

theorem norm_det_blockDiagPart_pow_le {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h) (g : USign ε)
    (hg_pos : g.val.val.PosDef) :
    ‖(blockDiagPart ε g).det‖ ^ c ≤ ‖weightMinors (-paramAddRho l) g‖ ^ 2 := by sorry

theorem norm_dsCoeff_sq_mul_det_pow_le_one {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) : ‖l.dsCoeff g‖ ^ 2 * ‖(blockDiagPart ε g).det‖ ^ c ≤ 1 := by sorry

theorem DiscreteSeries.norm_dsCoeff_le_pow {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) [Nonempty n] : ‖l.dsCoeff g‖ ≤ (2 / ‖g.val.val‖) ^ c := by sorry

end PsiDecay

end New

section SchurOrthogonality

namespace New

open Matrix MeasureTheory ComplexConjugate Complex DiscreteSeries GlModule InnerProductSpace Real
  Norms.L2Operator Submodule Lp simpleFunc MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

abbrev HCParam.DsModule : Submodule ℂ (SmoothU ε ℂ) :=
  (rightDeriv ε ℂ).filtration 1 l.dsCoeffSmooth 0

def HCParam.dsAction : GlModule n l.DsModule := (rightDeriv ε ℂ).generatedModule l.dsCoeffSmooth

@[simps]
def HCParam.dsGenerator : l.DsModule := ⟨l.dsCoeffSmooth, self_mem_filtration⟩

theorem dsCoeff_neg_mul_borel_inv (hg : l.HasGap h) (g : USign ε) {x : Matrix n n ℂ}
    (hx_mem : x ∈ blockDiagAlg ε) (hx_borel : IsBorelMatrix (-l) x) :
    (-l).dsCoeff ((g : Matrix n n ℂ) * x)⁻¹ =
      diagChar l.lowestKType x * (-l).dsCoeff (g : Matrix n n ℂ)⁻¹ := by sorry

theorem isKHighest_dsGenerator (hg : l.HasGap h) :
    l.IsKHighest l.dsAction l.lowestKType l.dsGenerator := by sorry

theorem DiscreteSeries.norm_dsCoeff_le_one (hg : l.HasGap h) (g : USign ε) : ‖l.dsCoeff g‖ ≤ 1 := by sorry

theorem integral_mul_dsCoeff_translate [Nonempty n] (hg : l.HasLargeGap A) {w : USign ε → ℂ}
    (hw_int : Integrable w)
    (hw_type : ∀ g : USign ε,
      ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * w (k.val⁻¹ * g) ∂haarK ε =
        l.lowestKType.kTypeNormSq * w g)
    (x a : USign ε) :
    ∫ g : USign ε, w g * l.dsCoeff (x * g * a :) =
      l.dsCoeff x * ∫ g : USign ε, w g * l.dsCoeff (g * a :) := by sorry

variable [Nonempty n]

theorem exists_smear_dsCoeffSmooth_eq (hg : l.HasLargeGap A) (f : l.DsModule) :
    ∃ β : Bumps ε, (smear l.dsCoeffSmooth.1) β = f.1 := by sorry

namespace HCParam.HasLargeGap

theorem exists_decay_bound (hg : l.HasLargeGap A) (f : l.DsModule) (c : ℕ)
    (hc : c ≤ gapThreshold n A) :
    ∃ K : ℝ, ∀ g : USign ε, ‖f.1.1 g‖ ≤ K * (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by sorry

theorem _root_.New.integrable_two_div_norm_pow {c : ℕ} (hc : 8 * Fintype.card n ^ 2 < c) :
    Integrable fun g : USign ε ↦ (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by sorry

theorem integrable_mul_norm_pow (hg : l.HasLargeGap A) (f : l.DsModule) (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ f.val.val g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by sorry

theorem integrable (hg : l.HasLargeGap A) (f : l.DsModule) : Integrable f.val.val := by sorry

theorem memLp (hg : l.HasLargeGap A) (f : l.DsModule) : MemLp f.val.val 2 := by sorry

@[simp]
lemma _root_.New.formalDegree_pos (hg : l.HasLargeGap A) : 0 < l.formalDegree := by sorry

theorem integrable_dsKernel_mul_norm_pow (hg : l.HasLargeGap A) (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ l.dsKernel g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by sorry

theorem _root_.New.dsCoeff_schur_orthogonality (hg : l.HasLargeGap A) (x a : USign ε) :
    l.formalDegree * ∫ y : USign ε, l.dsCoeff (x * y * a :) * conj (l.dsCoeff y) =
      l.dsCoeff x * l.dsCoeff a := by sorry

def toL2 (hg : l.HasLargeGap A) : l.DsModule →ₗ[ℂ] USign ε →₂[volume] ℂ :=
  √l.formalDegree •
    IsLinearMap.mk' (R := ℂ) (fun f : l.DsModule ↦ (hg.memLp f).toLp) ⟨by tauto, by tauto⟩

omit [Nonempty n] in

theorem _root_.New.inner_toLp_rightRegularL2_toLp {w z : USign ε → ℂ} (hw : MemLp w 2)
    (hz : MemLp z 2) (x : USign ε) :
    ⟪hw.toLp w, rightRegularL2 x (hz.toLp z)⟫_ℂ = ∫ g : USign ε, z (g * x) * conj (w g) := by sorry

theorem inner_toL2_rightRegularL2 (hg : l.HasLargeGap A) (y z : l.DsModule) (x : USign ε) :
    ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) := by sorry

theorem continuous_rightRegularL2_toL2_dsGenerator (hg : l.HasLargeGap A) :
    Continuous fun g : USign ε ↦ rightRegularL2 g (hg.toL2 l.dsGenerator) := by sorry

theorem inner_smear_rightRegularL2_toL2_dsGenerator (hg : l.HasLargeGap A)
    (w : USign ε →₂[volume] ℂ) (α : Bumps ε) (g : USign ε) :
    ⟪w, smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g⟫_ℂ =
      ∫ u : USign ε, ⟪w, α.val.val u⁻¹ • rightRegularL2 (g * u) (hg.toL2 l.dsGenerator)⟫_ℂ := by sorry

theorem rightRegularL2_toL2_eq_smear (hg : l.HasLargeGap A) {y : l.DsModule} {α : Bumps ε}
    (hα : (smear l.dsCoeffSmooth.val) α = y.val) (g : USign ε) :
    rightRegularL2 g (hg.toL2 y) =
      smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g := by sorry

theorem isDerivedAction_toL2 (hg : l.HasLargeGap A) :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction := by sorry

theorem inner_toL2_dsGenerator_rightRegularL2 (hg : l.HasLargeGap A) (y : l.DsModule)
    (g : USign ε) :
    ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g := by sorry

theorem isDerivedAction_toL2_and_inner_toL2 (hg : l.HasLargeGap A) :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction ∧
    (∀ (y : l.DsModule) (g : USign ε),
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g) ∧
    ∀ (y z : l.DsModule) (x : USign ε), ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) := by sorry

theorem toL2_injective (hg : l.HasLargeGap A) : Function.Injective hg.toL2 := by sorry

section Instances

variable [hg : l.HasLargeGap A]

instance : NormedAddCommGroup l.DsModule := .induced _ _ hg.toL2 hg.toL2_injective

instance : InnerProductSpace ℂ l.DsModule := .induced hg.toL2

end Instances

theorem norm_dsGenerator (hg : l.HasLargeGap A) : ‖l.dsGenerator‖ = 1 := by sorry

theorem norm_apply_le_norm (hg : l.HasLargeGap A) (y : l.DsModule) (g : USign ε) :
    ‖y.val.val g‖ ≤ ‖y‖ := by sorry

theorem isUnitaryCasimirGe (hg : l.HasLargeGap A) : IsUnitaryCasimirGe l l.dsAction := by sorry

theorem isUnitaryCasimirGe_dsAction (hg : l.HasLargeGap A) :
    IsUnitaryCasimirGe l l.dsAction ∧
    ‖l.dsGenerator‖ = 1 ∧
    ∀ (y : l.DsModule) (g : USign ε), ‖y.val.val g‖ ≤ ‖y‖ := by sorry

end HCParam.HasLargeGap

end New

end SchurOrthogonality

namespace New

open Matrix MeasureTheory Fintype Ring Real unitInterval DiscreteSeries Norms.L2Operator U GlModule

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {B L : ℕ}

theorem norm_rightDeriv_dsCoeffSmooth_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    (y : USign ε) (X : Matrix n n ℂ) :
    ‖(rightDeriv ε ℂ X l.dsCoeffSmooth).val y‖ ≤ (card n + 1) ^ 4 * (card n + L + 1) * ‖X‖ := by sorry

omit [Nonempty n] in

theorem conjTranspose_mul_signMatrix_mul_curve (g : USign ε) (t : ℝ) :
    let A : Matrix n n ℂ := g.1.1 - 1
    let u : Matrix n n ℂ := 1 - ((t - 1) * 2⁻¹) • A
    (1 + t • A * u⁻¹ʳ)ᴴ * signMatrix ε * (1 + t • A * u⁻¹ʳ) = signMatrix ε := by sorry

theorem norm_dsCoeff_sub_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) (x g : USign ε) :
    ‖l.dsCoeff (x * g :) - l.dsCoeff x‖ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.val.val - 1‖ := by sorry

theorem half_le_norm_dsCoeff [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) {β : ℝ}
    (hβ : card n + L + 1 ≤ β) {g : USign ε} (hg_near : ‖g.val.val - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    2⁻¹ ≤ ‖l.dsCoeff g‖ := by sorry

theorem measure_ball_le_integral_dsCoeff [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    {S : Type} [Group S] [MeasurableSpace S] [MeasurableMul S] (ν : Measure S)
    [ν.IsMulRightInvariant] (j : S →* USign ε)
    (h_int : Integrable (fun s : S ↦ ‖l.dsCoeff (j s)‖ ^ 2) ν) (r : ℝ) (hr : r ≥ 1) :
    ν {s : S | ‖(j s).val.val‖ ≤ r} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * r ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖l.dsCoeff (j s)‖ ^ 2 ∂ν) := by sorry

theorem integrable_formalDegree_mul_two_div_norm_pow (l : HCParam ε) {c : ℕ}
    (hc : 8 * card n ^ 2 < c) :
    Integrable fun g : USign ε ↦ l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by sorry

theorem integral_formalDegree_mul_two_div_norm_pow_le [hg : l.HasLargeGap B]
    (hL : ∀ a : n, |l a| ≤ L) {c : ℕ} (hc : 8 * card n ^ 2 < c) :
    ∫ g : USign ε, l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ c := by sorry

theorem integral_tail_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) (c : ℕ)
    (hc : 8 * card n ^ 2 < c) :
    Integrable (fun g : USign ε ↦ l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c) ∧
    ∫ g : USign ε, l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ c := by sorry

end New

end
