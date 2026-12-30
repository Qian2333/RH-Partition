import Lib.Adelic.Adeles.IdeleModulus

noncomputable section

section IdelicThetaSum

open NumberField MeasureTheory Measure Metric mixedEmbedding Set ENNReal Module Algebra AddSubgroup
  ContinuousLinearMap Units Continuous Real

lemma abs_max_sub_max_le_mul_max {r ε D D' : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hD : |D' - D| ≤ ε * r / 3) :
    |max ((r - ε * r) / 3 - D') 0 - max (r / 3 - D) 0| ≤ ε * max (r - D) 0 := by sorry

namespace New.ZetaIntegral

def principalIdeles (K : Type*) [Field K] [NumberField K] : Subgroup ((mixedSpace K)ˣ × (𝔸f K)ˣ) :=
  ((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele).range

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

def ideleModule : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℝ :=
  (normHom.toMonoidHom.comp ((Algebra.norm ℝ).comp (coeHom (mixedSpace K)))).coprod
    (finIdeleAbs (E := K))

open scoped Classical in

@[simp]
def adelicTent (x : mixedSpace K × 𝔸f K) : ℝ :=
  if d.val * (x.snd - 1) ∈ Ô K then max (r - dist x.fst 1) 0 else 0

deriving instance PolishSpace for mixedSpace K

@[simp]
lemma ideleModule_pos : 0 < ideleModule a := by sorry

@[fun_prop]
lemma continuous_ideleModule : Continuous (ideleModule (K := K)) := by sorry

@[fun_prop]
lemma continuous_adelicTent : Continuous (adelicTent r d) := by sorry

open scoped Classical in

lemma measurePreserving_idele_mul :
    MeasurePreserving (a.map val val * ·) volume (ENNReal.ofReal (ideleModule a)⁻¹ • volume) := by sorry

@[simp]
lemma ideleModule_principal_eq_one : ∀ γ : principalIdeles K, ideleModule γ.val = 1 := by sorry

open scoped Classical in

lemma dist_le_and_mem_of_adelicTent_ne_zero {x : mixedSpace K × 𝔸f K}
    (hx : adelicTent r d x ≠ 0) : dist x.fst 1 ≤ r ∧ d.val * (x.snd - 1) ∈ Ô K := by sorry

lemma hasCompactSupport_adelicTent_mul :
    HasCompactSupport (fun x : mixedSpace K × 𝔸f K ↦ adelicTent r d (a.map val val * x)) := by sorry

open scoped Classical in

lemma abs_adelicTent_add_sub_le {ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (x w : mixedSpace K × 𝔸f K)
    (hw_norm : ‖w.fst‖ ≤ ε * r / 3) (hw_mem : d.val * w.snd ∈ Ô K) :
    |adelicTent ((r - ε * r) / 3) d (x + w) - adelicTent (r / 3) d x| ≤ ε * adelicTent r d x := by sorry

open scoped Classical in

def adelicBox (ρ : ℝ) : Set (mixedSpace K × 𝔸f K) :=
  ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' (Ô K : Set (𝔸f K)))

open scoped Classical in
lemma isOpen_adelicBox (ρ : ℝ) : IsOpen (adelicBox d ρ) := by sorry

open scoped Classical in

lemma exists_principal_mul_mem_box {F : Set (mixedSpace K × 𝔸f K)} {ρ : ℝ}
    (hF :
      IsAddFundamentalDomain ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range F)
    (h_vol : volume F <
      volume ((a.map val val * ·) ⁻¹' ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' Ô K))) :
    ∃ γ : principalIdeles K,
      ‖((a * γ.val).map val val).fst‖ < 2 * ρ ∧ d.val * ((a * γ.val).map val val).snd ∈ Ô K := by sorry

lemma map_val_val_mem_range_of_mem_principalIdeles {b : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (hb : b ∈ principalIdeles K) :
    b.map val val ∈ ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range := by sorry

private def principalIdelesToRange :
    principalIdeles K → ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range :=
  Subtype.map (fun b ↦ b.map val val) fun _ ↦ map_val_val_mem_range_of_mem_principalIdeles

private lemma principalIdelesToRange_injective :
    Function.Injective (principalIdelesToRange (K := K)) := by sorry

lemma discreteTopology_principalIdeles
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    DiscreteTopology (principalIdeles K) := by sorry

lemma hasSum_adelicTent_mul_range
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range)
    {ρ : ℝ} (hρ : ρ ≤ 1) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) (γ : principalIdeles K) :
    HasSum (fun y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range ↦
        adelicTent ρ d ((b * γ.val).map val val * y))
      (∑' γ' : principalIdeles K, adelicTent ρ d ((γ'.val * b).map val val)) := by sorry

open scoped Classical in

lemma volume_preimage_idele_mul_adelicBox {t ρ : ℝ} (ht : 0 < t) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    volume ((b.map val val * ·) ⁻¹' adelicBox d (t * ρ)) =
      ENNReal.ofReal ((ideleModule b)⁻¹ * t ^ finrank ℚ K) * volume (adelicBox d ρ) := by sorry

open scoped Classical in
open scoped Pointwise in

lemma norm_setIntegral_vadd_sub_adelicTent_le {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hr : 0 < r)
    {F : Set (mixedSpace K × 𝔸f K)}
    (hF_sub : F ⊆ closedBall (0 : mixedSpace K) R ×ˢ (Ô K : Set (𝔸f K)))
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1) {c : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (hc_inf : ‖(c.map val val).fst‖ < t * r / 3) (hc_fin : d.val * (c.map val val).snd ∈ Ô K)
    (y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    ‖(∫ x in y +ᵥ F, adelicTent ((r - R * t * r) / 3) d (c.map val val * x)) -
        adelicTent (r / 3) d (c.map val val * y)‖ ≤
      R * t * adelicTent r d (c.map val val * y) := by sorry

def thetaSum (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℝ :=
  ∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * b).map val val)

open scoped Pointwise in

lemma exists_abs_sub_thetaSum_le_mul_rpow (hr_pos : 0 < r) (hr : r < 1) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b := by sorry

open scoped Pointwise in

lemma exists_abs_sub_thetaSum_le (hr_pos : 0 < r) (hr : r < 1) :
    let Θ (r : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :=
      ∑' γ : principalIdeles K, adelicTent r d ((γ.val * b).map val val)
    DiscreteTopology (principalIdeles K) ∧
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - Θ (r / 3) b| ≤ C * l ^ δ * |Θ r b| := by sorry

end New.ZetaIntegral

end IdelicThetaSum

end
