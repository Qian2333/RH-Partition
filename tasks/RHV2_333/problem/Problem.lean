import Lib.CM.Sigma.Basic
import Lib.DiscreteSeries.Bessel.FrameFibre
import Lib.DiscreteSeries.Bruhat.FloorFibre
import Lib.DiscreteSeries.Bruhat.SphereFibres
import Lib.Weil.Construction.HeisenbergModel
import New.Spanning.Bessel.Basic
import New.Spanning.Frames.Correlations

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure RealPlace Fintype Real FloorGroups Finset

variable {𝔰 : Shape}

noncomputable abbrev dualColumnGaussian (l : ℕ) (g : 𝔰.G₁) : ENNReal :=
  ‖rexp
    (-π *
      ∑ b : Fin 𝔰.ϱ with b.val < l,
        let w : 𝔰.BesselIndex → ℂ := g.val.val *ᵥ Pi.single (eStar b) 1
        ∑ i : 𝔰.BesselIndex with b < floorOf i, ‖w i‖ ^ 2 + (w (Sum.inl b)).im ^ 2)‖ₑ

lemma heisenbergElem_mulVec_single_eStar (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar a) 1 =
      Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ v +
        (β - TraceOne.element * star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ
          𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v) • Pi.single (Sum.inl a) 1 := by sorry

lemma heisenbergElem_mulVec_single_eStar_of_lt {a b : Fin 𝔰.ϱ} (hb : b < a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar b) 1 =
      Pi.single (eStar b) 1 := by sorry

lemma dualColumnGaussian_succ_mul_heisenbergElem {a : Fin 𝔰.ϱ} {ν : 𝔰.G₁}
    (hν : ν ∈ unipotentBelow a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    dualColumnGaussian (a + 1) (ν * TraceOne.heisenbergElem a (v, β)) =
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖v i‖ ^ 2 +
        (β : ℂ).im ^ 2))‖ₑ * dualColumnGaussian a ν := by sorry

lemma lintegral_heisenbergMeasure_complex (a : Fin 𝔰.ϱ) {f : 𝔰.G₁ → ENNReal} (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g ∂complexPlace.heisenbergMeasure a =
      ∫⁻ x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ,
        f (TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)) := by sorry

lemma lintegral_dualColumnGaussian_ascConv {l : ℕ} (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ ν : 𝔰.G₁, dualColumnGaussian l ν ∂ascConv complexPlace.heisenbergMeasure l = 1 := by sorry

open scoped Classical in

lemma dualColumnGaussian_inv (y : 𝔰.G₁) :
    dualColumnGaussian 𝔰.ϱ y⁻¹ =
      ‖rexp (-π *
        (∑ p : Fin 𝔰.ϱ × 𝔰.BesselIndex with IsFreeEntry p,
            ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl p.1) p.2‖ ^ 2 +
          ∑ a : Fin 𝔰.ϱ,
            ((y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl a) (eStar a)).im ^ 2))‖ₑ := by sorry

lemma lintegral_dualColumnGaussian_inv_besselHaar :
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU,
      dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar = 1 := by sorry

lemma ascConv_heisenbergMeasure_eq_besselHaar :
    ascConv complexPlace.heisenbergMeasure 𝔰.ϱ = 𝔰.besselHaar.map .val := by sorry

end New.Floors

section RealPlaceGauge

namespace New.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable (𝔰 : Shape) (ρ : ℝ)

structure RealPlaceSizes (s : ℕ) (b : ℝ) where

  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)

  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ

  k_eq : 𝔰.k = s + 3 * 𝔰.n + 6

  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s

  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k

  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ

  two_le_b : 2 ≤ b

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

lemma norm_apply_le_one_of_sq_add_sq_lt_one {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 < 1) (i : ι) : ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 := by sorry

lemma map_embedH_mconv_dirac (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac (embedH u) = volume.map embedH := by sorry

@[simps toHyperbolicBasis topFloorMeasure measureH levelUnit closePairs boxSet positions]
def RealPlaceSizes.complexData : PlaceData {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 where
  toHyperbolicBasis := complexBasis 𝔰
  topFloorMeasure := cellLaw 𝔰.ϱ ∗ₘ volume.map embedH
  measureH := volume.map embedH
  levelUnit := 1
  closePairs := {u : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ) |
    ‖toLp 2 u.1‖ ^ 2 + ‖toLp 2 u.2‖ ^ 2 < 1}
  boxSet := {x : (𝔰.middleGram (1 : ℂ)).G | ‖x.val.val‖ ≤ ρ}
  positions := Set.univ
  topFloorMeasure_mem_and_map_eq := by
                        refine ⟨ae_mem_mconv ?_ ?_ measurableSet_floorGroup,
                          map_orbitPoint_cellLaw_top (by simp [hF.k_eq])⟩
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall fun _ ↦ inv_mem cellChart_mem_floorGroup)
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall embedH_mem_floorGroup)
  measureH_mem_and_invariant_and_le_one := by
                            refine ⟨?_, fun s hs ↦ ?_, fun _ ↦ prob_le_one⟩
                            · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                                (.of_forall toBesselH_mem)
                            · obtain ⟨u, rfl⟩ : ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
                                s = toBesselH 𝔰 1 u :=
                                exists_eq_toBesselH hs isUnit_one
                              exact map_embedH_mconv_dirac u
  star_levelUnit := by simp
  isOpen_closePairs_and_zero_mem_and_isCompact_closure := by
                                         refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp,
                                           ((isBounded_closedBall (x := 0) (r := 1)).subset fun u
                                             hu ↦ ?_).isCompact_closure⟩
                                         simpa [Prod.norm_def, pi_norm_le_iff_of_nonneg, forall_and]
                                           using
                                           norm_apply_le_one_of_sq_add_sq_lt_one hu
  isCompact_boxSet_and_measurableSet_positions := ⟨isCompact_U_norm_le ρ, MeasurableSet.univ⟩

def RealPlaceSizes.haarRatio : ℝ≥0∞ :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose

lemma RealPlaceSizes.leGramFibre_mconv_floorMeasure (hF : RealPlaceSizes 𝔰 ρ s b) (l : Fin 𝔰.n)
    {m : Measure 𝔰.G₁} [SFinite m] {q : 𝔰.BesselIndex → Prop} [DecidablePred q]
    (hq : ∀ i : 𝔰.BesselIndex, q i ↔ floorOf i < l ∨ i = 𝔰.besselFrame l)
    (hm : LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex)) m) :
    LeGramFibre 𝔰.J₁ (inclMatrix ℂ (Subtype.val : Subtype q → 𝔰.BesselIndex))
      (m ∗ₘ ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure l).inv)) := by sorry

lemma apply_of_mem_floorUnipotent {a : Fin 𝔰.ϱ} {g : 𝔰.G₁} (hg : g ∈ floorUnipotent a)
    (i k : 𝔰.BesselIndex) (hk : floorOf k < a ∨ k = .inl a) :
    g.val.val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i k := by sorry

lemma RealPlaceSizes.leGramFibre_partialGroupMeasure (hF : RealPlaceSizes 𝔰 ρ s b) {l : ℕ}
    (hl : l ≤ 𝔰.ϱ) :
    LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex))
      ((2⁻¹ : ℝ≥0∞) ^ (2 * l) • (hF.complexData.partialGroupMeasure 0 l).inv) := by sorry

lemma RealPlaceSizes.inv_groupMeasure_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure.inv ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by sorry

lemma RealPlaceSizes.groupMeasure_eq_haarRatio_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure = hF.haarRatio • volume := by sorry

lemma RealPlaceSizes.haarRatio_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.haarRatio ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by sorry

open PlaceData Shape in

lemma RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul (hF : RealPlaceSizes 𝔰 ρ s b)
    {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) (h_inv : besselU.FixesLeft f) :
    ∫⁻ g : 𝔰.G₁, f g ∂hF.complexData.quotientMeasureFrom 0 =
      hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by sorry

open PlaceData Shape in

lemma RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
    hF.complexData.groupMeasure = hF.haarRatio • volume ∧
    (∀ f : 𝔰.G₁ → ℝ≥0∞, Measurable f → besselU.FixesLeft f →
      ∫⁻ g : (𝔰.middleGram (1 : ℂ)).G, f g ∂hF.complexData.quotientMeasureFrom 0 =
        hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure) ∧
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by sorry

instance : hF.complexData.groupMeasure.IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰", "ρ", "s", "b", "hF"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by sorry

lemma exists_unitary_mul_submatrix_eq_zero {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) {d : ℕ} (hd : C.rank + d ≤ card ι) :
    ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = d ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 := by sorry

lemma measurePreserving_normSq_prod_compl {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by sorry

lemma norm_unitary_conjTranspose_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by sorry

lemma setLIntegral_inv_pow_sphereDensity_le (s : ℕ) (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by sorry

lemma exists_orthonormal_ker_lintegral_le {𝔰 : Shape} {s : ℕ} {L : ℝ} {m ι : Type}
    [Fintype m] [Fintype ι] [DecidableEq ι] (C : Matrix m ι ℂ)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (hrank : C.rank ≤ 3 * 𝔰.n) (hL : card ι ≤ L) :
    ∃ (D : Finset ι) (O : Matrix ι D ℂ),
      C * O = 0 ∧ Oᴴ * O = 1 ∧
      ∀ j : ℕ,
        ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
            (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
          (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by sorry

lemma RealPlaceSizes.four_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ := by sorry

lemma RealPlaceSizes.norm_sq_mulVec_of_fixed (hF : RealPlaceSizes 𝔰 ρ s b) (g : 𝔰.G₁)
    (w : hF.complexData.FreeIndex → ℂ)
    (h_fix :
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w) :
    ‖toLp 2 (g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by sorry

lemma RealPlaceSizes.norm_le_of_mem_productDifferences (hF : RealPlaceSizes 𝔰 ρ s b) {c : ℂ}
    (hc : c ∈ hF.complexData.productDifferences) : ‖c‖ ≤ 1 := by sorry

lemma RealPlaceSizes.closedBall_subset_image_commonVectors (hF : RealPlaceSizes 𝔰 ρ s b)
    {D : Type} [Fintype D] [DecidableEq D] {x y : 𝔰.G₁}
    {v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ}
    {O : Matrix hF.complexData.FreeIndex D ℂ}
    (hO : Oᴴ * O = 1) (hv : v * O = 0)
    (h_fix : ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁), ∀ t : D → ℂ,
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t)
    {u : hF.complexData.FreeIndex → ℂ} {r : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r)
    (hr_ne : r ≠ 0) :
    closedBall 0 (|√‖r‖| / 2) ⊆ (fun w : hF.complexData.FreeIndex → ℂ ↦ star u ⬝ᵥ w) ''
      hF.complexData.commonVectors x y v := by sorry

lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by sorry

lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : closedBall 0 (√t / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (t / 36))⁻¹ := by sorry

lemma volume_le_of_subset_closedBall {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : W ⊆ closedBall 0 (2 / √t)) : volume W ≤ (ENNReal.ofReal (t / 36))⁻¹ := by sorry

lemma J₁_mulVec_eq_self_of_apply_eq {w : 𝔰.BesselIndex → ℂ}
    (h_pair : ∀ a : Fin 𝔰.ϱ, w (inl a) = w (eStar a)) (h_z : w (inr (inl (inr ()))) = 0) :
    𝔰.J₁ *ᵥ w = w := by sorry

lemma RealPlaceSizes.card_freeIndex_complexData (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex = s + 1 + 3 * 𝔰.n := by sorry

lemma RealPlaceSizes.card_freeIndex_complexData_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex ≤ ρ := by sorry

lemma RealPlaceSizes.exists_rank_le_and_fixed_of_mulVec_eq_zero (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) :
    ∃ C : Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
      C.rank ≤ 3 * 𝔰.n ∧
      ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
        v *ᵥ w = 0 ∧
        ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
          𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
            g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w := by sorry

theorem RealPlaceSizes.exists_orthonormal_mul_eq_zero_and_fixed (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) {d : ℕ} (hd : d + 3 * 𝔰.n ≤ card hF.complexData.FreeIndex) :
    ∃ O : Matrix hF.complexData.FreeIndex (Fin d) ℂ,
      Oᴴ * O = 1 ∧
      v * O = 0 ∧
      ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
        𝔰.J₁ * (g.val.val * hF.complexData.orthonormalPart * O) =
          g.val.val * hF.complexData.orthonormalPart * O := by sorry

lemma RealPlaceSizes.exists_isCommonBound (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L)
    {S : Size (𝔰.middleGram (1 : ℂ))} (hS : ∀ j : ℕ, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ) :
    ∃ φ : (hF.complexData.FreeIndex → ℂ) → ℝ≥0∞, hF.complexData.IsCommonBound S
      (ENNReal.ofReal L ^ 2) (hF.complexData.commonVectors x y v) φ := by sorry

lemma norm_toLp_sq_le {R : ℝ} {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ R) :
    ‖toLp 2 ω‖ ^ 2 ≤ 𝔰.r * R ^ 2 := by sorry

lemma RealPlaceSizes.smul_mem_closePairs (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {i : ℕ}
    {ω₁ ω₂ : 𝔰.BesselIndex → ℂ}
    (h₁ : ∀ k : 𝔰.BesselIndex, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k : 𝔰.BesselIndex, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ hF.complexData.closePairs := by sorry

def RealPlaceSizes.gauge (hρ : ρ ≤ L := by rfl) : Gauge hF.complexData := by
  obtain ⟨hk, hr, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.four_le.trans hρ
  refine
    { ofSize j := {x | ‖x‖ ≤ L ^ j}
      loss := .ofReal L ^ 2
      mul_mem_ofSize hx hy := (norm_mul_le_of_le hx hy).trans_eq (pow_add ..).symm
      sum_mem_ofSize := fun h_card hf ↦ ?sum
      neg_mem_iff_and_star_mem_iff := by simp
      zero_one_mem_ofSize i :=
        ⟨by simpa using by positivity, by simpa using one_le_pow₀ (by linarith)⟩
      splitGram_and_inv_mem := by
              simp [inv_eq_left_inv IsHermitianInvolution.mul_self, h4.trans',
                (entry_norm_bound_of_unitary IsHermitianInvolution.mem_unitary ..).trans]
      isCompact_ofSize _ := by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _
      two_le_loss := ?le
      loss_ne_top := by simp
      pairs_le := by simp
      one_le_kernelBound := by simpa [abs_of_pos pi_pos] using by linarith [two_le_pi]
      levelUnit_mem_ofSize := by simpa using by linarith
      hasMatrixSize_basisMatrix := ?basis
      traceOne_div_mem_ofSize := ?trace
      hasMatrixSize_boxSet := by
              simp +contextual [HasMatrixSize, (norm_apply_le_l2_opNorm ..).trans, hρ.trans']
      mem_vecsOfSize_of_mem_closePairs := fun ω₁ ω₂ h_close ↦ ?close
      exists_unit_smul_mem_closePairs i _ :=
        ⟨(Units.mk0 ((L : ℂ) ^ (i + 2)) (by simpa using by linarith))⁻¹,
          by simp [abs_of_nonneg, h4.trans'],
          fun _ h₁ _ h₂ ↦ hF.smul_mem_closePairs hρ h₁ h₂⟩
      modulus_le := ?md
      volume_ofSize_le := ?vol
      two_mul_blockRank_le := by simp [hk, PlaceData.blockRank]
      exists_blockKernel := ?block
      exists_commonBound x _ y _ := hF.exists_isCommonBound hρ (fun _ ↦ rfl) x y }
  case block =>

    obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
      exists_isDisintegration_le_sphereDensity (κ := Fin 2) (by simp)
    refine ⟨l, h_finite, h_dis, fun β j ↦ (h_mass β (L ^ j)).trans ?_⟩
    have h_one : 1 ≤ L ^ j := one_le_pow₀ (by linarith)
    have h_sphere : sphereDensity 2 (2 * (L ^ j) ^ 2) ≤ (L ^ 2) ^ (2 * (j + 1)) :=
      calc sphereDensity 2 (2 * (L ^ j) ^ 2) = 4 * π ^ 2 * (L ^ j) ^ 2 := by
            simp only [sphereDensity]
            norm_num
            ring
        _ ≤ L ^ 2 * L ^ 2 * (L ^ j) ^ 4 := by
            gcongr
            exacts [by nlinarith, pi_le_four.trans h4, by norm_num]
        _ = (L ^ 2) ^ (2 * (j + 1)) := by ring
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h_sphere)
  case sum =>
    rify at h_card
    simp_all [pow_succ']
    grw [norm_sum_le, hf]
    simp
    bound
  case le =>
    simp (disch := positivity)
    bound [sq_nonneg (L - 1)]
  case basis =>
    simp [HasMatrixSize, apply_ite, complexBasis, Pi.single_apply, Matrix.one_apply]
    grind [norm_add_le, norm_one, norm_I]
  case trace =>
    simp
    linarith
  case close =>
    have h_entry (k : 𝔰.BesselIndex) : ‖ω₁ k‖ ≤ 1 ∧ ‖ω₂ k‖ ≤ 1 :=
      norm_apply_le_one_of_sq_add_sq_lt_one h_close k
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa using (h_entry k).1.trans (by linarith)
    · simpa using (norm_sub_le_of_le (h_entry k).1 (h_entry k).2).trans (by linarith)
  case md =>
    simp (disch := positivity) [← ofReal_norm, pow_right_comm]
    bound
  case vol =>
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]
    ring_nf
    bound

lemma RealPlaceSizes.mem_gauge_ofSize_iff (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {j : ℕ}
    {x : ℂ} : x ∈ (hF.gauge hρ).ofSize j ↔ ‖x‖ ≤ L ^ j := by sorry

theorem RealPlaceSizes.norm_leadingMinor_le_of_isNear (hF : RealPlaceSizes 𝔰 ρ s b) {l : ℕ}
    {γ y : 𝔰.G₁} (hy : hF.complexData.IsNear l y) (hγy : hF.complexData.IsNear l (γ⁻¹ * y))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    ‖leadingMinor (realFrameGram γ) j‖ ≤ ρ ^ (9 * 𝔰.n) := by sorry

def lengthAt (g : 𝔰.G₁) (y : 𝔰.BesselIndex → ℂ) : ℝ := ‖toLp 2 (g⁻¹.val.val *ᵥ y)‖

def inducedLength (g : 𝔰.G₁) (l : ℕ) (y : 𝔰.BesselIndex → ℂ) : ℝ :=
  ⨅ y' : {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'}, lengthAt g y'

def realDepth (a : Fin 𝔰.ϱ) (g g' : 𝔰.G₁) : ℝ :=
  ⨅ ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1},
    inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2

section Depth

variable {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {l : ℕ} {y : 𝔰.BesselIndex → ℂ} {t : ℝ}

lemma lengthAt_nonneg : 0 ≤ lengthAt g y := by sorry

lemma lengthAt_smul (c : ℂ) : lengthAt g (c • y) = ‖c‖ * lengthAt g y := by sorry

lemma inducedLength_nonneg : 0 ≤ inducedLength g l y := by sorry

lemma realDepth_nonneg : 0 ≤ realDepth a g g' := by sorry

lemma inducedLength_sq_lt_iff :
    inducedLength g l y ^ 2 < t ↔
      ∃ y' : 𝔰.BesselIndex → ℂ, CongrBelow l y y' ∧ lengthAt g y' ^ 2 < t := by sorry

lemma realDepth_lt_iff {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {t : ℝ} :
    realDepth a g g' < t ↔
      ∃ ζ ζ' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ CongrBelow a ζ ζ' ∧
        lengthAt g ζ ^ 2 + lengthAt g' ζ' ^ 2 < t := by sorry

lemma RealPlaceSizes.mem_stableProducts_iff (hF : RealPlaceSizes 𝔰 ρ s b) {a : Fin 𝔰.ϱ} {x y : 𝔰.G₁}
    {c : ℂ} :
    c ∈ hF.complexData.stableProducts a x y ↔
      ∃ ω ω' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ω ∧ ω (eStar a) = c ∧ CongrBelow a ω ω' ∧
        lengthAt x ω ^ 2 + lengthAt (x * y) ω' ^ 2 < 1 := by sorry

lemma RealPlaceSizes.stableProducts_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.stableProducts a x y = {c : ℂ | ‖c‖ ^ 2 * realDepth a x (x * y) < 1} := by sorry

lemma RealPlaceSizes.depth_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.depth a x y = ENNReal.ofReal (realDepth a x (x * y) / π) := by sorry

lemma RealPlaceSizes.lengthLeAt_of_lengthAt_le (hF : RealPlaceSizes 𝔰 ρ s b) {g : 𝔰.G₁} {i : ℕ}
    {y : 𝔰.BesselIndex → ℂ} (hρ : ρ ≤ L) (h : lengthAt g y ≤ L ^ i) :
    (hF.gauge hρ).LengthLeAt g i y := by sorry

lemma RealPlaceSizes.lengthAt_le_of_lengthLeAt (hF : RealPlaceSizes 𝔰 ρ s b) {g : 𝔰.G₁} {i : ℕ}
    {y : 𝔰.BesselIndex → ℂ} (hρ : ρ ≤ L) (h : (hF.gauge hρ).LengthLeAt g i y) :
    lengthAt g y ≤ √𝔰.r * L ^ i := by sorry

end Depth

end New.Floors

end RealPlaceGauge

end
