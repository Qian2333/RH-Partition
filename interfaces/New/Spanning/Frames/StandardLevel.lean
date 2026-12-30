import Lib.SiegelWeil.OneVector.StandardQuadrics
import New.Spanning.Frames.QuadricPlancherel
import New.Spanning.Unfolding.BesselLevelStructure

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Fintype PlaceData FloorGroups Pointwise Place
  SemilocalField Finset

section TailVector

variable {A : Type} {𝔰 : Shape} [CommRing A] [StarRing A]

def vectorOfLastEntry (π : Aˣ) (t : A) (x : 𝔰.κ → A) : 𝔰.BesselIndex → A :=
  (besselLatticeBasis 𝔰 π)⁻¹.val *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))

variable {π : Aˣ} {N t : A} {x : 𝔰.κ → A}

lemma form_vectorOfLastEntry (hN : π * star ↑π = N) :
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
    let e : 𝔰.BesselIndex → A := vectorOfLastEntry π t x

    star e ⬝ᵥ J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧

    (J *ᵥ e) 𝔰.z = t := by sorry

@[fun_prop]
lemma continuous_vectorOfLastEntry [TopologicalSpace A] [MeasureSpace A] [P : Place A] :
    Continuous fun z : A × (𝔰.κ → A) ↦ vectorOfLastEntry π z.1 z.2 := by sorry

end TailVector

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

abbrev PlaceData.congruenceSubgroup : Subgroup (U T.splitGram) :=
  unitaryLevel O F.levelUnit T.splitGram

variable (𝔰 g) in

abbrev IntegralPlace.congruentPairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A)) :=
  {ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) |
    ω.1 ∈ intVectors P.integers 𝔰.BesselIndex ∧ g⁻¹.val • (ω.1 - ω.2) ∈ intVectors P.integers
      𝔰.BesselIndex}

lemma IntegralPlace.isOpen_congruentPairs_and_isCompact_closure :
    IsOpen (P.congruentPairs 𝔰 g) ∧ 0 ∈ P.congruentPairs 𝔰 g ∧
      IsCompact (closure (P.congruentPairs 𝔰 g)) := by sorry

structure IntegralPlace.IsLatticeData : Prop where

  integral_data :
      IsUnimodular integers T.splitGram ∧ IsIntMatrix integers F.basisMatrix ∧ F.levelUnit.1 ∈
        integers ∧
        star F.levelUnit.1 = F.levelUnit

  volume_le_and_boxSet_closePairs_positions_eq :
      volume P.intUnits ≤ F.topFloorMeasure F.boxSet ∧
      F.boxSet = unitaryLevel integers 1 T.splitGram ∧
      F.measureH F.boxSet = 1 ∧
      F.closePairs = P.congruentPairs 𝔰 F.levelUnit ∧
      F.positions = {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * F.congruenceSubgroup

  exists_isotropic : ∃ u : 𝔰.BesselIndex → A,
    star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧ u (𝔰.besselFrame 𝔰.top) = 0

class IntegralPlace.IsLargeLatticeData (F : PlaceData ι T (m + 1)) :
  Prop extends P.IsLatticeData F where

  zeta_le_and_le_card :
      idealZeta P.integers m ^ 𝔰.n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) ∧
      m < 9 * 𝔰.n ∧
      53 * 𝔰.n ≤ Fintype.card ι

  psi_add_star (x : A) : P.ψ (x + star x) = 1

  unimodular : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant

omit [IsHermitianUnit T.splitGram] in

lemma IntegralPlace.exists_right_invariant_measure_besselH :
    ∃ η : Measure T.G,
      SFinite η ∧
      η (unitaryLevel integers 1 T.splitGram) = 1 ∧
      (∀ᵐ x : T.G ∂η, x ∈ T.besselH) ∧
      (∀ s ∈ T.besselH, η ∗ₘ dirac s = η) ∧
      ∀ y : T.G, η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ unitaryLevel integers 1 T.splitGram} ≤
        1 := by sorry

lemma IntegralPlace.exists_isIntMatrix_hyperbolicBasis {N : A} (hN : N ∈ P.integers)
    (hN_star : star N = N) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ B : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m,
      IsIntMatrix P.integers B.basisMatrix ∧ B.basisMatrix (inr ()) = Pi.single (inl 1) 1 := by sorry

omit [IsHermitianUnit T.splitGram] in

lemma IntegralPlace.isIntMatrix_floorBasis {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix) (b : Fin 𝔰.n) :
      IsIntMatrix P.integers (B.floorBasis b) := by sorry

omit [IsHermitianUnit T.splitGram] in

lemma HyperbolicBasis.floorBasis_mulVec_eq_zero (B : HyperbolicBasis ι T m) {b : Fin 𝔰.n}
    (v : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) {i : 𝔰.BesselIndex}
    (hi : floorOf i < b) : (B.floorBasis b *ᵥ v) i = 0 := by sorry

omit [DecidableEq ι] in

lemma IntegralPlace.star_dotProduct_mulVec_mem_integers {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : star v ⬝ᵥ J *ᵥ w ∈ P.integers := by sorry

omit [DecidableEq ι] in

lemma IntegralPlace.isIntMatrix_vecMulVec_star_vecMul {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : IsIntMatrix P.integers (vecMulVec v (star w ᵥ* J)) := by sorry

omit [DecidableEq ι] in

lemma IntegralPlace.flatChart_mem_intVectors {J : Matrix ι ι A} (hJ : IsIntMatrix P.integers J)
    {β a : skewAdjoint A} (hβ : (β : A) ∈ P.integers) (ha : (a : A) ∈ P.integers)
    {t : Aˣ} (ht : t.val ∈ P.integers) (ht_inv : t⁻¹.val ∈ P.integers)
    {w : ι → A} (hw : w ∈ intVectors P.integers ι) :
    flatChart J β ((t, w), a) ∈ intVectors P.integers (Fin 2 ⊕ ι) := by sorry

lemma IntegralPlace.topEichler_mem_unitaryLevel_one (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {e : 𝔰.BesselIndex → A}
    (he : e ∈ intVectors P.integers 𝔰.BesselIndex) {r : Aˣ} (hr_inv : r⁻¹.val ∈ P.integers)
    (he_last : e 𝔰.z = r) :
    topEichler hu_dual hu_last e ∈ unitaryLevel P.integers 1 T.splitGram := by sorry

lemma IntegralPlace.exists_measure_floorGroup_top (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    ∃ θ : Measure T.G,
      SFinite θ ∧
      (∀ᵐ x : T.G ∂θ, x ∈ T.floorGroup 𝔰.ϱ) ∧
      θ.map (orbitPoint 𝔰.top) = B.floorQuadricMeasure 𝔰.top ∧
      volume P.intUnits ≤ θ (unitaryLevel P.integers 1 T.splitGram) := by sorry

theorem IntegralPlace.exists_isLatticeData {N : A}
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram] (hN : N ∈ integers ∧ star N = N)
    (hg : g.val ∈ integers ∧ star g.val = g) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ F : PlaceData ι (latticeMiddleGram 𝔰 N) m, P.IsLatticeData F ∧ F.levelUnit = g := by sorry

namespace IntegralPlace.IsLargeLatticeData

variable {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]

theorem closePairs_eq : F.closePairs = P.congruentPairs 𝔰 F.levelUnit := by sorry

lemma two_le_two_div_modulus {α : Aˣ} (hα : α.val ∈ integers) : 2 ≤ 2 / P.modulus α := by sorry

lemma inv_modulus_pow_le (α : Aˣ) (j : ℕ) : (P.modulus (α ^ j).val)⁻¹ ≤ (2 / P.modulus α) ^ j := by sorry

include h in

lemma idealZeta_mul_inv_modulus_pow_le {α : Aˣ} (hα : α.val ∈ integers) {j n k : ℕ}
    (hk : j * n + 1 ≤ k) :
    idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ n ≤ (2 / P.modulus α) ^ k := by sorry

theorem boxSet_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by sorry

include h in

theorem isUnimodular_splitGram : IsUnimodular integers T.splitGram := by sorry

theorem isIntMatrix_basisMatrix : IsIntMatrix integers F.basisMatrix := by sorry

include h in

theorem idealZeta_le_two : idealZeta P.integers m ≤ 2 := by sorry

include h in

theorem star_dotProduct_splitGram_mulVec_mem {v w : 𝔰.BesselIndex → A}
    (hv : v ∈ intVectors integers 𝔰.BesselIndex) (hw : w ∈ intVectors integers 𝔰.BesselIndex) :
    star v ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by sorry

include h in

lemma exists_kernel_isDisintegration_coordinateBox_le :
    ∃ q : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel q ∧
      IsDisintegration volume 1 q ∧
      ∀ (β : skewAdjoint A) (u : Aˣ),
        q β (coordinateBox (Fin F.blockRank) {x : A | u.val * x ∈ P.integers}) ≤
          idealZeta P.integers m * (P.modulus u)⁻¹ ^ (2 * m + 3) := by sorry

lemma mem_of_mem_productDifferences {c : A} (hc : c ∈ F.productDifferences) : c ∈ P.integers := by sorry

lemma exists_intGL_mulVec_mem_commonVectors {x y u k : T.G}
    (hx : x ∈ unitaryLevel integers 1 T.splitGram)
    (hu : u ∈ T.besselU) (hk : k ∈ F.congruenceSubgroup) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A)
    {d : ℕ} (σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin d ≃ F.FreeIndex) :
    ∃ V ∈ intGL F.FreeIndex P.integers, ∀ t ∈ intVectors P.integers (Fin d),
      V.val.submatrix id (σ ∘ inr) *ᵥ t ∈ F.commonVectors x (y⁻¹ * u * y * k) v := by sorry

lemma exists_isCommonBound {α : Aˣ} (hα : α.val ∈ integers) {S : Size T}
    (hS : ∀ j : ℕ, S.ofSize j = {c : A | α ^ j * c ∈ integers}) {x z : T.G} (hx : x ∈ F.boxSet)
    (hz : z ∈ F.positions) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A) :
    ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound S (2 / P.modulus α) (F.commonVectors x z v) φ := by sorry

@[simp]
def gauge (α : Aˣ := 1) (hα : α.1 ∈ integers := by simp)
    (sα : star α.1 = α := by simp [*] <;> ring) :
    Gauge F where
  ofSize j := {x : A | α ^ j * x ∈ integers}
  loss := 2 / P.modulus α
  mul_mem_ofSize hx hy := by grind [integers.mul_mem hx hy]
  sum_mem_ofSize := by simp_all [pow_succ', mul_assoc, mul_sum, mul_mem, sum_mem]
  neg_mem_iff_and_star_mem_iff := by
             refine ⟨by simp, fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> simpa [sα] using isAdelic.1.1 hx
  zero_one_mem_ofSize := by simp [pow_mem hα]
  splitGram_and_inv_mem := by
          simp [hα, h.integral_data.1.isIntMatrix _,
            h.integral_data.1.isUnit_det_and_isIntMatrix_inv.2 _, mul_mem]
  isCompact_ofSize j := isCompact_O.preimage_smul (α ^ j)
  two_le_loss := two_le_two_div_modulus hα
  loss_ne_top := by simp [div_eq_top]
  pairs_le := h.zeta_le_and_le_card.2.1
  one_le_kernelBound := by simp [data_normalised]
  levelUnit_mem_ofSize := by simp [hα, h.integral_data, mul_mem]
  hasMatrixSize_basisMatrix := by simp [hα, h.integral_data.2.1 _, Size.HasMatrixSize, mul_mem]
  traceOne_div_mem_ofSize := by simp [hα, data_normalised, mul_mem]
  hasMatrixSize_boxSet := by
          simp_all [h.volume_le_and_boxSet_closePairs_positions_eq, unitaryLevel, mem_intGL,
            -Sum.forall, Size.HasMatrixSize, mul_mem]
  mem_vecsOfSize_of_mem_closePairs ω₁ ω₂ hω := by
    rw [closePairs_eq] at hω
    exact ⟨fun i ↦ mul_mem (pow_mem hα 1) (hω.1 i), fun i ↦ mul_mem (pow_mem hα 1) (hω.2 i)⟩
  exists_unit_smul_mem_closePairs i hM := by

    have h_inv : (α : A) ^ (i + 2) * (α ^ (i + 1))⁻¹.val = α := by
      rw [pow_succ', mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one]
    refine ⟨α ^ (i + 1), by rwa [Set.mem_ofPred, h_inv], fun ω₁ h₁ ω₂ h₂ ↦ ?_⟩
    rw [closePairs_eq]
    refine ⟨fun k ↦ by simpa [pow_succ', mul_assoc] using mul_mem hα (h₁ k), fun k ↦ ?_⟩
    convert integers.mul_mem hM (integers.sub_mem (h₁ k) (h₂ k)) using 1
    simp
    ring
  modulus_le j u hu := (inv_modulus_pow_le α j).trans'
         (by simpa [mul_comm] using modulus_le_one (α ^ j * u) hu)
  volume_ofSize_le j := (volume_setOf_mul_mem (α ^ j)).trans_le <| (inv_modulus_pow_le α j).trans <|
    by
           bound [one_le_two.trans (two_le_two_div_modulus hα)]
  two_mul_blockRank_le := by
    obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
    simp only [blockRank]
    lia
  exists_blockKernel := by
                 obtain ⟨l, h_sfinite, h_dis, h_mass⟩ :=
                   h.exists_kernel_isDisintegration_coordinateBox_le
                 exact ⟨l, h_sfinite, h_dis, fun β j ↦
                   (h_mass β (α ^ j)).trans
                     (h.idealZeta_mul_inv_modulus_pow_le hα (by simp only [blockRank]; nlinarith))⟩
  exists_commonBound _ hx _ hz := h.exists_isCommonBound hα (fun _ ↦ rfl) hx hz

theorem leadingMinor_mem_of_isNear {l : ℕ} {γ y : T.G} (hy : F.IsNear l y)
    (hγy : F.IsNear l (γ⁻¹ * y)) {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (γ.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) j ∈ P.integers := by sorry

include h in

lemma exists_mul_heisenbergElem_mem_unitaryLevel_iff
    (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ) {S : Subgroup T.G}
    (hS : S ≤ unipotentBelow a) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A)
    (β : skewAdjoint A) :
    (∃ u ∈ S, u * P.heisenbergElem (T := T) a (v, β) ∈ unitaryLevel integers g T.splitGram) ↔
      (∀ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, g⁻¹.val * v i ∈ integers) ∧
      g⁻¹.val * (β : A) ∈ integers := by sorry

theorem heisenbergMeasure_eq_floorModulus (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ)
    {S : Subgroup T.G} (hS : S ≤ unipotentBelow a) :
    heisenbergMeasure a
        {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      F.floorModulus a g := by sorry

theorem ascConv_unitaryLevel (hg : g.val ∈ integers ∧ star g.val = g) (j : ℕ) (hj : j ≤ 𝔰.ϱ) :
    ascConv heisenbergMeasure j (unitaryLevel integers g T.splitGram : Set (U T.splitGram)) =
      ∏ l ∈ Finset.range j, F.floorModulus l g := by sorry

variable {c : T.G} {θ : Measure T.G} [SFinite θ]

theorem ascConv_mconv_unitaryLevel_coset (hg : g.val ∈ integers ∧ star g.val = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ)
        {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l g) *
        θ {y : T.G | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel integers g T.splitGram} := by sorry

theorem groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := by sorry

lemma mul_le_mconv_boxSet (σ θ : Measure T.G) [SFinite θ] :
    σ F.boxSet * θ F.boxSet ≤ (σ ∗ₘ θ) F.boxSet := by sorry

lemma volume_intUnits_le_weylLaw_boxSet (l : ℕ) : volume P.intUnits ≤ weylLaw l F.boxSet := by sorry

theorem le_partialGroupMeasure_boxSet (i l : ℕ) (hl : l + i = 𝔰.ϱ) :
    volume P.intUnits ^ (i + 1) ≤ F.partialGroupMeasure l (i + 2) F.boxSet := by sorry

instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ι", "𝔰", "inst._@.New.Spanning.Frames.StandardLevel.1007802990._hygCtx._hyg.4", "inst._@.New.Spanning.Frames.StandardLevel.1007802990._hygCtx._hyg.7", "m", "A", "inst._@.New.Spanning.Frames.StandardLevel.1007802990._hygCtx._hyg.14", "inst._@.New.Spanning.Frames.StandardLevel.1007802990._hygCtx._hyg.17", "P", "T", "inst._@.New.Spanning.Frames.StandardLevel.1007802990._hygCtx._hyg.24", "F", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
