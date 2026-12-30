import Lib.DiscreteSeries.Bruhat.FloorMeasures
import New.Spanning.Frames.Lengths

noncomputable section

namespace New.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

structure PlaceData extends HyperbolicBasis ι T m where

  topFloorMeasure : Measure T.G

  measureH : Measure T.G

  levelUnit : Aˣ

  closePairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A))

  boxSet : Set T.G

  positions : Set T.G

  [sFinite_topFloorMeasure : SFinite topFloorMeasure]

  [sFinite_measureH : SFinite measureH]

  [neZero_measureH : NeZero measureH]

  topFloorMeasure_mem_and_map_eq :
      (∀ᵐ x : T.G ∂topFloorMeasure, x ∈ floorGroup 𝔰.ϱ) ∧
      topFloorMeasure.map (orbitPoint 𝔰.top) = toHyperbolicBasis.floorQuadricMeasure 𝔰.top

  measureH_mem_and_invariant_and_le_one :
      (∀ᵐ x : T.G ∂measureH, x ∈ besselH) ∧
      (∀ s ∈ besselH, measureH ∗ₘ dirac s = measureH) ∧
      ∀ g : T.G, measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ boxSet} ≤ 1

  star_levelUnit : star levelUnit.1 = levelUnit

  isOpen_closePairs_and_zero_mem_and_isCompact_closure :
    IsOpen closePairs ∧ 0 ∈ closePairs ∧ IsCompact (closure closePairs)

  isCompact_boxSet_and_measurableSet_positions : IsCompact boxSet ∧ MeasurableSet positions

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

attribute [instance] sFinite_topFloorMeasure sFinite_measureH neZero_measureH

lemma ae_topFloorMeasure_mem_floorGroup (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.topFloorMeasure,
  x ∈ floorGroup 𝔰.ϱ := by sorry

lemma map_orbitPoint_topFloorMeasure (F : PlaceData ι T m) :
    F.topFloorMeasure.map (orbitPoint 𝔰.top) = F.floorQuadricMeasure 𝔰.top := by sorry

lemma ae_measureH_mem_besselH (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.measureH, x ∈ besselH := by sorry

lemma measureH_mconv_dirac (F : PlaceData ι T m) {s : T.G} (hs : s ∈ besselH) :
    F.measureH ∗ₘ dirac s = F.measureH := by sorry

lemma measureH_setOf_mul_mem_boxSet_le_one (g : T.G) :
    F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ F.boxSet} ≤ 1 := by sorry

def floorMeasure (l : ℕ) : Measure T.G :=
  if l < 𝔰.ϱ then weylLaw l ∗ₘ heisenbergMeasure l
  else if l = 𝔰.ϱ then F.topFloorMeasure
  else if l = 𝔰.n then F.measureH
  else dirac 1

instance : SFinite (F.floorMeasure l) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.3", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.6", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.9", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.12", "P", "ι", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.18", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.21", "𝔰", "T", "m", "inst._@.New.Spanning.Frames.Levels.1082812378._hygCtx._hyg.30", "l", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev partialGroupMeasure : ℕ → ℕ → Measure T.G :=
  descConv fun a : ℕ ↦ heisenbergMeasure a ∗ₘ F.floorMeasure a

abbrev groupMeasure : Measure T.G := F.partialGroupMeasure 0 (𝔰.ϱ + 2)

@[simp]
abbrev quotientMeasureFrom (l : ℕ) : Measure T.G := descConv F.floorMeasure l (𝔰.ϱ + 2 - l)

def IsNear (j : ℕ) (g : T.G) : Prop := ∃ ξ ∈ T.partialUnitriangularGroup j, ξ * g ∈ F.boxSet

abbrev blockRank (_ : PlaceData ι T m) : ℕ := 2 * m + 2

abbrev FreeIndex : Type := Fin (card ι - 2 * F.blockRank)

def freeIndex (i : F.FreeIndex) : ι :=
  (equivFin ι).symm (i.castLE (Nat.sub_le (card ι) (2 * F.blockRank)))

abbrev orthonormalPart : Matrix 𝔰.BesselIndex F.FreeIndex A :=
  fromRows 0 ((F.basisMatrix.toCols₂.toCols₂.toCols₁.submatrix id F.freeIndex).fromRows 0)

abbrev IsShortFrom (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω) ∈ F.closePairs

def IsStable (l : ℕ) (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  IsOrthogonalBelow l ω ∧ ∃ ω' : 𝔰.BesselIndex → A,
    CongrBelow l ω ω' ∧ (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω') ∈ F.closePairs

def stableProducts (a : Fin 𝔰.ϱ) (x y : T.G) : Set A :=
  (fun ω : 𝔰.BesselIndex → A ↦ ω (eStar a)) ''
    {ω : 𝔰.BesselIndex → A | F.IsStable a x (x * y) ω}

def depth (a : Fin 𝔰.ϱ) (x y : T.G) : ℝ≥0∞ := (volume (F.stableProducts a x y))⁻¹

abbrev volumeExponent : ℕ := card F.FreeIndex - (3 * 𝔰.n + 1 + m)

def depthWeight (j : ℕ) (x y : T.G) : ℝ≥0∞ :=
  ∏ a : Fin 𝔰.ϱ with a.val < j, (F.depth a x y)⁻¹ ^ F.volumeExponent

def commonVectors (g z : T.G) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A) : Set (F.FreeIndex → A) :=
  {ω : F.FreeIndex → A | v *ᵥ ω = 0 ∧ F.IsShortFrom g (g * z) (F.orthonormalPart *ᵥ ω)}

def productDifferences : Set A :=
  {c : A | ∃ z ∈ F.closePairs, ∃ z' ∈ F.closePairs,
    c = F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2)}

structure IsCommonBound (S : Size T) (Λ : ℝ≥0∞) (W : Set (F.FreeIndex → A))
    (φ : (F.FreeIndex → A) → ℝ≥0∞) : Prop where

  measurable : Measurable φ

  inv_volume_le (u : F.FreeIndex → A) :
    (volume ((fun ω : F.FreeIndex → A ↦ star u ⬝ᵥ ω) '' W))⁻¹ ≤ φ u

  volume_le (u : F.FreeIndex → A) :
    volume {c : A | ∀ ω ∈ W, star (c • u) ⬝ᵥ ω ∈ F.productDifferences} ≤ φ u

  lintegral_le (j : ℕ) :
    ∫⁻ u : F.FreeIndex → A in S.vecsOfSize j, φ u ^ F.volumeExponent ≤ Λ ^ (99 * 𝔰.n * (j + 1))

def floorModulus (l : ℕ) (g := F.levelUnit) : ℝ≥0∞ :=
  P.modulus g ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))) * P.modulus g ^ (2⁻¹ : ℝ)

variable {F}

def floorIndexEnum (a : Fin 𝔰.ϱ) :
    Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → 𝔰.BesselIndex :=
  ![.inl a, eStar a] ⊕ᵥ Subtype.val

def upperGram (l : ℕ) :
    Matrix {i : 𝔰.BesselIndex // l ≤ floorOf i} {i : 𝔰.BesselIndex // l ≤ floorOf i} A :=
  T.splitGram.submatrix Subtype.val Subtype.val

lemma floorIndexEnum_injective (a : Fin 𝔰.ϱ) : Injective (floorIndexEnum a) := by sorry

lemma mem_range_floorIndexEnum (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    i ∈ Set.range (floorIndexEnum a) ↔ a.val ≤ floorOf i := by sorry

omit [IsHermitianUnit T.splitGram] [TopologicalSpace A] [MeasureSpace A] [Place A] in

lemma gram_inclMatrix_floorIndexEnum (a : Fin 𝔰.ϱ) :
    (inclMatrix A (floorIndexEnum a))ᴴ * T.splitGram * inclMatrix A (floorIndexEnum a) =
      planeSumGram (upperGram (T := T) (a + 1)) := by sorry

lemma floorQuadricMeasure_castSucc_eq_map (a : Fin 𝔰.ϱ) :
    F.floorQuadricMeasure a.castSucc =
      (quadricMeasure (upperGram (T := T) (a + 1)) 0).map
        (inclMatrix A (floorIndexEnum a) *ᵥ ·) := by sorry

lemma inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec (a : Fin 𝔰.ϱ) (t : Aˣ)
    (u : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) (β : skewAdjoint A) :
    inclMatrix A (floorIndexEnum a) *ᵥ
        flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      (heisenbergElem (T := T) a (u, β)).val.val *ᵥ
        (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 := by sorry

lemma measurePreserving_orbitPoint {F : PlaceData ι T m} (b : Fin 𝔰.n) :
    MeasurePreserving (orbitPoint b) (F.floorMeasure b) (F.floorQuadricMeasure b) := by sorry

lemma measurePreserving_mulVec_orbitPoint {s : T.G} {F : PlaceData ι T m} (b : Fin 𝔰.n)
    (hs : s ∈ floorGroup b) :
    MeasurePreserving (s *ᵥ orbitPoint b ·) (F.floorMeasure b) (F.floorQuadricMeasure b) := by sorry

lemma ae_floorMeasure_mem : ∀ᵐ x : T.G ∂F.floorMeasure l, x ∈ floorGroup l := by sorry

@[congr]
lemma lintegral_floorMeasure_congr {μ : Measure T.G} (hμ : F.floorMeasure l = μ)
    (h_eq : ∀ σ ∈ floorGroup l, f σ = Φ σ) :
    lintegral (F.floorMeasure l) f = lintegral μ Φ := by sorry

@[simp]
lemma floorMeasure_top : F.floorMeasure 𝔰.n = F.measureH := by sorry

lemma quotientMeasureFrom_eq_succ_mconv :
    F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by sorry

lemma descConv_floorMeasure_succ {F : PlaceData ι T m} (h : l < 𝔰.ϱ) :
    descConv F.floorMeasure l (i + 1) =
      (weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i) ∗ₘ heisenbergMeasure l := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in

lemma weylRatio_succ_mul_floorWeyl_inv (hj : j < 𝔰.ϱ) (p q : ℕ → Aˣ) (c : Aˣ) :
    weylRatio (j + 1) p q * (floorWeyl j ((p j / q j).val * c : A))⁻¹ =
      (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) := by sorry

lemma lintegral_weylRatio_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hΦ : Measurable Φ) :
    ∫⁻ x : T.G, Φ (weylRatio j p q * x) ∂F.quotientMeasureFrom 0 =
      (∏ a ∈ Finset.range j, modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))) *
        ∫⁻ x : T.G, Φ x ∂F.quotientMeasureFrom 0 := by sorry

lemma lintegral_floorMeasure_mul_right {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}
    {F : PlaceData ι T m} (hS : floorGroup l ≤ S)
    (hf_inv : (partialUnitriangularGroup (l + 1) ⊓ S).FixesLeft f)
    (hs : s ∈ partialUnitriangularGroup l ⊓ S) (hf : Measurable f := by fun_prop) :
    ∫⁻ x : T.G, f (x * s) ∂F.floorMeasure l = ∫⁻ x : T.G, f x ∂F.floorMeasure l := by sorry

lemma ae_partialGroupMeasure_mem {F : PlaceData ι T m} :
    ∀ᵐ x : T.G ∂F.partialGroupMeasure l i, x ∈ floorGroup l := by sorry

lemma partialGroupMeasure_mconv_dirac {s : T.G} {F : PlaceData ι T m} (h : l + i = 𝔰.ϱ + 2)
    (hs : s ∈ floorGroup l) :
    F.partialGroupMeasure l i ∗ₘ dirac s = F.partialGroupMeasure l i := by sorry

instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.3", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.6", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.9", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.12", "P", "ι", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.18", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.21", "𝔰", "T", "m", "inst._@.New.Spanning.Frames.Levels.2981540237._hygCtx._hyg.30", "F"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma partialGroupMeasure_zero_eq {F : PlaceData ι T m} :
    F.partialGroupMeasure 0 j = ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := by sorry

lemma floorMeasure_ne_zero {F : PlaceData ι T m} (l : ℕ) : F.floorMeasure l ≠ 0 := by sorry

lemma partialGroupMeasure_ne_zero {F : PlaceData ι T m} : F.partialGroupMeasure l i ≠ 0 := by sorry

lemma lintegral_mul_left_eq_of_factor {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ] {s : T.G}
    {S : Subgroup T.G} {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} [F.groupMeasure.IsHaarMeasure]
    (h_factor : F.groupMeasure = ρ ∗ₘ ν) (hρ_mem : ∀ᵐ y : T.G ∂ρ, y ∈ S)
    (hρ_right : ∀ t ∈ S, ρ ∗ₘ dirac t = ρ) (hs : dirac s ∗ₘ ρ = ρ ∗ₘ dirac s) (hΦ : Measurable Φ)
    (hΦ_inv : S.FixesLeft Φ) :
    ∫⁻ g : T.G, Φ (s * g) ∂ν = lintegral ν Φ := by sorry

lemma lintegral_partialGroupMeasure_weylElem_inv_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m}
    [F.groupMeasure.IsHaarMeasure] (p : ℕ → Aˣ) (hΦ : Measurable Φ)
    (hΦ_inv : (floorGroup j).FixesLeft Φ) (hj : j ≤ 𝔰.ϱ + 2 := by lia) :
    ∫⁻ g : T.G, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j =
      ∫⁻ g : T.G, Φ g ∂F.partialGroupMeasure 0 j := by sorry

end PlaceData

end LevelGauge

end New.Floors

end
