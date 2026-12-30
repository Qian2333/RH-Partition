import Lib.DiscreteSeries.Bruhat.FloorGroups
import Lib.General.Measure.IntegralOperators
import Lib.General.Measure.QuadricDisintegration

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Sum Function ENNReal Fintype FloorGroups Filter TraceOne Place U
  Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

def _root_.New.Floors.TraceOne.heisenbergElem : U T.splitGram :=
  let v := inclMatrix A (↑) *ᵥ p.1
  U.of H.2
      (eichlerMap T.splitGram (Pi.single (inl a) 1) (-v)
        (element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2)) <| by

    have h_trace : element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2 +
        star (element * star v ⬝ᵥ T.splitGram *ᵥ v - (p.2 : A)) =
          star (-v) ⬝ᵥ T.splitGram *ᵥ (-v) := by
      simp [IsHermitianUnit.conjTranspose_eq, ↓ star_dotProduct_mulVec_comm, mulVec_neg]
      grind
    obtain ⟨e, he⟩ :=
      exists_unitary_eq_eichlerMap (x := Pi.single (inl a) 1) H.conjTranspose_eq (by simp)
        (by simp [v, inclMatrix_val_mulVec]) h_trace
    rw [← he]
    exact e.2

@[local simp ↓]
lemma heisenbergElem_mulVec (w : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex → A) :
    let v := inclMatrix A (↑) *ᵥ p.1
    heisenbergElem (T := T) a p *ᵥ w =
      w + w (eStar a) • v +
        ((p.2 - element * star v ⬝ᵥ T.splitGram *ᵥ v) * w (eStar a) - star v ⬝ᵥ T.splitGram *ᵥ w) •
          Pi.single (inl a) 1 := by sorry

lemma heisenbergElem_mem_floorUnipotent : heisenbergElem (T := T) a p ∈ floorUnipotent a := by sorry

variable {a p q}

lemma mul_heisenbergElem (h : s ∈ floorGroup (a + 1)) :
    s * heisenbergElem a p =
      heisenbergElem a (s.val.val.toSquareBlockProp (a + 1 ≤ floorOf ·) *ᵥ p.1, p.2) * s := by sorry

lemma heisenbergElem_mul :
    (heisenbergElem a p * heisenbergElem a q : T.G) =
      heisenbergElem a
        (p.1 + q.1,
          p.2 + q.2 +
            skewPart
              (element * star (inclMatrix A (↑) *ᵥ q.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ
                p.1)) := by sorry

lemma exists_heisenbergElem_mulVec_eq {w : 𝔰.BesselIndex → A}
    (h_lower : ∀ j : 𝔰.BesselIndex, floorOf j < a → w j = 0) (h_top : w (eStar a) = 1)
    (h_isotropic : star w ⬝ᵥ T.splitGram *ᵥ w = 0) :
    ∃ p : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A,
      w = (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 := by sorry

lemma exists_col_eq_heisenbergElem (i : 𝔰.BesselIndex) (c : A) (h : g ∈ floorGroup a)
    (h_floor : floorOf i = a) (h_entry : g.val (eStar a) i * c = 1) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g *ᵥ Pi.single i c = (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 := by sorry

omit [TraceOne A] [IsHermitianUnit T.splitGram] in

lemma inv_mul_mem_floorGroup_succ (h : g⁻¹ * s ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a)
    (h_eq : g.val.val *ᵥ Pi.single (eStar a) 1 = s.val.val *ᵥ Pi.single (eStar a) 1) :
    g⁻¹ * s ∈ floorGroup (a + 1) := by sorry

lemma exists_heisenbergElem_mem_floorGroup
    (h : g ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g⁻¹ * heisenbergElem a p ∈ floorGroup (a + 1) := by sorry

lemma exists_floorGroup_mul_floorUnipotent
    (h : s ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
    ∃ g ∈ floorGroup (l + 1), ∃ ν ∈ floorUnipotent l, s = g * ν := by sorry

lemma exists_floorGroup_mul_unipotentBelow {j : ℕ} (hs : s ∈ partialUnitriangularGroup j) :
    ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν := by sorry

lemma _root_.New.mem_besselS : s ∈ besselS ↔ ∃ u ∈ besselU, ∃ h ∈ besselH, s = u * h := by sorry

lemma besselS_le_normalizer_besselU0 : T.besselS ≤ Subgroup.normalizer T.besselU0 := by sorry

lemma unipotentBelow_induction {C : ℕ → T.G → Prop} (h_one : C 0 1)
    (h_step : ∀ j : ℕ, ∀ γ ∈ floorUnipotent j, ∀ ν : T.G, C j ν → C (j + 1) (γ * ν)) (j : ℕ) :
    ∀ s ∈ unipotentBelow j, C j s := by sorry

lemma exists_eq_heisenbergElem_of_mem (h : g ∈ floorUnipotent a) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A, g = heisenbergElem a p := by sorry

lemma bijOn_mulVec_eStar (a : Fin 𝔰.ϱ) :
    Set.BijOn (fun u : T.G ↦ u.val.val *ᵥ Pi.single (eStar a) 1)
      (floorUnipotent a : Subgroup T.G)
      {y : 𝔰.BesselIndex → A |
        (∀ j : 𝔰.BesselIndex, floorOf j < a → y j = 0) ∧
        star y ⬝ᵥ T.splitGram *ᵥ y = 0 ∧
        star (Pi.single (inl a) 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ y = 1} := by sorry

omit [TraceOne A] H in

lemma prod_ofFn_mem_unipotentBelow {j : ℕ} {x : Fin j → T.G}
    (hx : ∀ l : Fin j, x l ∈ floorUnipotent l) : (List.ofFn x).prod ∈ unipotentBelow j := by sorry

lemma existsUnique_prod_of_mem_unipotentBelow {j : ℕ} {u : T.G} (hu : u ∈ unipotentBelow j) :
    ∃! x : Fin j → T.G, (∀ l : Fin j, x l ∈ floorUnipotent l) ∧ u = (List.ofFn x).prod := by sorry

lemma existsUnique_prod_of_mem_besselU {u : T.G} (hu : u ∈ besselU) :
    ∃! x : Fin 𝔰.ϱ → T.G, (∀ l : Fin 𝔰.ϱ, x l ∈ floorUnipotent l) ∧ u = (List.ofFn x).prod := by sorry

lemma heisenbergElem_inv :
    (heisenbergElem (T := T) a p)⁻¹ =
      heisenbergElem a
        (-p.1,
          skewPart
            (element *
              star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1) - p.2) := by sorry

lemma frameMatrix_heisenbergElem :
    frameMatrix (heisenbergElem (T := T) a p) =
      1 - vecMulVec (Pi.single a.castSucc 1) fun c : Fin (𝔰.ϱ + 1) ↦
        star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ Pi.single (𝔰.besselFrame c) 1 := by sorry

lemma simpleRootSum_conj_heisenbergElem (hs : s ∈ floorGroup (a + 1)) :
    simpleRootSum (s * heisenbergElem a p * s⁻¹) =
      -(star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ s) := by sorry

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

abbrev FloorGroups.floorVolume (l : ℕ) : Measure (𝔰.BesselIndex → A) :=
  Measure.map (fun v ↦ inclMatrix A (Subtype.val : {i // l ≤ floorOf i} → 𝔰.BesselIndex) *ᵥ v)
    volume

structure HyperbolicBasis where

  basisMatrix : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A

  gram_eq : basisMatrixᴴ * T * basisMatrix = planeSumGram (hyperbolicGram (Fin m) 1)

  card_eq : 𝔰.k + 1 = card ι + 2 * m + 2

  modulus_det : P.modulus T.det = 1

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

abbrev Place.weylLaw (l : ℕ) : Measure T.G :=
  (volume.withDensity fun c ↦ modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1)))).map fun c ↦
    (floorWeyl l c)⁻¹

lemma measurePreserving_inclMatrix (g : n ≃ k) : MeasurePreserving (inclMatrix A g *ᵥ ·) := by sorry

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in

lemma gram_inclMatrix {n : Type*} (g : n → k) (J : Matrix k k A) :
    (inclMatrix A g)ᴴ * J * inclMatrix A g = J.submatrix g g := by sorry

lemma map_inclMatrix_eq_floorVolume (f : n → 𝔰.BesselIndex)
    (hf_inj : Injective f := by intro; simp)
    (hf_range : ∀ i : 𝔰.BesselIndex, i ∈ Set.range f ↔ l ≤ floorOf i := by simp) :
    volume.map (inclMatrix A f *ᵥ ·) = floorVolume l := by sorry

lemma map_inclMatrix_middle_eq_floorVolume :
    volume.map (inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·) =
      floorVolume 𝔰.top := by sorry

abbrev FloorPairs (m : ℕ) : Type := Fin m ⊕ {i : Fin 𝔰.ϱ // b.val ≤ i}

def HyperbolicBasis.middleVector (j : Fin 2 ⊕ SplitIndex m ι) : 𝔰.BesselIndex → A
  | inl _ => 0
  | inr (inl i) => F.basisMatrix i j
  | inr (inr _) => 0

def HyperbolicBasis.floorBasis :
    Matrix 𝔰.BesselIndex (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) A :=
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}

  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))

  let order : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → (Fin 2 ⊕ SplitIndex m ι) ⊕ S ⊕ S :=
    inl ∘ inl ⊕ᵥ
      (Sum.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ Sum.map (inr ∘ inr ∘ inr) inr))
  inclMatrix A incl * F.basisMatrix.fromBlocks 0 0 (diagonal (n := S ⊕ S) 1) * inclMatrix A order

lemma HyperbolicBasis.col_floorBasis (j : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) :
    (F.floorBasis b).col j =
      match j with
      | inl i => F.middleVector (inl i)
      | inr (inl (inl c)) => F.middleVector (inr (inl c))
      | inr (inl (inr a)) => Pi.single (inl a) 1
      | inr (inr (inl i)) => F.middleVector (inr (inr (inl i)))
      | inr (inr (inr (inl c))) => F.middleVector (inr (inr (inr c)))
      | inr (inr (inr (inr a))) => Pi.single (eStar a) 1 := by sorry

lemma HyperbolicBasis.gram_floorBasis :
    (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
      planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) := by sorry

lemma HyperbolicBasis.measurePreserving_mulVec : MeasurePreserving (F.basisMatrix *ᵥ ·) := by sorry

lemma HyperbolicBasis.map_floorBasis_volume :
    volume.map (F.floorBasis b *ᵥ ·) = FloorGroups.floorVolume b := by sorry

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

def Place.heisenbergMeasure [H : IsHermitianUnit T.splitGram] (l : ℕ) : Measure (U T.splitGram) :=
  if h : l < 𝔰.ϱ then (volume.prod P.skewMeasure).map (heisenbergElem (T := T) ⟨l, h⟩) else dirac 1

lemma measurableSet_floorGroup : MeasurableSet (T.floorGroup l : Set T.G) := by sorry

@[simp]
lemma heisenbergMeasure_eq_dirac_one [H : IsHermitianUnit T.splitGram]
    (h : 𝔰.ϱ ≤ l) : heisenbergMeasure l = dirac (1 : T.G) := by sorry

@[fun_prop]
lemma continuous_orbitPoint : Continuous (orbitPoint b : T.G → 𝔰.BesselIndex → A) := by sorry

variable [H : IsHermitianUnit T.splitGram] in
instance : SFinite (heisenbergMeasure l : Measure T.G) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.1053786251._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.1053786251._hygCtx._hyg.6", "𝔰", "l", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.1053786251._hygCtx._hyg.13", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.1053786251._hygCtx._hyg.16", "P", "T", "H"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isClosedEmbedding_unitary_coe [H : IsHermitianUnit T.splitGram] :
    Topology.IsClosedEmbedding fun g : T.G ↦ (g : GL 𝔰.BesselIndex A).val := by sorry

lemma measurable_unitary_of_coe [H : IsHermitianUnit T.splitGram] {f : Z → T.G}
    (hf : Measurable fun z : Z ↦ (f z : GL 𝔰.BesselIndex A).val) : Measurable f := by sorry

@[fun_prop]
lemma continuous_weylElem [H : IsHermitianUnit T.splitGram] :
    Continuous (weylElem 𝔰.ϱ : (ℕ → Aˣ) → T.G) := by sorry

@[fun_prop]
lemma measurable_floorWeyl [H : IsHermitianUnit T.splitGram] :
    Measurable (floorWeyl l : A → T.G) := by sorry

@[fun_prop]
lemma continuous_heisenbergElem [H : IsHermitianUnit T.splitGram]
    {a : Fin 𝔰.ϱ} : Continuous (heisenbergElem (T := T) a) := by sorry

lemma measurePreserving_floor_block_mulVec [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup l) :
    MeasurePreserving fun v : { a // l ≤ floorOf a } → A ↦
      (s : GL 𝔰.BesselIndex A).val.toSquareBlockProp (l ≤ floorOf ·) *ᵥ v := by sorry

lemma ae_mem_floorUnipotent [H : IsHermitianUnit T.splitGram] :
    ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorUnipotent l := by sorry

lemma heisenbergMeasure_mconv_dirac [H : IsHermitianUnit T.splitGram] (h : s ∈ floorUnipotent l) :
    heisenbergMeasure l ∗ₘ dirac s = heisenbergMeasure l ∧
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l := by sorry

lemma dirac_mconv_heisenbergMeasure_comm [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup (l + 1)) :
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l ∗ₘ dirac s := by sorry

def descConv : ℕ → ℕ → Measure T.G
  | _, 0 => dirac 1
  | a, i + 1 => descConv (a + 1) i ∗ₘ σ a

def ascConv : ℕ → Measure T.G
  | 0 => dirac 1
  | j + 1 => ascConv j ∗ₘ σ j

instance (a i : ℕ) : SFinite (descConv σ a i) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3516158719._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3516158719._hygCtx._hyg.6", "𝔰", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3516158719._hygCtx._hyg.16", "T", "σ", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3516158719._hygCtx._hyg.72", "a", "i"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : SFinite (ascConv σ j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["A", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3212656186._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3212656186._hygCtx._hyg.6", "𝔰", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3212656186._hygCtx._hyg.16", "T", "σ", "inst._@.Lib.DiscreteSeries.Bruhat.FloorMeasures.3212656186._hygCtx._hyg.72", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {σ}

lemma lintegral_mconv_dirac (f : T.G → ℝ≥0∞) :
    lintegral (μ ∗ₘ dirac s) f = ∫⁻ x : T.G, f (x * s) ∂μ := by sorry

lemma lintegral_dirac_mconv (f : T.G → ℝ≥0∞) (s : T.G) :
    lintegral (dirac s ∗ₘ μ) f = ∫⁻ x : T.G, f (s * x) ∂μ := by sorry

lemma lintegral_eq_of_dirac_mconv_eq {t : T.G} (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) :
    lintegral μ f = ∫⁻ x : T.G, f (s⁻¹ * x * t) ∂μ := by sorry

lemma lintegral_mconv_symm (hf : Measurable f) :
    lintegral (μ ∗ₘ ν) f = ∫⁻ y : T.G, ∫⁻ x : T.G, f (x * y) ∂μ ∂ν := by sorry

lemma mconv_apply_eq_lintegral {Y : Set T.G} (hY : MeasurableSet Y) :
    (μ ∗ₘ ν) Y = ∫⁻ y : T.G, μ {x : T.G | x * y ∈ Y} ∂ν := by sorry

omit [SFinite μ] in

lemma ae_mem_mconv (hμ : ∀ᵐ x : T.G ∂μ, x ∈ S) (hν : ∀ᵐ x : T.G ∂ν, x ∈ S)
    (hS : MeasurableSet (S : Set T.G) := by exact measurableSet_floorGroup) :
    ∀ᵐ x : T.G ∂μ ∗ₘ ν, x ∈ S := by sorry

lemma mconv_comm_of_ae (h : ∀ᵐ s : T.G ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by sorry

lemma descConv_add (i j a : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by sorry

lemma descConv_succ (i : ℕ) : descConv σ 0 (i + 1) = σ i ∗ₘ descConv σ 0 i := by sorry

omit [TopologicalSpace A] [Place A] [SFinite μ] in

lemma exists_ne_zero_of_ae {p : T.G → Prop} (h : ∀ᵐ x : T.G ∂μ, p x) (hf : lintegral μ f ≠ 0) :
    ∃ x : T.G, p x ∧ f x ≠ 0 := by sorry

abbrev HyperbolicBasis.floorQuadricMeasure [_H : IsHermitianUnit T.splitGram]
    (β : skewAdjoint A := skewUnitMul (T.splitGram (𝔰.besselFrame b) (𝔰.besselFrame b))
      (IsHermitian.apply IsHermitianUnit.conjTranspose_eq (𝔰.besselFrame b) (𝔰.besselFrame b))) :
    Measure (𝔰.BesselIndex → A) :=
  (quadricMeasure (hyperbolicGram (FloorPairs b m) 1) β).map (F.floorBasis b *ᵥ ·)

lemma HyperbolicBasis.isDisintegration_floorVolume [H : IsHermitianUnit T.splitGram]
    {μ : Measure (𝔰.BesselIndex → A)} (hμ : μ = FloorGroups.floorVolume b) :
    IsDisintegration μ T.splitGram (F.floorQuadricMeasure b ·) := by sorry

lemma exists_factor_orbitPoint [StandardBorelSpace Z] [Nonempty Z] {Φ : T.G → Z} (hΦ : Measurable Φ)
    (h_inv : (partialUnitriangularGroup (b + 1) ⊓ floorGroup b).FixesLeft Φ) :
    ∃ Ψ : (𝔰.BesselIndex → A) → Z, Measurable Ψ ∧ ∀ σ ∈ floorGroup b, Φ σ = Ψ (orbitPoint b σ) := by sorry

lemma ae_descConv_mem (h : ∀ {l : ℕ}, ∀ᵐ x : T.G ∂σ l, x ∈ floorGroup l) :
    ∀ᵐ x : T.G ∂descConv σ l i, x ∈ floorGroup l := by sorry

variable [H : IsHermitianUnit T.splitGram]

lemma ascConv_heisenbergMeasure_dirac_comm :
    ∀ s ∈ T.floorGroup j,
      dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j ∗ₘ dirac s := by sorry

lemma ascConv_heisenbergMeasure_succ :
    (ascConv heisenbergMeasure (j + 1) : Measure T.G) =
      heisenbergMeasure j ∗ₘ ascConv heisenbergMeasure j := by sorry

lemma ascConv_heisenbergMeasure_invariant (hs : s ∈ unipotentBelow j) :
    ascConv heisenbergMeasure j ∗ₘ dirac s = ascConv heisenbergMeasure j ∧
    dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j := by sorry

lemma ae_ascConv_mem_unipotentBelow :
    ∀ᵐ x : T.G ∂ascConv heisenbergMeasure j, x ∈ T.unipotentBelow j := by sorry

lemma Place.lintegral_damped_fourier_le (ξ : A) {G : A → ℝ} (hG : Continuous G)
    (hG_int : Integrable G) (hG_pos : 0 ≤ G) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖(‖∫ w : ι → A, P.ψ (ξ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i : ι, G (v i) : ℂ)‖ₑ ≤
      (∫⁻ a : A, ‖∫ v : A, G v * P.ψ (star v * ξ * a)‖ₑ) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by sorry

lemma Place.plancherel_inequality (η : Aˣ) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖∫ w : ι → A, P.ψ (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2 ≤
      (P.kernelBound / P.modulus η) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by sorry

end New.Floors

end
