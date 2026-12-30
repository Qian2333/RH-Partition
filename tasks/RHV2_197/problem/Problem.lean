import Lib.Adelic.Witt.WittTheorem

noncomputable section

namespace New.Floors.FloorGroups

open Matrix BesselIndex Sum Subgroup Ring Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

def floorOf : 𝔰.BesselIndex → ℕ
  | inl a | eStar a => a
  | inr (inl (inl _)) => 𝔰.n
  | _ => 𝔰.ϱ

def oppositeIndex : 𝔰.BesselIndex → 𝔰.BesselIndex
  | inl a => eStar a
  | eStar a => inl a
  | i => i

attribute [simp] floorOf.eq_1 floorOf.eq_2 floorOf.eq_3 floorOf.eq_4 oppositeIndex.eq_1
  oppositeIndex.eq_2 oppositeIndex.eq_3

def orbitPoint (b : Fin (𝔰.ϱ + 1)) (g : T.G) : 𝔰.BesselIndex → A :=
  g⁻¹.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1

@[grind .]
lemma floorOf_level_cases (i : 𝔰.BesselIndex) :
    (floorOf i = level i ∨ level i + floorOf i = 2 * 𝔰.ϱ) ∧ floorOf i < 𝔰.ϱ ∨
    level i = 𝔰.ϱ ∧ 𝔰.ϱ ≤ floorOf i ∧ floorOf i ≤ 𝔰.n := by sorry

lemma oppositeIndex_oppositeIndex (i : 𝔰.BesselIndex) : oppositeIndex (oppositeIndex i) = i := by sorry

lemma floorOf_oppositeIndex (i : 𝔰.BesselIndex) : floorOf (oppositeIndex i) = floorOf i := by sorry

lemma level_oppositeIndex_add_level (i : 𝔰.BesselIndex) :
    level (oppositeIndex i) + level i = 2 * 𝔰.ϱ := by sorry

lemma oppositeIndex_involutive_and_floorOf_level (i : 𝔰.BesselIndex) :
    oppositeIndex (oppositeIndex i) = i ∧
    floorOf (oppositeIndex i) = floorOf i ∧
    level (oppositeIndex i) + level i = 2 * 𝔰.ϱ := by sorry

omit [StarRing A] in

@[simp]
lemma splitGram_eq_ite_oppositeIndex (i j : 𝔰.BesselIndex)
    (h_pair : floorOf i < 𝔰.ϱ ∨ floorOf j < 𝔰.ϱ) :
    T.splitGram i j = if oppositeIndex i = j then 1 else 0 := by sorry

open scoped Classical in

def weylOn (P : ℕ → Prop) (p : ℕ → A) : T.G :=
  let M (p : ℕ → A) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
    of fun i j ↦
      let swapped : Prop := P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p (floorOf j))
      if i = (if swapped then oppositeIndex j else j) then
        if swapped then (if level j < 𝔰.ϱ then p (floorOf j) else (star (p (floorOf j)))⁻¹ʳ) else 1
      else
        0
  { val :=
      { val := M p
        inv := M (star p)
        val_inv := by
          ext
          simp [M, mul_apply, Matrix.one_apply]
          grind [oppositeIndex_involutive_and_floorOf_level, inverse_mul_cancel]
        inv_val := by
          ext
          simp [M, mul_apply, Matrix.one_apply]
          grind [oppositeIndex_involutive_and_floorOf_level, inverse_mul_cancel] }
    property := by
      ext
      simp [M, mul_apply, apply_ite star, inverse_star]
      grind [splitGram_eq_ite_oppositeIndex, oppositeIndex_involutive_and_floorOf_level,
        inverse_mul_cancel] }

def weylElem (p : ℕ → Aˣ) : T.G := weylOn (· < l) (p ·)

def floorWeyl (c : A) : T.G := weylOn (· = l) fun _ ↦ c

@[simp ↓]
lemma inverse_star_unit (u : Aˣ) : (star ↑u)⁻¹ʳ = star u⁻¹.val := by sorry

def _root_.New.Shape.Form.floorGroup : Subgroup T.G :=
  (agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ floorOf j < l) A
    fun _ _ _ hj ↦ Or.inr hj).subgroupOf T.G

def _root_.New.Shape.Form.unipotentBelow : Subgroup T.G :=
  (unitriangular (fun i : 𝔰.BesselIndex ↦ if floorOf i < l then level i else 𝔰.ϱ) A).subgroupOf T.G

def floorUnipotent : Subgroup T.G := T.floorGroup l ⊓ T.unipotentBelow (l + 1)

def _root_.New.Shape.Form.partialUnitriangularGroup : Subgroup T.G :=
  (agreeWithOneOn
      (fun i j : 𝔰.BesselIndex ↦ level j ≤ level i ∧ (floorOf j < l ∧ level j < l ∨ 𝔰.n < l))
      A <| by

    intro i k j ⟨hji, hj_low⟩
    obtain hjk | hkj := le_or_gt (level j) (level k)
    · exact .inr ⟨hjk, hj_low⟩
    · have hk_floor : floorOf k ≤ level k + 1 := by grind
      exact .inl ⟨hkj.le.trans hji, by lia⟩).subgroupOf T.G

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

lemma mem_floorGroup :
    g ∈ floorGroup l ↔
      ∀ i j : 𝔰.BesselIndex, floorOf j < l →
        g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

lemma floorGroup_apply_row (hg : g ∈ floorGroup l) (i j : 𝔰.BesselIndex) (hi : floorOf i < l)
    (hi_pair : floorOf i < 𝔰.ϱ) :
    g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

lemma apply_eq_one_apply_of_mem_floorGroup (hg : g ∈ floorGroup l) (i j : 𝔰.BesselIndex)
    (h_floor : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
    g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

lemma mem_unipotentBelow :
    g ∈ unipotentBelow l ↔
      ∀ i j : 𝔰.BesselIndex,
        (if floorOf j < l then level j else 𝔰.ϱ) ≤ (if floorOf i < l then level i else 𝔰.ϱ) →
          g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

lemma mem_partialUnitriangularGroup :
    g ∈ partialUnitriangularGroup l ↔
      ∀ i j : 𝔰.BesselIndex, level j ≤ level i → floorOf j < l ∧ level j < l ∨ 𝔰.n < l →
        g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

lemma floorOf_besselFrame : floorOf (𝔰.besselFrame b) = b := by sorry

attribute [grind .] mem_floorGroup mem_unipotentBelow mem_partialUnitriangularGroup
  floorOf_besselFrame
  level_besselFrame apply_eq_one_apply_of_mem_floorGroup

lemma orbitPoint_eq_iff : orbitPoint b g = e ↔ g *ᵥ e = Pi.single (𝔰.besselFrame b) 1 := by sorry

lemma eq_besselFrame_of_floorOf_eq {i : 𝔰.BesselIndex} (h_floor : floorOf i = b)
    (h_level : level i ≤ b) : i = 𝔰.besselFrame b := by sorry

lemma mem_partialUnitriangularGroup_succ_iff (hs : s ∈ floorGroup b) :
    s ∈ partialUnitriangularGroup (b + 1) ↔ orbitPoint b s = Pi.single (𝔰.besselFrame b) 1 := by sorry

lemma inv_mul_mem_of_orbitPoint_eq (hσ : σ ∈ floorGroup b) (hτ : τ ∈ floorGroup b)
    (h_orbit : orbitPoint b σ⁻¹ = orbitPoint b τ⁻¹) :
    σ⁻¹ * τ ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b := by sorry

@[simp] lemma _root_.New.mem_partialUnitriangularGroup_of_mem_besselU (hg : g ∈ besselU) :
    g ∈ partialUnitriangularGroup l := by sorry

lemma unipotentBelow_eq_besselU (hl : 𝔰.ϱ ≤ l) : unipotentBelow l = T.besselU := by sorry

lemma unipotentBelow_le_besselU : unipotentBelow l ≤ T.besselU := by sorry

lemma unipotentBelow_le_partialUnitriangularGroup :
    T.unipotentBelow j ≤ partialUnitriangularGroup l := by sorry

lemma unipotentBelow_le_succ : T.unipotentBelow j ≤ unipotentBelow (j + 1) := by sorry

lemma partialUnitriangularGroup_anti : Antitone T.partialUnitriangularGroup := by sorry

lemma floorGroup_anti : Antitone T.floorGroup := by sorry

@[simp]
lemma floorGroup_zero : T.floorGroup 0 = ⊤ := by sorry

lemma floorGroup_eq_bot (hl : 𝔰.ϱ + 2 ≤ l) : T.floorGroup l = ⊥ := by sorry

@[simp]
lemma partialUnitriangularGroup_add_two_eq_besselU :
    partialUnitriangularGroup (𝔰.ϱ + 2) = T.besselU := by sorry

lemma partialUnitriangularGroup_inf_floorGroup_last :
    partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top = T.floorGroup 𝔰.n := by sorry

@[simp] lemma _root_.New.mem_partialUnitriangularGroup_of_mem_floorGroup (hg : g ∈ floorGroup l) :
    g ∈ partialUnitriangularGroup l := by sorry

lemma eq_one_of_mem_floorGroup_inf (hg : g ∈ floorGroup l ⊓ unipotentBelow j)
    (hj : j ≤ l ∨ 𝔰.ϱ ≤ l) : g = 1 := by sorry

lemma floorUnipotent_superdiag_eq_zero (a : Fin 𝔰.ϱ) (hs : s ∈ floorUnipotent l) (hl : l ≠ a) :
    s.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) = 0 := by sorry

lemma conj_mem_unipotentBelow (hσ : σ ∈ floorGroup l) (hg : g ∈ unipotentBelow l) :
    σ * g * σ⁻¹ ∈ unipotentBelow l := by sorry

lemma conj_mem_floorUnipotent (hg : g ∈ floorUnipotent l) (σ : T.G)
    (hσ : σ ∈ floorGroup (l + 1)) : σ * g * σ⁻¹ ∈ floorUnipotent l := by sorry

lemma superdiag_conj_eq (hg : g ∈ unipotentBelow l) (hs : s ∈ floorGroup (l + 1)) :
    (s * g * s⁻¹).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
      g.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) := by sorry

section

omit [StarRing A]

@[simp]
lemma splitGram_col (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    T.splitGram.col i = Pi.single (oppositeIndex i) 1 := by sorry

lemma splitGram_mulVec_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (T.splitGram *ᵥ e) i = e (oppositeIndex i) := by sorry

lemma vecMul_splitGram_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (e ᵥ* T.splitGram) i = e (oppositeIndex i) := by sorry

@[simp] lemma splitGram_mulVec_and_vecMul_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (T.splitGram *ᵥ e) i = e (oppositeIndex i) ∧
    (e ᵥ* T.splitGram) i = e (oppositeIndex i) := by sorry

lemma inclMatrix_val_mulVec (u : {i : 𝔰.BesselIndex // l ≤ floorOf i} → A) (i : 𝔰.BesselIndex) :
    (inclMatrix A Subtype.val *ᵥ u) i = if h : l ≤ floorOf i then u ⟨i, h⟩ else 0 := by sorry

end

lemma inclMatrix_mulVec_floor_block (hl : l ≤ 𝔰.ϱ) (hs : s ∈ floorGroup l)
    (u : {i : 𝔰.BesselIndex // l ≤ floorOf i} → A) :
    inclMatrix A Subtype.val *ᵥ
        s.val.val.toSquareBlockProp (fun i : 𝔰.BesselIndex ↦ l ≤ floorOf i) *ᵥ u =
      s.val.val *ᵥ inclMatrix A Subtype.val *ᵥ u := by sorry

lemma floorGroup_apply_besselFrame (hσ : σ ∈ floorGroup b)
    (hs : s ∈ partialUnitriangularGroup (b + 1)) (i : 𝔰.BesselIndex) :
    σ.val i (𝔰.besselFrame b) =
      if floorOf i < b then 0 else (σ * s).val i (𝔰.besselFrame b) := by sorry

lemma weylOn_apply_of_swapped {p : ℕ → A} (i : 𝔰.BesselIndex) {k : 𝔰.BesselIndex}
    (hk : P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k))) :
    (weylOn P p : T.G).val i k =
      if i = oppositeIndex k then
        if level k < 𝔰.ϱ then p (floorOf k) else (star (p (floorOf k)))⁻¹ʳ
      else 0 := by sorry

lemma weylOn_apply_of_not_swapped {p : ℕ → A} (i : 𝔰.BesselIndex) {k : 𝔰.BesselIndex}
    (hk : ¬(P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k)))) :
    (weylOn P p : T.G).val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i k := by sorry

@[simp]
lemma floorWeyl_mem_floorGroup {c : A} : floorWeyl l c ∈ T.floorGroup l := by sorry

lemma commute_weylOn {p : ℕ → A} (hP : ∀ a : ℕ, P a → a < l) (hs : s ∈ floorGroup l) :
    Commute (weylOn P p) s := by sorry

@[simp]
lemma weylElem_zero : (weylElem 0 p : T.G) = 1 := by sorry

lemma weylElem_succ : (weylElem (l + 1) p : T.G) = floorWeyl l (p l).val * weylElem l p := by sorry

@[simp]
lemma weylElem_update (c : Aˣ) : (weylElem l (Function.update p l c) : T.G) = weylElem l p := by sorry

lemma commute_weylElem (hs : s ∈ floorGroup l) : Commute (weylElem l p) s := by sorry

@[simp]
lemma weylElem_star : (weylElem l (star p) : T.G) = (weylElem l p)⁻¹ := by sorry

lemma weylElem_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) := by sorry

lemma weylElem_inv_left_comm (hs : s ∈ floorGroup l) :
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) := by sorry

lemma weylElem_mul_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) ∧
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) := by sorry

lemma frameGram_eq_form_orbitPoint :
    T.frameGram (σ * τ⁻¹).val b b = star (orbitPoint b σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint b τ := by sorry

lemma frameGram_floorWeyl (c : Aˣ) :
    T.frameGram (floorWeyl a c : T.G).val a.castSucc a.castSucc = c := by sorry

lemma leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup {l : ℕ} {s : T.G}
    (hs : s ∈ partialUnitriangularGroup l) {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l)
    (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    leadingMinor ((M * s.val.val).submatrix 𝔰.besselFrame 𝔰.besselFrame) j =
      leadingMinor (M.submatrix 𝔰.besselFrame 𝔰.besselFrame) j := by sorry

lemma leadingMinor_frameGram_partialUnitriangularGroup_mul {l : ℕ} {s s' : T.G}
    (hs : s ∈ partialUnitriangularGroup l) (hs' : s' ∈ partialUnitriangularGroup l) (γ : T.G)
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (s⁻¹ * γ * s').val.val) j =
      leadingMinor (T.frameGram γ.val.val) j := by sorry

lemma _root_.New.Filling.leadingMinor_frameGram_besselU_mul {γ u u' : T.G} (hu : u ∈ T.besselU)
    (hu' : u' ∈ T.besselU) (j : Fin (𝔰.ϱ + 1 + 1)) :
    leadingMinor (T.frameGram (u⁻¹ * γ * u').val) j = leadingMinor (T.frameGram γ) j := by sorry

lemma leadingMinor_frameGram_weylElem {l : ℕ} (hl : l ≤ 𝔰.ϱ) (p : ℕ → Aˣ) {j : Fin (𝔰.n + 1)}
    (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (weylElem l p : T.G).val.val) j =
      (∏ a ∈ Finset.range j, p a).val := by sorry

lemma level_le_or_exists_eq_eStar (k : 𝔰.BesselIndex) :
    level k ≤ 𝔰.ϱ ∨ ∃ b : Fin 𝔰.ϱ, k = eStar b ∧ floorOf k = b := by sorry

lemma unipotentBelow_mulVec_apply (hg : g ∈ unipotentBelow j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < j → v (eStar b) = 0) (i : 𝔰.BesselIndex)
    (hi : j ≤ floorOf i ∨ 𝔰.ϱ < level i) :
    (g *ᵥ v) i = v i := by sorry

lemma partialUnitriangularGroup_apply_eStar (hs : s ∈ partialUnitriangularGroup j) (ha : a < j)
    (k : 𝔰.BesselIndex) (hk : ∀ b : Fin 𝔰.ϱ, b < a → k ≠ eStar b) :
    s.val (eStar a) k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (eStar a) k := by sorry

lemma partialUnitriangularGroup_mulVec_eStar (hs : s ∈ partialUnitriangularGroup j) (ha : a < j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < a → v (eStar b) = 0) : (s.val.val *ᵥ v) (eStar a) = v (eStar a) := by sorry

end New.Floors.FloorGroups

namespace New

open Finset Matrix Subgroup Fin Floors FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

abbrev Shape.Form.besselH : Subgroup T.G := T.floorGroup 𝔰.n

abbrev Shape.Form.besselS : Subgroup T.G := T.partialUnitriangularGroup 𝔰.n

export Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

instance [h : IsHermitianUnit T] : IsHermitianUnit T.splitGram := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.Lib.DiscreteSeries.Bruhat.FloorGroups.3625371670._hygCtx._hyg.3", "inst._@.Lib.DiscreteSeries.Bruhat.FloorGroups.3625371670._hygCtx._hyg.6", "𝔰", "T", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [StarRing R] in

lemma frameImage_mul_of_mem_agreeWithOneOn {g : GL 𝔰.BesselIndex R}
    (hg : g ∈ agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ floorOf j < 𝔰.n) R
      fun _ _ _ hj ↦ Or.inr hj)
    (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
    frameImage (x * g.val) = frameImage x := by sorry

lemma frameMatrix_mul_besselH (s : T.G) (hh : h ∈ besselH) : frameMatrix (s * h) = frameMatrix s := by sorry

lemma mem_besselFixer_of_mem_besselU0 (hu : u ∈ besselU0) : u ∈ besselFixer := by sorry

lemma mem_besselFixer_of_mem_besselH (hh : h ∈ besselH) : h ∈ besselFixer := by sorry

lemma mem_besselS_of_mem_besselFixer (hs : s ∈ besselFixer) : s ∈ besselS := by sorry

lemma Filling.mem_besselS_iff_frameImage :
    s ∈ besselS ↔
      ∀ (i : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (a : Fin (𝔰.ϱ + 1)),
        a.val ≤ BesselIndex.level i → frameImage s.val.val i a = frameImage 1 i a := by sorry

lemma besselS_le_normalizer_besselU : T.besselS ≤ normalizer T.besselU := by sorry

def simpleRootSum (s : T.G) : R :=
  ∑ a : Fin 𝔰.ϱ, s.val (𝔰.besselFrame (castSucc a)) (𝔰.besselFrame a.succ)

lemma simpleRootSum_mul (hh : h ∈ besselS) (hu : u ∈ besselS) :
    simpleRootSum (h * u) = simpleRootSum h + simpleRootSum u := by sorry

lemma mem_unitaryLevel_splitGram_iff :
    u ∈ unitaryLevel Q g T.splitGram ↔
      u.val ∈ intGL 𝔰.BesselIndex Q ∧ IsIntMatrix Q (g⁻¹ • (u.val.val - 1)) := by sorry

lemma inv_mul_simpleRootSum_mem (hu : u ∈ unitaryLevel Q g T.splitGram) :
    (g⁻¹ : Rˣ) * simpleRootSum u ∈ Q := by sorry

lemma simpleRootSum_eq_zero_of_mem_besselH (hh : h ∈ besselH) : simpleRootSum h = 0 := by sorry

lemma besselH_apply_eq_or (hu : u ∈ besselU) (hh : h ∈ besselH) (i j : 𝔰.BesselIndex) :
    h.val i j = (u * h).val i j ∨ h.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j := by sorry

lemma mem_unitaryLevel_of_besselU_mul (hu : u ∈ besselU) (hh : h ∈ besselH)
    (h_level : u * h ∈ unitaryLevel Q g T.splitGram) :
    h ∈ unitaryLevel Q g T.splitGram := by sorry

lemma div_mem_unitaryLevel_of_besselU_mul {h h' u u' y : T.G} (hh : h ∈ T.besselH)
    (hh' : h' ∈ T.besselH) (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (h_level : u * (h * y) ∈ unitaryLevel Q g T.splitGram)
    (h_level' : u' * (h' * y) ∈ unitaryLevel Q g T.splitGram) :
    h' / h ∈ unitaryLevel Q g T.splitGram := by sorry

end New

end
