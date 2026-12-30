import Lib.Adelic.Adeles.LocalFactors
import Lib.Shimura.HeckeTower.HeckeData
import New.Spanning.Unfolding.Setup

noncomputable section

namespace New.Filling

open NumberField Matrix Complex Circle Finset Real Prod Floors.FloorGroups

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {R R' : Type} [CommRing R] [CommRing R']

attribute [local aesop simp] selfDualChar ideleM splitGram middleGram latticeMiddleGram
  besselLatticeBasis BesselIndex.level

lemma map_splitGram_latticeMiddle (f : R →+* R') :
    (S.latticeMiddle R).splitGram.map f = (S.latticeMiddle R').splitGram := by sorry

lemma _root_.Membership.mem.map_mem_agreeWithOneOn (f : R →+* R')
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j} {H : Subgroup (GL 𝔰.BesselIndex R)}
    {γ : H} (hγ : γ ∈ (agreeWithOneOn r R hr).subgroupOf H) :
    GeneralLinearGroup.map f γ.val ∈ agreeWithOneOn r R' hr := by sorry

variable (S) in
lemma isUnit_natCast_N : IsUnit (S.N : E) := by sorry

instance : Floors.IsHermitianUnit (S.ratMiddle E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.457212419._hygCtx._hyg.3", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.457212419._hygCtx._hyg.6", "𝔰", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma toLatticeBasis_mem_besselU {x : S.G (𝔸f E)} : S.toLatticeBasis x ∈ besselU ↔ x ∈ besselU := by sorry

@[simp]
lemma ratToFin_mem_besselU_iff {γ : S.G E} : S.ratToFin γ ∈ besselU ↔ γ ∈ besselU := by sorry

lemma inclHFin_mem_besselH (k : U 1) : S.inclHFin k ∈ besselH := by sorry

lemma range_inclHFin : S.inclHFin.range = besselH := by sorry

lemma ratToFin_toBesselH (γ : U 1) :
    S.ratToFin (toBesselH 𝔰 (S.N : E) γ) = S.inclHFin (stdEmbFin γ) := by sorry

noncomputable def classBasis (c : S.Classes) : GL 𝔰.BesselIndex (𝔸f E) :=
  (toBesselH 𝔰 (S.N : 𝔸f E) c.out).val * S.latticeBasis

lemma classBasis_eq_latticeBasis_mul_classRep (c : S.Classes) :
    classBasis c = S.latticeBasis * (S.classRep c).val := by sorry

lemma coe_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    (S.translateByClassReps c c' γ).val =
      (classBasis c)⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.val * classBasis c' := by sorry

lemma classRep_mem_besselS (c : S.Classes) : S.classRep c ∈ besselS := by sorry

lemma _root_.Membership.mem.translateByClassReps_mem_besselU {γ : S.G E} (c : S.Classes)
    (hγ : γ ∈ besselU) : S.translateByClassReps c c γ ∈ besselU := by sorry

lemma termsOver.mul {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {t : S.ResidueGL}
    {c'' : S.Classes} {γ δ : S.G E} (hγ : γ ∈ S.termsOver c s c') (hδ : δ ∈ S.termsOver c' t c'') :
    γ * δ ∈ S.termsOver c (s * t) c'' := by sorry

lemma termsOver.inv {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') : γ⁻¹ ∈ S.termsOver c' s⁻¹ c := by sorry

@[local simp]
lemma simpleRootSum_adelicToFin (u : S.G (𝔸 E)) :
    simpleRootSum (S.adelicToFin u) = (simpleRootSum u).2 := by sorry

@[simp]
lemma simpleRootSum_ratToAdelic (u : S.G E) :
    simpleRootSum (S.ratToAdelic u) = ↑(simpleRootSum u) := by sorry

@[simp]
lemma norm_selfDualChar {x : 𝔸f E} : ‖S.selfDualChar x‖ = 1 := by sorry

lemma _root_.Membership.mem.ratToInf_mem_agreeWithOneOn {γ : S.G E}
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j}
    (hγ : γ ∈ (agreeWithOneOn r E hr).subgroupOf (S.G E)) (v : InfinitePlace E) :
    S.ratToInf γ v ∈ (agreeWithOneOn r ℂ hr).subgroupOf 𝔰.G₁ := by sorry

variable (S) in

lemma simpleRootSum_adelicToInf (x : S.G (𝔸 E)) (v : InfinitePlace E) :
    simpleRootSum (S.adelicToInf x v) =
      -π * 2 * .I * (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x).1 v := by sorry

variable (S) in

lemma prod_wave_simpleRootSum_adelicToInf (x : S.G (𝔸 E)) :
    ∏ v : InfinitePlace E, wave (simpleRootSum (S.adelicToInf x v)) =
      New.stdAddChar E (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x) /
        S.unipotentChar (S.adelicToFin x) := by sorry

variable (S) in

lemma prod_wave_simpleRootSum_ratToInf (γ : S.G E) :
    ∏ v : InfinitePlace E, wave (simpleRootSum (S.ratToInf γ v)) =
      star (S.unipotentChar (S.ratToFin γ)) := by sorry

lemma besselFn_adelicToInf_mul_eq_prod_wave_smul {x : S.G (𝔸 E)} {side : FullOrCut}
    (hx : x ∈ besselU) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.adelicToInf x * y) =
      (∏ v : InfinitePlace E, wave (simpleRootSum (S.adelicToInf x v))) • S.besselFn side y := by sorry

lemma besselFn_ratToInf_mul {γ : S.G E} {side : FullOrCut} (hγ : γ ∈ besselU)
    (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.ratToInf γ * y) =
      (S.unipotentChar (S.ratToFin γ))⁻¹ • S.besselFn side y := by sorry

end New.Filling

namespace New

open scoped Classical in

noncomputable def finHeadWeight {A : Type*} [SemilocalField A] (K i : ℕ) (p : ℕ → Aˣ) : ℝ :=
  ∏ l ∈ Finset.range i,
    let D : A := ∏ a ∈ Finset.range (l + 1), (p a).1
    if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0

open Matrix Fin Sum Floors Finset

variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

lemma isUnimodular_latticeMiddleGram [StarRing A] (𝔰 : Shape) {N : A} (hN : N ∈ R ∧ star N = N) :
    IsUnimodular R (latticeMiddleGram 𝔰 N) := by sorry

lemma frameImage_one_mulVec {x : Fin (𝔰.ϱ + 1) → A} :
    frameImage (R := A) (𝔰 := 𝔰) 1 *ᵥ x = init x ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ x 𝔰.top) ⊕ᵥ 0) := by sorry

lemma frameImage_mulVec (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (x : Fin (𝔰.ϱ + 1) → A) :
    frameImage (R := A) (𝔰 := 𝔰) γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x := by sorry

variable [StarRing A]

lemma exists_star_vecMul_eq (J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) [hJ : IsHermitianUnit J]
    (l : 𝔰.BesselIndex → A) : ∃ v : 𝔰.BesselIndex → A, star v ᵥ* J = l := by sorry

lemma exists_mem_besselU_eq_eichlerMap {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A) {m : 𝔰.BesselIndex → A}
    (hm : star v ᵥ* T.splitGram = m) (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → m (𝔰.besselFrame b) = 0) :
    ∃ u : T.G, u ∈ T.besselU ∧

      simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ Fin.cons 0 (init j) ∧

      u.val.val = eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
          (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v) := by sorry

end New

namespace New.Filling

open Matrix Circle intGL Floors IsHermitianUnit

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) {F : Type} [CommRing F]

lemma isUnimodular_latticeMiddle [StarRing F] {R : Subring F} :
    IsUnimodular R (S.latticeMiddle F) := by sorry

instance [StarRing F] : IsHermitianUnit (S.latticeMiddle F) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.3023333170._hygCtx._hyg.3", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.3023333170._hygCtx._hyg.6", "𝔰", "S", "F", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.3023333170._hygCtx._hyg.14", "inst._@.New.Spanning.Unfolding.BesselLevelStructure.3023333170._hygCtx._hyg.17"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma transpose_splitGram : (S.latticeMiddle F).splitGramᵀ = (S.latticeMiddle F).splitGram := by sorry

def invAdjoint : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  letI : StarRing F := starRingOfComm
  MulAut.conj (isUnit (J := (S.latticeMiddle F).splitGram)).unit⁻¹ * invTransposeGL

def idOrInvAdjoint (b : Bool) : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  if b then S.invAdjoint else 1

lemma idOrInvAdjoint_false : S.idOrInvAdjoint (F := F) false = 1 := by sorry

lemma idOrInvAdjoint_true : S.idOrInvAdjoint (F := F) true = S.invAdjoint := by sorry

def reduceAboveM (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Ô E →+* ResField (x.1.snd : FinPlace E) :=
  if x.2 then (reduceAt (x.1.snd : FinPlace E)).comp (starRingEnd (Ô E))
  else reduceAt (x.1.snd : FinPlace E)

lemma reduceAboveM_false (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, false) = reduceAt (p.snd : FinPlace E) := by sorry

lemma reduceAboveM_true (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, true) = (reduceAt (p.snd : FinPlace E)).comp (starRingEnd (Ô E)) := by sorry

lemma exists_map_eq_of_mem_latticeStabilizer {k : S.GFin} (hk : k ∈ S.latticeStabilizer) :
    ∃ g : (S.latticeMiddle (Ô E)).G,
      U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype) g = k := by sorry

lemma intGL_map_reduceAboveM (k : S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i)
    (b : Bool) :
    intGL.map (S.reduceAboveM (⟨i, w⟩, b)) ⟨k, k.2⟩ = S.idOrInvAdjoint b (S.reduction k i w) := by sorry

lemma ideleM_val : S.ideleM.val = S.M := by sorry

lemma ideleM_mem : (S.ideleM : 𝔸f E) ∈ Ô E := by sorry

lemma forall_selfDualChar_mul_eq_one_iff (a : 𝔸f E) :
    (∀ r : Ô E, S.selfDualChar (r * a) = 1) ↔ a ∈ Ô E := by sorry

lemma selfDualChar_eq_one_of_mem (x : 𝔸f E) (hx : x ∈ Ô E) : S.selfDualChar x = 1 := by sorry

lemma inv_ideleM_smul_mem_iff (r : Ô E) :
    S.ideleM⁻¹ • (r : 𝔸f E) ∈ Ô E ↔
      ∀ x : ((i : Fin 2) × S.chosenPlaces i) × Bool, S.reduceAboveM x r = 0 := by sorry

lemma reduction_eq_one_iff (k : S.latticeStabilizer) :
    S.reduction k = 1 ↔ IsIntMatrix (Ô E)
      (S.ideleM⁻¹ • (((k : S.GFin) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1)) := by sorry

lemma principalLevel_eq_unitaryLevel :
    S.principalLevel = unitaryLevel (Ô E) S.ideleM (S.latticeMiddle (𝔸f E)).splitGram := by sorry

end New.Filling

section UnipotentApproximation

open NumberField Matrix Subgroup Fintype Set New Floors TraceOne Fact IsHermitianUnit FloorGroups
  Function RingHom

section Density

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔰 : Shape}

noncomputable instance : TraceOne (𝔸f E) where
  element := (2⁻¹ : E)
  element_add_star := by norm_num [← map_add]

lemma New.continuous_heisenbergElem_finAdele {T : 𝔰.Form (𝔸f E)} [IsHermitianUnit T.splitGram]
    (a : Fin 𝔰.ϱ) : Continuous (heisenbergElem (T := T) a) := by sorry

lemma New.denseRange_skewPart_algebraMap :
    DenseRange fun t : E ↦ skewPart (algebraMap E (𝔸f E) t) := by sorry

lemma New.map_heisenbergElem_finAdele {T : 𝔰.Form E} [IsHermitianUnit T] {T' : 𝔰.Form (𝔸f E)}
    [IsHermitianUnit T'.splitGram] (hT : T.splitGram.map (↑) = T'.splitGram) (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → E) (t : E) :
    (U.map (algebraMap E (𝔸f E)) (h := hT)) (heisenbergElem (T := T) a (v, skewPart t)) =
      heisenbergElem (T := T') a (fun i ↦ (v i : 𝔸f E), skewPart (t : 𝔸f E)) := by sorry

lemma New.besselU_dense {T : 𝔰.Form E} [IsHermitianUnit T] {T' : 𝔰.Form (𝔸f E)}
    (hT : T.splitGram.map (↑) = T'.splitGram) :
    T'.besselU ≤ (T.besselU.map (U.map (algebraMap E (𝔸f E)) (h := hT))).topologicalClosure := by sorry

end Density

namespace New.Filling

variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}

@[simp]
lemma unipotentChar_one : S.unipotentChar 1 = 1 := by sorry

lemma exists_besselU_approx {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) :
    ∃ u : S.G E, u ∈ besselU ∧ y⁻¹ * (x⁻¹ * S.ratToFin u) * y ∈ S.principalLevel := by sorry

lemma unipotentChar_eq_of_mem_principalLevel {u v : S.GFin} (hu : u ∈ besselU) (hv : v ∈ besselU)
    (g : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E)))
    (h_mem : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) :
    S.unipotentChar v = S.unipotentChar u := by sorry

lemma mem_termsOver_reduction_iff {c d : S.Classes} {γ : S.G E} {k : S.latticeStabilizer} :
    γ ∈ S.termsOver c (S.reduction k) d ↔
      (k : S.GFin)⁻¹ * S.translateByClassReps c d γ ∈ S.principalLevel := by sorry

theorem prod_wave_eq_star_unipotentChar {c : S.Classes} {γ : S.G E} (hγ : γ ∈ besselU)
    {k : S.latticeStabilizer} (hk : (k : S.GFin) ∈ besselU)
    (h_over : γ ∈ S.termsOver c (S.reduction k) c) :
    ∏ v : InfinitePlace E, wave (simpleRootSum (S.ratToInf γ v)) = star (S.unipotentChar k) := by sorry

lemma eq_and_mem_classUnipotent_of_besselS [hS : S.IsAdmissible] {c d : S.Classes}
    {γ : (S.ratMiddle E).G} (hγ_bes : γ ∈ besselS)
    (hγ_level : S.translateByClassReps c d γ ∈ S.principalLevel) :
    c = d ∧ γ ∈ S.classUnipotent c := by sorry

lemma exists_rat_approx_unipotentChar_eq [_hS : S.IsAdmissible] (c : S.Classes) {u : S.GFin}
    (hu : u ∈ besselU) :
    ∃ u₀ : S.G E, u₀ ∈ besselU ∧
      u⁻¹ * S.translateByClassReps c c u₀ ∈ S.principalLevel ∧
      S.unipotentChar (S.ratToFin u₀) = S.unipotentChar u := by sorry

theorem mem_reducedImage_besselU_iff_exists_termsOver [hS : S.IsAdmissible] (c : S.Classes)
    {s : S.ResidueGL} :
    s ∈ S.reducedImage besselU ↔ ∃ γ : S.G E, γ ∈ besselU ∧ γ ∈ S.termsOver c s c := by sorry

lemma exists_besselS_mem_termsOver [hS : S.IsAdmissible] (c : S.Classes) {s : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) :
    ∃ (d : S.Classes) (γ : S.G E), γ ∈ besselS ∧ γ ∈ S.termsOver c s d := by sorry

lemma eq_one_of_reduceAt_eq_one [_hS : S.IsAdmissible] [HasPrimitiveRoot5040 E] {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ 𝔰.k) (i : Fin 2) {γ : U (stdSpace E n).J}
    {g : Gf E n} (h_int : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ w : S.chosenPlaces i,
      stdLevel.reduceAt w ⟨g⁻¹ * (stdSpace E n).embFin γ * g, h_int⟩ = 1) :
    γ = 1 := by sorry

end New.Filling

end UnipotentApproximation

end
