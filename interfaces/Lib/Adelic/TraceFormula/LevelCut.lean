import Lib.Adelic.TraceFormula.LevelAlgebra
import Lib.Adelic.TraceFormula.LineDeterminant
import Lib.Adelic.TraceFormula.LineStabiliser
import Lib.Adelic.TraceFormula.OffPlace

noncomputable section

namespace New

open NumberField Module LinearMap MonoidAlgebra InnerProductSpace

open Variety (spanOn)

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

abbrev cutLevel (K : Subgroup (Gf E n)) (w : FinPlace E) (J : Subgroup (GL n (LocField w))) :
    Subgroup (Gf E n) := K ⊓ J.comap (Gf.atPlace w)

instance isLevel_cutLevel_lineStabilizer (K : Subgroup (Gf E n)) [IsLevel K] (w : FinPlace E)
    (i : n) : IsLevel (cutLevel K w (lineStabilizer w i)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.4", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.7", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.10", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.13", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.16", "K", "inst._@.Lib.Adelic.TraceFormula.LevelCut.2094341194._hygCtx._hyg.27", "w", "i"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma commute_offPlace_ofSplitPlace (hw : w.IsSplit) (g : Gf E n) (x : GL n (LocField w)) :
    Commute (offPlace hw g) (ofSplitPlace hw x) := by sorry

lemma ofSplitPlace_mem_of_maxCompactAt_le (hw : w.IsSplit) {K : Subgroup (Gf E n)}
    (hK : maxCompactAt n w ≤ K) {x : GL n (LocField w)} (hx : x ∈ localIntGL n w) :
      ofSplitPlace hw x ∈ K := by sorry

section Algebraic

variable (hw : w.IsSplit) {K : Subgroup (Gf E n)} {J : Subgroup (GL n (LocField w))}
  {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gf E n) M) [IsLevel K]

abbrev offRep : Representation ℂ (Gf E n) M := ρ.comp (offPlace hw)

abbrev localRep : Representation ℂ (GL n (LocField w)) M := ρ.comp (ofSplitPlace hw)

lemma apply_eq_offRep_localRep (g : Gf E n) (y : M) :
    ρ g y = offRep hw ρ g (localRep hw ρ (g.atPlace w) y) := by sorry

lemma commute_offRep_localRep (g : Gf E n) (u : ℂ[GL n (LocField w)]) :
    Commute (offRep hw ρ g) ((localRep hw ρ).asAlgebraHom u) := by sorry

lemma commute_localRep_offRep (x : GL n (LocField w)) (a : ℂ[Gf E n]) :
    Commute (localRep hw ρ x) ((offRep hw ρ).asAlgebraHom a) := by sorry

lemma asAlgebraHom_offRep_apply {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {g : Gf E n | g.atPlace w ∈ localIntGL n w}) {y : M}
      (hy : y ∈ sphericalAt ρ w) :
    (offRep hw ρ).asAlgebraHom a y = ρ.asAlgebraHom a y := by sorry

def cutInclusion (w : FinPlace E) (K : Subgroup (Gf E n)) {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (Gf E n) M) (i : n) :
    levelSpace ρ K →ₗ[ℂ] levelSpace ρ (cutLevel K w (lineStabilizer w i)) :=
  Submodule.inclusion (levelSpace_anti inf_le_left)

lemma mem_levelSpace_cutLevel_iff (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) {y : M} :
    y ∈ levelSpace ρ (cutLevel K w J) ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) J := by sorry

lemma mem_levelSpace_iff_offRep_localRep (hK : maxCompactAt n w ≤ K) {y : M} :
    y ∈ levelSpace ρ K ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) (localIntGL n w) := by sorry

def offAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (offRep hw ρ) K →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (offPlace hw)).comp (levelAlgebra (offRep hw ρ) K).val).codRestrict _
      fun a y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (offPlace hw) a) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨a.2 y h_off, map_mem_levelSpace_of_commute h_local
          fun x ↦ commute_localRep_offRep hw ρ x a⟩

def localAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (localRep hw ρ) J →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (ofSplitPlace hw)).comp (levelAlgebra (localRep hw ρ) J).val).codRestrict
      _ fun u y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) u) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨map_mem_levelSpace_of_commute h_off fun k ↦ commute_offRep_localRep hw ρ k u,
          u.2 y h_local⟩

lemma coe_offAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (y : levelSpace ρ (cutLevel K w J)) :
    (offAction hw ρ hK hJ a y : M) = (offRep hw ρ).asAlgebraHom a y := by sorry

lemma coe_localAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (u : levelAlgebra (localRep hw ρ) J) (y : levelSpace ρ (cutLevel K w J)) :
    (localAction hw ρ hK hJ u y : M) = (localRep hw ρ).asAlgebraHom u y := by sorry

lemma commute_offAction_localAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (u : levelAlgebra (localRep hw ρ) J) :
    Commute (offAction hw ρ hK hJ a) (localAction hw ρ hK hJ u) := by sorry

lemma coe_offAction_mul_localAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (u : levelAlgebra (localRep hw ρ) J)
    (y : levelSpace ρ (cutLevel K w J)) :
    ((offAction hw ρ hK hJ a * localAction hw ρ hK hJ u) y : M) =
      ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) u * mapDomain (offPlace hw) a) y := by sorry

def raiseAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHecke w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHecke] using lineRaise_mem hy⟩

def lowerAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHeckeLower w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHeckeLower] using lineLower_mem hy⟩

def meanAt (hK : maxCompactAt n w ≤ K) (i : n) :
    levelSpace ρ (cutLevel K w (lineStabilizer w i)) →ₗ[ℂ] levelSpace ρ K :=
  (sphericalMean (localRep hw ρ)).restrict fun y hy ↦ by
    obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK
      (lineStabilizer_le_localIntGL w i)).1 hy
    rw [mem_levelSpace_iff_offRep_localRep hw ρ hK]
    refine ⟨map_mem_levelSpace_of_commute h_off fun k ↦ ?_, sphericalMean_mem h_local⟩
    simpa only [asAlgebraHom_sphericalMeanElement] using commute_offRep_localRep hw ρ k
      (sphericalMeanElement n w)

lemma coe_raiseAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    (raiseAt hw ρ hK i y : M) = lineRaise i (localRep hw ρ) y := by sorry

lemma coe_lowerAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    (lowerAt hw ρ hK i y : M) = lineLower i (localRep hw ρ) y := by sorry

omit [IsLevel K] in
lemma coe_cutInclusion_apply (i : n) (y : levelSpace ρ K) : (cutInclusion w K ρ i y : M) = y := by sorry

lemma coe_cutInclusion_meanAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    ((cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i) y : M) = sphericalMean (localRep hw ρ) y := by sorry

lemma meanAt_comp_cutInclusion (hK : maxCompactAt n w ≤ K) (i : n) :
    meanAt hw ρ hK i ∘ₗ cutInclusion w K ρ i = .id := by sorry

lemma trace_offAction_mul_mean (hK : maxCompactAt n w ≤ K) (i : n)
    [Module.Finite ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))]
    (a : levelAlgebra (offRep hw ρ) K) {T : End ℂ (levelSpace ρ K)}
    (hT : ∀ y : levelSpace ρ K, (T y : M) = (offRep hw ρ).asAlgebraHom a y) :
    trace ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))
        (offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a *
          (cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i)) =
      trace ℂ (levelSpace ρ K) T := by sorry

lemma coe_offAction_pow_mul_raiseAt_pow_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (a : levelAlgebra (offRep hw ρ) K) (l m : ℕ)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    ((offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a ^ l * raiseAt hw ρ hK i ^ m) y : M) =
      ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) (lineHecke w i ^ m) *
        mapDomain (offPlace hw) ((a : ℂ[Gf E n]) ^ l)) y := by sorry

end Algebraic

variable {K : Subgroup (Gf E n)} {M M' : Type}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup M'] [InnerProductSpace ℂ M']
  {ρ : Representation ℂ (Gf E n) M} {ρ' : Representation ℂ (Gf E n) M'} [IsLevel K]

lemma lineRelation_offAction (hw : w.IsSplit) (hK : maxCompactAt n w ≤ K) (i : n)
    (hρ : ∀ (g : Gf E n) (x y : M), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (a : levelAlgebra (offRep hw ρ) K) :
    LineRelation ((w.q : ℝ) ^ (Fintype.card n - 2 : ℤ)) ((w.q : ℝ) ^ Fintype.card n - 1)
      (offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a) (raiseAt hw ρ hK i)
        (lowerAt hw ρ hK i)
      (cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i) := by sorry

theorem trace_eq_of_trace_cutLevel_eq (hw : w.IsSplit) (hK : maxCompactAt n w ≤ K) (i : n)
    (hρ : ∀ (g : Gf E n) (x y : M), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hρ' : ∀ (g : Gf E n) (x y : M'), ⟪ρ' g x, ρ' g y⟫_ℂ = ⟪x, y⟫_ℂ)
    [Module.Finite ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))]
    [Module.Finite ℂ (levelSpace ρ' (cutLevel K w (lineStabilizer w i)))]
    {a : ℂ[Gf E n]} (ha : a ∈ universalLevelAlgebra K)
    (h_int : a ∈ spanOn ℂ {g : Gf E n | g.atPlace w ∈ localIntGL n w})
    (h_trace : ∀ (l m : ℕ) (S : End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))))
      (S' : End ℂ (levelSpace ρ' (cutLevel K w (lineStabilizer w i)))),
      let K' : Subgroup (Gf E n) := cutLevel K w (lineStabilizer w i)
      let b : ℂ[Gf E n] := mapDomain (ofSplitPlace hw) (lineHecke w i ^ (m + 1)) *
        mapDomain (offPlace hw) (a ^ (l + 1))
      (∀ y : levelSpace ρ K', (S y : M) = ρ.asAlgebraHom b y) →
      (∀ y : levelSpace ρ' K', (S' y : M') = ρ'.asAlgebraHom b y) →
        trace ℂ (levelSpace ρ K') S = trace ℂ (levelSpace ρ' K') S')
    {T : End ℂ (levelSpace ρ K)} {T' : End ℂ (levelSpace ρ' K)}
    (hT : ∀ y : levelSpace ρ K, (T y : M) = ρ.asAlgebraHom a y)
    (hT' : ∀ y : levelSpace ρ' K, (T' y : M') = ρ'.asAlgebraHom a y) :
    trace ℂ (levelSpace ρ K) T = trace ℂ (levelSpace ρ' K) T' := by sorry

end New

end
