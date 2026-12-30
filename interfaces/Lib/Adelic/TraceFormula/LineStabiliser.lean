import Lib.Adelic.TraceFormula.LineCount
import Lib.Adelic.TraceFormula.TestFunction
import Lib.Shimura.HeckeTower.HeckeData

noncomputable section

namespace New

open NumberField Matrix Finset Valued MonoidAlgebra Variety InnerProductSpace DoubleCoset

section DoubleCoset

variable {G W ι : Type} [Group G] {J : Subgroup G} {t : G}

def doubleCosetSum (J : Subgroup G) (t : G) : ℂ[G] :=
  ∑ᶠ q : G ⧸ J, .single q.out ((doubleCoset t J J).indicator 1 q.out)

lemma doubleCosetSum_eq_sum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    doubleCosetSum J t =
      ∑ q ∈ h_fin.toFinset, .single q.out ((doubleCoset t J J).indicator 1 q.out) := by sorry

lemma doubleCosetSum_mem_spanOn
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    doubleCosetSum J t ∈ spanOn ℂ (doubleCoset t J J) := by sorry

section Module

variable [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W} {y : W}

lemma asAlgebraHom_doubleCosetSum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    ρ.asAlgebraHom (doubleCosetSum J t) = heckeCoset ρ J t := by sorry

lemma apply_of_mem_levelSpace (hy : y ∈ levelSpace ρ J) {g : G} (hg : g ∈ J) : ρ g y = y := by sorry

lemma apply_eq_of_inv_mul_mem (hy : y ∈ levelSpace ρ J) {g h : G} (h_mem : g⁻¹ * h ∈ J) :
    ρ h y = ρ g y := by sorry

lemma mul_mem_doubleCoset_iff_of_mem {g k : G} (hk : k ∈ J) :
    g * k ∈ doubleCoset t J J ↔ g ∈ doubleCoset t J J := by sorry

lemma heckeCoset_eq_sum (hy : y ∈ levelSpace ρ J) {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J)
    (h_inj : ∀ a ∈ s, ∀ b ∈ s, (r a)⁻¹ * r b ∈ J → a = b)
    (h_cover : ∀ j ∈ J, ∃ a ∈ s, (r a)⁻¹ * (j * t) ∈ J) :
    heckeCoset ρ J t y = ∑ a ∈ s, ρ (r a) y := by sorry

end Module

lemma inner_sum_of_mem_doubleCoset [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Representation ℂ G W} (hρ : ∀ (g : G) (x y : W), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {x y : W}
    (hx : x ∈ levelSpace ρ J) (hy : y ∈ levelSpace ρ J) {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J) :
    ⟪∑ a ∈ s, ρ (r a) x, y⟫_ℂ = #s • ⟪ρ t x, y⟫_ℂ := by sorry

end DoubleCoset

section LineStabilizer

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

attribute [local instance] Prop.linearOrder

def lineStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· ≠ i)).comap reduceGL).map (localIntGL n w).subtype

def hyperplaneStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· = i)).comap reduceGL).map (localIntGL n w).subtype

def lineElement : GL n (LocField w) := diagGL fun j : n ↦ if j = i then uniformizer w else 1

lemma lineStabilizer_le_localIntGL : lineStabilizer w i ≤ localIntGL n w := by sorry

lemma isOpen_lineStabilizer : (lineStabilizer w i).IsOpen := by sorry

instance : CompactSpace (lineStabilizer w i) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Adelic.TraceFormula.LineStabiliser.2674139207._hygCtx._hyg.4", "inst._@.Lib.Adelic.TraceFormula.LineStabiliser.2674139207._hygCtx._hyg.7", "inst._@.Lib.Adelic.TraceFormula.LineStabiliser.2674139207._hygCtx._hyg.10", "inst._@.Lib.Adelic.TraceFormula.LineStabiliser.2674139207._hygCtx._hyg.13", "w", "i"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isHeckeFunction_indicator_doubleCoset (t : GL n (LocField w)) :
    IsHeckeFunction (lineStabilizer w i) ((doubleCoset t (lineStabilizer w i)
      (lineStabilizer w i)).indicator (1 : GL n (LocField w) → ℂ)) := by sorry

lemma coe_lineElement :
    (lineElement w i).val = diagonal fun j : n ↦ if j = i then (uniformizer w).val else 1 := by sorry

lemma coe_lineElement_inv :
    (lineElement w i)⁻¹.val = diagonal fun j : n ↦ if j = i then (uniformizer w).val⁻¹ else 1 := by sorry

variable {w : FinPlace E} {i : n} {g h : GL n (LocField w)} {k l : localIntGL n w}

lemma v_le_one_of_mem_localIntGL (hg : g ∈ localIntGL n w) (a b : n) : v (g a b) ≤ 1 := by sorry

lemma reduceGL_mul (k l : localIntGL n w) :
    reduceGL (k * l : localIntGL n w) = reduceGL k * reduceGL l := by sorry

lemma reduceGL_inv (k : localIntGL n w) : reduceGL (k⁻¹ : localIntGL n w) = (reduceGL k)⁻¹ := by sorry

lemma coe_reduceGL (k : localIntGL n w) :
    (reduceGL k).1 = (k : GL n (LocField w)).1.map residueOrZero := by sorry

lemma reduceGL_apply_eq_zero_iff {a b : n} : (reduceGL k).1 a b = 0 ↔ v (k.1 a b) < 1 := by sorry

lemma coe_mem_lineStabilizer : k.1 ∈ lineStabilizer w i ↔ reduceGL k ∈ parabolic (· ≠ i) := by sorry

lemma coe_mem_hyperplaneStabilizer :
    k.1 ∈ hyperplaneStabilizer w i ↔ reduceGL k ∈ parabolic (· = i) := by sorry

lemma mem_lineStabilizer :
    g ∈ lineStabilizer w i ↔ g ∈ localIntGL n w ∧ ∀ j ≠ i, v (g j i) < 1 := by sorry

lemma mem_hyperplaneStabilizer :
    g ∈ hyperplaneStabilizer w i ↔ g ∈ localIntGL n w ∧ ∀ j ≠ i, v (g i j) < 1 := by sorry

lemma inv_mul_mem_lineStabilizer : k.1⁻¹ * l.1 ∈ lineStabilizer w i ↔
    ∃ c : ResField w, (reduceGL l).1.col i = c • (reduceGL k).1.col i := by sorry

lemma mul_inv_mem_hyperplaneStabilizer : l.1 * k.1⁻¹ ∈ hyperplaneStabilizer w i ↔
    ∃ c : ResField w, (reduceGL l).1.row i = c • (reduceGL k).1.row i := by sorry

lemma v_mul_uniformizer_lt_one_iff {x : LocField w} : v (x * (uniformizer w).1) < 1 ↔ v x ≤ 1 := by sorry

lemma v_uniformizer_lt_one : v (uniformizer w).1 < 1 := by sorry

omit [Fintype n] in

lemma forall_entries (i : n) {p : n → n → Prop} (h_diag : p i i) (h_row : ∀ j ≠ i, p i j)
    (h_col : ∀ j ≠ i, p j i) (h_rest : ∀ a ≠ i, ∀ b ≠ i, p a b) (a b : n) : p a b := by sorry

lemma conj_lineElement_mem_lineStabilizer_iff :
    (lineElement w i)⁻¹ * g * lineElement w i ∈ lineStabilizer w i ↔
      g ∈ hyperplaneStabilizer w i := by sorry

def liftMatrix (M : Matrix n n (ResField w)) : localIntGL n w :=
  Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1) M

lemma reduceGL_liftMatrix {M : Matrix n n (ResField w)} (hM_det : M.det ≠ 0) :
    (reduceGL (liftMatrix M)).1 = M := by sorry

lemma reduceGL_liftMatrix_val (g : GL n (ResField w)) : reduceGL (liftMatrix g.1) = g := by sorry

def raiseCosetRep (i : n) (ξ : n → ResField w) : GL n (LocField w) :=
  (liftMatrix (updateRow 1 i ξ)).1⁻¹ * lineElement w i

def lowerCosetRep (i : n) (z : n → ResField w) : GL n (LocField w) :=
  (lineElement w i)⁻¹ * (liftMatrix (updateCol 1 i z)).1

variable {ξ z : n → ResField w}

lemma reduceGL_liftMatrix_updateRow (hξ : ξ i = 1) :
    (reduceGL (liftMatrix (updateRow 1 i ξ))).1 = updateRow 1 i ξ := by sorry

lemma reduceGL_liftMatrix_updateCol (hz : z i = 1) :
    (reduceGL (liftMatrix (updateCol 1 i z))).1 = updateCol 1 i z := by sorry

lemma col_reduceGL_liftMatrix_updateCol (hz : z i = 1) :
    (reduceGL (liftMatrix (updateCol 1 i z))).1.col i = z := by sorry

lemma raiseCosetRep_mem_doubleCoset (hξ : ξ i = 1) :
    raiseCosetRep i ξ ∈
      doubleCoset (lineElement w i) (lineStabilizer w i) (lineStabilizer w i) := by sorry

lemma lowerCosetRep_mem_doubleCoset (hz : z i = 1) :
    lowerCosetRep i z ∈
      doubleCoset (lineElement w i)⁻¹ (lineStabilizer w i) (lineStabilizer w i) := by sorry

omit [Fintype n] [DecidableEq n] in

lemma eq_of_eq_smul_of_apply_eq_one {z z' : n → ResField w} {c : ResField w} (hz : z i = 1)
    (hz' : z' i = 1) (h_eq : z' = c • z) : z = z' := by sorry

lemma raiseCosetRep_inv_mul_mem_lineStabilizer_iff (hξ : ξ i = 1) :
    (raiseCosetRep i ξ)⁻¹ * (k.1⁻¹ * lineElement w i) ∈ lineStabilizer w i ↔
      ∃ c : ResField w, ξ = c • (reduceGL k).1.row i := by sorry

lemma lowerCosetRep_inv_mul_mem_lineStabilizer_iff (hz : z i = 1) :
    (lowerCosetRep i z)⁻¹ * ((lineElement w i)⁻¹ * k.1) ∈ lineStabilizer w i ↔
      ∃ c : ResField w, (reduceGL k).1.col i = c • z := by sorry

end LineStabilizer

section Operators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

def lineHecke : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)

def lineHeckeLower : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)⁻¹

variable (n) in

def sphericalMeanElement : ℂ[GL n (LocField w)] :=
  (Nat.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ᶠ g : GL n (ResField w), .single (liftMatrix g.1).1 1

variable {w} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL n (LocField w)) W)

def lineRaise : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)

def lineLower : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)⁻¹

def sphericalMean : Module.End ℂ W := ρ.asAlgebraHom (sphericalMeanElement n w)

def lineTranslate (y : W) (z : n → ResField w) : W :=
  ρ (Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1.col i) z).1 y

lemma asAlgebraHom_lineHecke : ρ.asAlgebraHom (lineHecke w i) = lineRaise i ρ := by sorry

lemma asAlgebraHom_lineHeckeLower : ρ.asAlgebraHom (lineHeckeLower w i) = lineLower i ρ := by sorry

lemma asAlgebraHom_sphericalMeanElement :
  ρ.asAlgebraHom (sphericalMeanElement n w) = sphericalMean ρ := by sorry

end Operators

section FixedVectors

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}
  {k : localIntGL n w} {z ξ : n → ResField w}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL n (LocField w)) W}
  {y : W}

lemma lineRaise_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ y ∈ levelSpace ρ (lineStabilizer w i) := by sorry

lemma lineLower_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineLower i ρ y ∈ levelSpace ρ (lineStabilizer w i) := by sorry

lemma lineTranslate_eq_apply_of_col_eq_smul (hy : y ∈ levelSpace ρ (lineStabilizer w i))
    (hz : z ≠ 0) {c : ResField w} (hk : (reduceGL k).1.col i = c • z) :
    lineTranslate i ρ y z = ρ k.1 y := by sorry

lemma lineTranslate_eq_self (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hz : z ≠ 0)
    (h_line : ∀ j ≠ i, z j = 0) : lineTranslate i ρ y z = y := by sorry

lemma apply_lineTranslate (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hz : z ≠ 0)
    (k : localIntGL n w) :
    ρ k.1 (lineTranslate i ρ y z) = lineTranslate i ρ y ((reduceGL k).1 *ᵥ z) := by sorry

lemma apply_sum_lineTranslate (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (k : localIntGL n w)
    {S S' : Finset (n → ResField w)} (hS : 0 ∉ S)
    (h_iff : ∀ z : n → ResField w, z ∈ S ↔ (reduceGL k).1 *ᵥ z ∈ S') :
    ρ k.1 (∑ z ∈ S, lineTranslate i ρ y z) = ∑ z ∈ S', lineTranslate i ρ y z := by sorry

lemma apply_liftMatrix_eq (hy : y ∈ levelSpace ρ (lineStabilizer w i)) {g : GL n (ResField w)}
    (hk : reduceGL k = g) : ρ (liftMatrix g.1).1 y = ρ k.1 y := by sorry

lemma sphericalMean_apply [Fintype (GL n (ResField w))] (x : W) : sphericalMean ρ x =
    (Fintype.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ g : GL n (ResField w), ρ (liftMatrix g.1).1 x := by sorry

lemma sphericalMean_eq_self (hy_Kw : y ∈ levelSpace ρ (localIntGL n w)) :
    sphericalMean ρ y = y := by sorry

lemma sphericalMean_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    sphericalMean ρ y ∈ levelSpace ρ (localIntGL n w) := by sorry

lemma sphericalMean_apply_translate (hy : y ∈ levelSpace ρ (lineStabilizer w i))
    (k : localIntGL n w) : sphericalMean ρ (ρ k.1 y) = sphericalMean ρ y := by sorry

lemma lineRaise_eq_sum [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ y = ∑ ξ : n → ResField w with ξ i = 1, ρ (raiseCosetRep i ξ) y := by sorry

lemma lineLower_eq_sum [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineLower i ρ y = ∑ z : n → ResField w with z i = 1, ρ (lowerCosetRep i z) y := by sorry

lemma raiseCosetRep_apply_lineLower [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hξ : ξ i = 1) :
    ρ (raiseCosetRep i ξ) (lineLower i ρ y) =
      ∑ z : n → ResField w with ξ ⬝ᵥ z = 1, lineTranslate i ρ y z := by sorry

lemma sum_lineTranslate [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    ∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z =
      ((w.q : ℂ) ^ Fintype.card n - 1) • sphericalMean ρ y := by sorry

theorem lineRaise_lineLower (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ (lineLower i ρ y) = (w.q : ℂ) ^ (Fintype.card n - 2 : ℤ) •
      (y + ((w.q : ℂ) ^ Fintype.card n - 1) • sphericalMean ρ y) := by sorry

end FixedVectors

section LineOperators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}

theorem inner_lineRaise {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Representation ℂ (GL n (LocField w)) W}
    (hρ : ∀ (g : GL n (LocField w)) (x y : W), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {x y : W}
    (hx : x ∈ levelSpace ρ (lineStabilizer w i)) (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    ⟪lineRaise i ρ x, y⟫_ℂ = ⟪x, lineLower i ρ y⟫_ℂ := by sorry

variable {g h : GL n (LocField w)}

structure KeepsLineMod (i : n) (g : GL n (LocField w)) : Prop where

  v_le_one : ∀ a b : n, v (g a b) ≤ 1

  keepsLine : KeepsLine i (g.1.map residueOrZero)

lemma KeepsLineMod.mul (hg : KeepsLineMod i g) (hh : KeepsLineMod i h) :
    KeepsLineMod i (g * h) := by sorry

lemma KeepsLineMod.residue_mul_apply_self (hg : KeepsLineMod i g) (hh : KeepsLineMod i h) :
    residueOrZero ((g * h) i i) = residueOrZero (g i i) * residueOrZero (h i i) := by sorry

lemma keepsLineMod_of_mem (hg : g ∈ lineStabilizer w i) : KeepsLineMod i g := by sorry

lemma keepsLineMod_lineElement : KeepsLineMod i (lineElement w i) := by sorry

lemma keepsLineMod_of_mem_doubleCoset
    (hg : g ∈ doubleCoset (lineElement w i) (lineStabilizer w i) (lineStabilizer w i)) :
    KeepsLineMod i g ∧ residueOrZero (g i i) = 0 := by sorry

lemma spanOn_mono {G : Type} [Group G] {D D' : Set G} (h_sub : D ⊆ D') :
    spanOn ℂ D ≤ spanOn ℂ D' := by sorry

variable (w i) in

theorem lineHecke_pow_mem_spanOn {m : ℕ} (hm : 0 < m) : lineHecke w i ^ m ∈
    spanOn ℂ {g : GL n (LocField w) | ∀ k ∈ lineStabilizer w i, HasSimpleZero (g * k)} := by sorry

end LineOperators
end New

end
