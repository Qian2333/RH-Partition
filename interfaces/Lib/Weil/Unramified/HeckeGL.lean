import Lib.Adelic.Unitary.CongruenceLevels
import Lib.LocalGL.Iwahori.ParahoricStructure

noncomputable section

section HeckeGL

open Matrix IsLocalRing Module Valued DoubleCoset Set Finset WithZero Projectivization

namespace New

section

variable (n : Type*)
  {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  (w : FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

instance : CompactSpace 𝒪[LocField w] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Unramified.HeckeGL.2174008262._hygCtx._hyg.12", "inst._@.Lib.Weil.Unramified.HeckeGL.2174008262._hygCtx._hyg.15", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : CompactSpace (localIntGL n w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "E", "inst._@.Lib.Weil.Unramified.HeckeGL.1664597290._hygCtx._hyg.6", "inst._@.Lib.Weil.Unramified.HeckeGL.1664597290._hygCtx._hyg.9", "inst._@.Lib.Weil.Unramified.HeckeGL.1664597290._hygCtx._hyg.12", "inst._@.Lib.Weil.Unramified.HeckeGL.1664597290._hygCtx._hyg.15", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def localCongruence (m : ℕ) : Subgroup (GL n (LocField w)) :=
  congruenceGL (v.leSubmodule (exp (-m.succ))) id

end

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

lemma mem_localCongruence {m : ℕ} :
    g ∈ localCongruence n w m ↔
      g ∈ intGL n v.integer ∧ ∀ a b : n, v ((g.val - 1) a b) ≤ exp (-(m.succ : ℤ)) := by sorry

lemma isOpen_localCongruence {m : ℕ} : (localCongruence n w m).IsOpen := by sorry

lemma mem_localCongruence_zero :
    g ∈ localCongruence n w 0 ↔ ∃ h : g ∈ intGL n v.integer, reduceGL ⟨g, h⟩ = 1 := by sorry

lemma eventually_localCongruence_subset {s : Set (GL n (LocField w))} (hs : s ∈ nhds 1) :
    ∀ᶠ m : ℕ in Filter.atTop, (localCongruence n w m : Set (GL n (LocField w))) ⊆ s := by sorry

lemma pow_pow_mem_localCongruence {q : ℕ} (hq : (q : NumberField.RingOfIntegers E) ∈ w.asIdeal)
    (hg_zero : g ∈ localCongruence n w 0) (k : ℕ) :
    g ^ q ^ k ∈ localCongruence n w k := by sorry

def residueOrZero (x : LocField w) : ResField w :=
  if h : v x ≤ 1 then residue (LocInt w) ⟨x, h⟩ else 0

abbrev residueKer (z : Matrix m n (LocField w)) : Submodule (ResField w) (n → ResField w) :=
  (z.map residueOrZero).mulVecLin.ker

lemma residueOrZero_coe (y : LocInt w) : residueOrZero y.val = residue (LocInt w) y := by sorry

@[simp]
lemma residueOrZero_eq_zero {x : LocField w} : residueOrZero x = 0 ↔ v x ≠ 1 := by sorry

lemma residueOrZero_eq_zero_iff_lt {x : LocField w} (hx_le : v x ≤ 1) :
    residueOrZero x = 0 ↔ v x < 1 := by sorry

omit [DecidableEq n] in

lemma map_residueOrZero_mul {y : Matrix n n (LocField w)} (hz : ∀ (i : m) (j : n), v (z i j) ≤ 1)
    (hy : ∀ i j : n, v (y i j) ≤ 1) :
    (z * y).map residueOrZero = z.map residueOrZero * y.map residueOrZero := by sorry

omit [DecidableEq n] in

lemma card_sub_rank_eq_finrank_ker {k : Type*} [Field k] (x : Matrix m n k) :
    Fintype.card n - x.rank = finrank k x.mulVecLin.ker := by sorry

lemma index_stabilizer_line {F : Type*} [Field F] [Finite F] (i : n) {H : Subgroup (GL n F)}
    (hH : ∀ g : GL n F, g ∈ H ↔ ∀ j ≠ i, g j i = 0) :
    H.index = ∑ j ∈ Finset.range (Fintype.card n), Nat.card F ^ j := by sorry

lemma diagGL_ite_mem_basicDoubleCoset (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    diagGL (fun i : n ↦ if i ∈ s then ϖ else 1) ∈ basicDoubleCoset n w #s := by sorry

lemma finrank_residueKer_diagGL (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    finrank (ResField w) (residueKer (diagGL fun i : n ↦ if i ∈ s then ϖ else 1).val) = #s := by sorry

lemma diagGL_mem_basicDoubleCoset (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    diagGL (fun i : n ↦ if i ∈ s then ϖ else 1) ∈ basicDoubleCoset n w #s ∧
      finrank (ResField w) (residueKer (diagGL fun i : n ↦ if i ∈ s then ϖ else 1).val) = #s := by sorry

lemma mul_mul_mem_basicDoubleCoset (hg : g ∈ basicDoubleCoset n w j) {k k' : GL n (LocField w)}
    (hk : k ∈ localIntGL n w) (hk' : k' ∈ localIntGL n w) :
    k * g * k' ∈ basicDoubleCoset n w j := by sorry

lemma v_mul_inv_le_one_iff (hg : g ∈ basicDoubleCoset n w j) :
    (∀ (a : m) (b : n), v ((z * g⁻¹.val) a b) ≤ 1) ↔
      (∀ (a : m) (b : n), v (z a b) ≤ 1) ∧ residueKer g.val ≤ residueKer z := by sorry

lemma mul_inv_mem_localIntGL_iff (hg : g ∈ basicDoubleCoset n w j)
    (hg' : g' ∈ basicDoubleCoset n w i) :
    g * g'⁻¹ ∈ localIntGL n w ↔ residueKer g.val = residueKer g'.val := by sorry

lemma exists_residueKer_eq_and_inv_mul_mem_localIntGL (hg : g ∈ basicDoubleCoset n w j)
    (h_finrank : finrank (ResField w) (residueKer g.val) = finrank (ResField w) U) :
    ∃ k ∈ basicDoubleCoset n w j, residueKer k.val = U ∧ k⁻¹ * g ∈ localIntGL n w := by sorry

omit [DecidableEq n] in
lemma exists_card_eq_finrank : ∃ s : Finset n, #s = finrank (ResField w) U := by sorry

lemma exists_mem_basicDoubleCoset_residueKer_eq :
    ∃ k ∈ basicDoubleCoset n w (finrank (ResField w) U), residueKer k.val = U := by sorry

def basicCosetRep : GL n (LocField w) :=
  (exists_mem_basicDoubleCoset_residueKer_eq U).choose

lemma basicCosetRep_mem_basicDoubleCoset :
    basicCosetRep U ∈ basicDoubleCoset n w (finrank (ResField w) U) := by sorry

lemma residueKer_basicCosetRep : residueKer (basicCosetRep U).val = U := by sorry

lemma basicCosetRep_mem_and_residueKer_eq :
    basicCosetRep U ∈ basicDoubleCoset n w (finrank (ResField w) U) ∧
    residueKer (basicCosetRep U).val = U := by sorry

lemma finrank_residueKer (hg : g ∈ basicDoubleCoset n w j) :
    finrank (ResField w) (residueKer g.val) = j := by sorry

lemma basicDoubleCoset_eq (hg : g ∈ basicDoubleCoset n w j) :
    basicDoubleCoset n w j = doubleCoset g (localIntGL n w) (localIntGL n w) := by sorry

lemma le_card_of_mem_basicDoubleCoset (hg : g ∈ basicDoubleCoset n w j) :
    j ≤ Fintype.card n := by sorry

instance : Fintype (Submodule (ResField w) (n → ResField w)) := .ofFinite _

lemma transposeGL_mem_basicDoubleCoset :
    transposeGL g ∈ basicDoubleCoset n w j ↔ g ∈ basicDoubleCoset n w j := by sorry

@[simp]
lemma isHeckeFunction_basicDoubleCoset (j : ℕ) :
    IsHeckeFunction (localIntGL n w) ((basicDoubleCoset n w j).indicator
      (1 : GL n (LocField w) → A)) := by sorry

lemma indicator_basicDoubleCoset_mul_inv (j : ℕ) (g : GL n (LocField w)) (k : localIntGL n w) :
    (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) (g * k)⁻¹ =
      (basicDoubleCoset n w j).indicator 1 g⁻¹ := by sorry

lemma heckeFun_basicDoubleCoset_inv {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeFun π (localIntGL n w) (fun g : GL n (LocField w) ↦
      (basicDoubleCoset n w j).indicator 1 g⁻¹) x =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | finrank (ResField w) U = j},
        π (basicCosetRep U)⁻¹ x := by sorry

lemma heckeGL_eq_sum {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeGL π j x =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | finrank (ResField w) U = j},
        π (transposeGL (basicCosetRep U)) x := by sorry

lemma scalar_mul_mem_basicDoubleCoset_iff (hϖ : Valued.v ϖ.val = exp (-1))
    (hn : Fintype.card n = i + j) (x : GL n (LocField w)) :
    GeneralLinearGroup.scalar n ϖ * x ∈ basicDoubleCoset n w j ↔
      x⁻¹ ∈ basicDoubleCoset n w i := by sorry

lemma heckeGL_dual {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w))
    (hϖ : v ϖ.val = exp (-1)) (hn : Fintype.card n = i + j) :
    π (GeneralLinearGroup.scalar n ϖ)
        (heckeFun π (localIntGL n w) (fun g : GL n (LocField w) ↦
          (basicDoubleCoset n w i).indicator 1 g⁻¹)
          x) =
      heckeGL π j x := by sorry

lemma heckeGL_zero {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeGL π 0 x = x := by sorry

end New

end HeckeGL

section PrincipalLevelCriteria

open NumberField Matrix Valued

namespace New

variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [Fintype n'] {a : 𝓞 E}

lemma sub_one_mem_span_iff_atPlace {g : Gf E n} {i j : n} (hg : g ∈ stdLevel E n) :
    ((g : Matrix n n (𝔸f E)) - 1) i j ∈ Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a ↔
      ∀ u : FinPlace E, a ∈ u.asIdeal → v (((g.atPlace u).val - 1) i j) ≤ u.intValuation a := by sorry

lemma inf_supportedOn_le_principalLevel {S : Set (FinPlace E)}
    (h_not_mem : ∀ w ∈ S, a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal) :
    stdLevel E n ⊓ Gf.supportedOn n S ≤ principalLevel n a := by sorry

lemma block_embFin {E : Type} [Field E] [CMType E]
    [DecidableEq n'] (ε : n ⊕ Unit ≃ n') (γ : U (stdSpace E n).J) :
    U.block ε ((stdSpace E n).embFin γ, 1) = stdEmbFin (U.block ε (γ, 1)) := by sorry

end New

end PrincipalLevelCriteria

end
