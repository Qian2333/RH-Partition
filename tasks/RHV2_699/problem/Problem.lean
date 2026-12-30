import Lib.ClassField.Avatar.HeckeBaseChange
import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.GLn.Branching.IntegralMap
import Lib.General.Algebra.LevelModulus
import New.UpperBound.Objects.LiftChains
import New.UpperBound.Objects.Weights
import New.UpperBound.Seesaw.AdmissibleCombinations

noncomputable section

namespace New

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

omit [WeilData E] in

@[simp] lemma scalarFin_atPlace (ν : unitary (𝔸f E)) (w : FinPlace E) :
    ((scalarFin n ν).atPlace w).1 = diagonal fun _ : n ↦ ν.1 w := by sorry

lemma Seesaw.pairWeilFinite_scalarFin (a b : AutChar E) (ν ν' : unitary (𝔸f E)) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n ν, scalarFin n' ν') =
      pairChar (s := 1) (s' := 1) a b ((1, scalarFin n ν), 1, scalarFin n' ν') •
        pairWeilFinite (stdSpace E n) (stdSpace E n') 1 1 (1, scalarFin n' (ν' / ν)) := by sorry

variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
variable (n) in

abbrev Seesaw.poleColumn (y : n' → P → ZMod N) : n' × (n ⊕ Unit) → 𝔸f E :=
  fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0

variable (m) in

abbrev Seesaw.poleRow (y : n' → P → ZMod N) : (m ⊕ Unit) × n' → 𝔸f E :=
  fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fact N.Prime] in

lemma Seesaw.poleColumn_apply_eq_zero (y : n' → P → ZMod N) (k : n' × (n ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) : poleColumn n y k w = 0 := by sorry

omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime] [Fintype m] [DecidableEq m] in

lemma Seesaw.poleRow_apply_eq_zero (y : n' → P → ZMod N) (k : (m ⊕ Unit) × n') (w : FinPlace E)
    (hw_star : star w ∉ P) : poleRow m y k w = 0 := by sorry

open scoped Classical in
variable (n n' P N m) in

def Seesaw.doubleLiftGluing : Module.End ℂ
    (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart ⊗[ℂ]
      ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :=
  ∑ y : n' → P → ZMod N,
    TensorProduct.map (heisenbergFinPart _ (poleColumn n y)) (heisenbergFinPart _ (poleRow m y))

abbrev Space.vacuumProjFinPart {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

namespace IsSplitLevel

def detCharAt (χ : HeckeChar E) (k : ℕ) : GL n (LocProd P) →* ℂˣ :=
  (localChar P χ (-k)).toUnitHom.comp det

def schrodingerOpAt [_h : IsSplitLevel P N] : (Matrix n' n (LocProd P) → ℂ) →ₗ[ℂ]
    Module.End ℂ ((stdSpace E n).hom (stdSpace E n')).finitePart :=
  LinearMap.mk₂ ℂ
    (fun Ψ v ↦ ⟨_, schrodingerOp_mem_finitePart P (Ψ ∘ fun T ↦ (vecToMatrix T).map (evalPlaces P))
      v.2⟩)
    (by simp [Pi.add_comp]) (by simp [Pi.smul_comp]) (by simp) (by simp)

variable [h : IsSplitLevel P N]

def embedGL : GL n (LocProd P) →* Gf E n :=
  (ofSplitPlaces h.star_notMem).comp (.pi fun w ↦ map (Pi.evalRingHom _ w))

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma atPlaces_embedGL (g : GL n (LocProd P)) : atPlaces P (embedGL g) = g := by sorry

open scoped Classical in
omit [WeilData E] in

lemma atPlace_embedGL_diagN (w : P) : (embedGL (h.diagN n S)).atPlace w =
    diagGL fun i : n ⊕ Unit ↦
      if i.isLeft then 1 else if ↑w ∈ S then .mk0 (N : LocField w.1) NeZero.out else 1 := by sorry

omit [WeilData E] [Fact N.Prime] in
lemma embedGL_mem_supportedOn (g : GL n (LocProd P)) : embedGL g ∈ supportedOn n P := by sorry

include h

section

omit [WeilData E] [Fact N.Prime]

lemma isConjDisjoint : Set.IsConjDisjoint (E := E) P := by sorry

lemma natCast_level_mem : ∀ w ∈ P, ↑N ∈ w.1 := by sorry

lemma mem_integralAbove_of_inclGL_eq {g : Gf E n} {a : GL n (O (F := LocProd P))}
    (ha : inclGL a = atPlaces P g) : g ∈ integralAbove n N := by sorry

end

section

omit [WeilData E]

lemma reduction_eq_iff_idem_mul_mem {x : O (F := LocProd P)} {c : P → ZMod N} {u : 𝔸f E}
    (hx : x.1 = evalPlaces P (N * u)) :
    h.reduction x = c ↔ idem P * (u - residueOverN c) ∈ Ô E := by sorry

omit h in

lemma exists_embedGL_scalar_eq_scalarFin [h : IsSplitLevel P N] {ν : unitary (𝔸f E)} (w : P)
    (h_int : ν.1 ∈ Ô E) (h_supp : ∀ v : FinPlace E, v ≠ w.1 → star v ≠ w.1 → ν.1 v = 1) :
    ∃ x : (O (F := LocProd P))ˣ, (∀ v : P, v ≠ w → h.reduction x v = 1) ∧
      h.embedGL (inclGL (scalar n x)) = scalarFin n ν := by sorry

omit h [DecidableEq n] [DecidableEq n'] in

lemma liftFn_eq_residueDatum [h : IsSplitLevel P N] (f : Matrix n' n (P → ZMod N) → ℂ) :
    (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦ (vecToMatrix T).map (evalPlaces P)) =
    residueDatum (fun w : P ↦ w.1) fun T : (w : P) → Matrix n' n (ResField w.1) ↦
      f (of fun (i : n') (j : n) (w : P) ↦ residueEquiv w (T w i j)) := by sorry

instance isSchwartzBruhat_liftFn (f : Matrix n' n (P → ZMod N) → ℂ) :
    IsSchwartzBruhat P (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦
      (vecToMatrix T).map (evalPlaces P)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "n'", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.5", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.8", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.14", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.17", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.20", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.23", "P", "N", "inst._@.New.UpperBound.Objects.Columns.3863580116._hygCtx._hyg.39", "h", "f"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit h in

lemma isSchwartzBruhat_liftFn_mul [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (k : GL n' (LocProd P)) :
    IsSchwartzBruhat P fun T : n' × n → 𝔸f E ↦
      h.liftFn f (k⁻¹.val * (vecToMatrix T).map (evalPlaces P) * g.val) := by sorry

end

omit h in

lemma pairWeilFinite_schrodingerOpAt [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (a b : AutChar E) (k : GL n' (LocProd P))
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (h.embedGL g, h.embedGL k)
        (h.schrodingerOpAt (h.liftFn f) v) =
      ((detCharAt (b.spaceChar (card n')) (card n') g)⁻¹ *
          detCharAt (a.spaceChar (card n)) (card n) k) •
        h.schrodingerOpAt
          (fun T : Matrix n' n (LocProd P) ↦ h.liftFn f (k⁻¹.val * T * g.val)) v := by sorry

omit h [Fact N.Prime] in

lemma detCharAt_inclGL [_h : IsSplitLevel P N] (a : AutChar E)
    (h_unr : ∀ w ∈ P, CharUnramifiedAt a.baseChange.finPart w) (i k : ℕ)
    (g : GL n (O (F := LocProd P))) : detCharAt (a.spaceChar i) k (inclGL g) = 1 := by sorry

section

omit [WeilData E]

omit h in

lemma norm_detCharAt_diagN_anti [h : IsSplitLevel P N] {ι : ℂ →+* ℂ_[N]} {χ : HeckeChar E}
    {k k' : ℕ} (hk : k ≤ k') :
    ‖ι (detCharAt χ k' (h.diagN n S))‖ ≤ ‖ι (detCharAt χ k (h.diagN n' S))‖ := by sorry

open scoped Classical in

lemma diagN_eq_sdiff_mul (S : Finset (FinPlace E)) : h.diagN n P = diagN n (P \ S) * diagN n S := by sorry

omit h in

lemma exists_sub_residueOverN_mem_iff [h : IsSplitLevel P N] (z : 𝔸f E) :
    ∃ b : P → ZMod N, ∀ y : P → ZMod N,
      idem P * (z - residueOverN y) ∈ Ô E ↔ idem P * ((N : 𝔸f E) * z) ∈ Ô E ∧ b = y := by sorry

lemma star_residueOverN_mul_self (y : P → ZMod N) : star (residueOverN y) * residueOverN y = 0 := by sorry

end

section Glued

omit h

omit [WeilData E] [Fact N.Prime] in

lemma idem_add_star_eq [hP : IsSplitLevel P N] (hS : IsSplitLevel S N) :
    (idem P + star (idem P) : 𝔸f E) = idem S + star (idem S) := by sorry

omit [WeilData E] in

lemma exists_sub_mem_and_sub_star_mem_iff [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    {p : 𝔸f E} (hp : p = 1 + idem S * ((N : 𝔸f E) - 1)) (t s : 𝔸f E) :
    ∃ b : S → ZMod N, ∀ y : S → ZMod N,
      idem P * (t - residueOverN y) ∈ Ô E ∧ idem P * (s - star (residueOverN y)) ∈ Ô E ↔
        (idem P * (t * p) ∈ Ô E ∧ idem P * (((N : 𝔸f E) + 1 - p) * s) ∈ Ô E) ∧ b = y := by sorry

open scoped Classical in

lemma sum_translate_eq_gluedDatum [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (T : n' × (n ⊕ Unit) → 𝔸f E) (R : (m ⊕ Unit) × n' → 𝔸f E) :
    ∑ y : n' → S → ZMod N,
        schrodingerAct P (poleColumn n y) (boxIndicator (n' × (n ⊕ Unit)) P) T *
          schrodingerAct P (poleRow m y) (boxIndicator ((m ⊕ Unit) × n') P) R =
      hP.gluedDatum ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
        ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P)) := by sorry

open scoped Classical in

lemma doubleLiftGluing_eq_sum_schrodingerOpAt [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (v' : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :
    doubleLiftGluing n n' S N m
        (vacuumProjFinPart ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')) S v ⊗ₜ[ℂ]
          vacuumProjFinPart ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))) S v') =
      ∑ z : n' → P → ZMod N,
        hP.schrodingerOpAt (fun T : Matrix n' (n ⊕ Unit) (LocProd P) ↦
            hP.lastColDatum z (T * (hP.diagN n S).val)) v ⊗ₜ[ℂ]
          hP.schrodingerOpAt (fun R : Matrix (m ⊕ Unit) n' (LocProd P) ↦
            hP.charDatum z ((hP.diagN m (P \ S)).val * R)) v' := by sorry

end Glued

end IsSplitLevel

end New

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

@[simp] lemma piN_ne_zero : D.piN ≠ 0 := by sorry

def piNPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.mpr D.piN_ne_zero)).toFinset

lemma mem_piNPlaces : w ∈ D.piNPlaces ↔ D.piN ∈ w.asIdeal := by sorry

lemma star_mem_piNPlaces_iff (hN_mem : ↑D.N ∈ w.asIdeal) :
    star w ∈ D.piNPlaces ↔ w ∉ D.piNPlaces := by sorry

protected lemma isSplitLevel_piNPlaces : IsSplitLevel D.piNPlaces D.N := by sorry

lemma card_piNPlaces : #D.piNPlaces = D.f := by sorry

def levelX : Subgroup (Gf D.E (D.X j)) :=
  D.chosenLevel (n := D.X j) ⊓
    (congruenceGL (Ô D.E ∙ algebraMap (NumberField.RingOfIntegers D.E) (𝔸f D.E) D.piN)
        Sum.inr).subgroupOf (U 1)

lemma principalLevel_le_levelX : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j := by sorry

instance isLevel_levelX {j : ℕ} : IsLevel (D.levelX j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  Fintype.equivOfCardEq <| by
    simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
    grind [ϱ, n]

lemma card_X : card (D.X j) = D.n j := by sorry

lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 := by sorry

lemma cast_diagramWeight_columnCount (τ : D.Φ) (i : ℕ) :
    (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) =
      D.liftDiagram j τ i := by sorry

structure IsBranchingMap
    (br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ) :
      Prop where

  mul_weylRep (R : Type) [Field R] [CharZero R] (g : D.Φ → GL (D.Y D.m) R) (z : D.Φ → Rˣ)
    (y : D.Φ → GL (D.X D.m) R)
    (hy : ∀ τ : D.Φ, (y τ).val = GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
      (fun τ : D.Φ ↦ (g τ).val) (fun τ : D.Φ ↦ (z τ).val) τ) :
    br.map ((↑) : ℤ → R) * weylRep D.columnCount (D.lastEntry D.m) y =
      (∏ τ : D.Φ, z τ ^ D.branchExponent τ) •
        (weylRep D.columnsY (D.lastEntry D.m) g * br.map ((↑) : ℤ → R))

  weylNormSq_le (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ) :
    weylNormSq (br.map (↑) *ᵥ ξ) ≤ Real.exp (D.x ^ 70) * weylNormSq ξ

  spans : SpansBranchingMaps (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) (D.lastEntry D.m)
    (D.lastEntry D.m) (br.map (↑))

lemma exists_sum_columnsY_le_and_pow_le_exp :
    ∃ l : ℕ, (∑ τ : D.Φ, ∑ u ∈ Ico D.k (card (D.Y D.m)), u * D.columnsY τ u ≤ l) ∧
      (((l : ℝ) ^ l) ^ 3) ^ 2 ≤ Real.exp (D.x ^ 70) := by sorry

lemma exists_isBranchingMap :
    ∃ br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ,
      D.IsBranchingMap br := by sorry

def branching : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ :=
  D.exists_isBranchingMap.choose

lemma isBranchingMap_branching : D.IsBranchingMap D.branching := by sorry

lemma classAut_levelX_zero_eq_bot :
    ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.levelX 0) g = ⊥ := by sorry

abbrev SourceForm := levelSpace (algFormRep D.columnCount (D.lastEntry 0)) (D.levelX 0)

abbrev FormX : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.columnCount → ℂ) :=
  AlgForm (D.X j) D.columnCount (D.lastEntry j)

def borderU :
    U (1 : Matrix (D.Y D.m) (D.Y D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (Equiv.refl Unit))).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f D.E))))

def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) •
    ((D.branching.map (↑)).mulVecLin.compLeft (U 1) ∘ₗ
      .funLeft ℂ (WeylIndex (D.X D.m) D.columnCount → ℂ) D.borderU).restrict
      (p := AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m))
      (q := AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)) (by
    rintro ψ ⟨smooth, equivariant⟩
    refine ⟨?_, fun γ g ↦ ?_⟩
    ·
      have cont : Continuous D.borderU := by
        refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)

        simp [U.sum]
        fun_prop
      exact ((rightStabilizer ψ).comap D.borderU).isOpen_mono (fun _ hk ↦ by simp [hk _])
        (smooth.preimage cont)

    simp [stdSpace_weightRep_apply]

    erw [block_embFin, equivariant, stdSpace_weightRep_apply]
    rw [mulVec_mulVec, D.isBranchingMap_branching.mul_weylRep _ _ 1, Finset.prod_eq_one,
      one_smul] <;>
      simp [← ext_iff, GL.blockScalar])

end New.Data

end ColumnDefs

namespace New.Data

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

lemma isLiftWeight_columnCount (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.columnCount
    (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.lastEntry j) := by sorry

abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

@[simps! -isSimp ω]
def liftKernel :
    Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j)
      (D.homX j).finitePart := by

  obtain weight :
      (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
        (D.liftTamePart (ϑ.pow j.succ) j.succ) :=
    D.hasWeight_liftChar
  exact thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
    (by
      convert weight.hasWeight_rankTwist (n := D.X j)
      grind [lastEntry, card_X])
    weight.hasWeight_rankTwist (D.levelX j)

abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j) ⟨P.intVacuum (homX j), SMulMemClass.smul_mem _ (by simp)⟩

abbrev chainCombination (Ψ : D.Translations →₀ ℂ)
    (Φ : D.Translations → ∀ i : ℕ, (D.homX i).finitePart) (j : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX j :=
  Ψ.sum fun x c ↦ c • chain (D.liftKernel ϑ) (Φ x) j

def restrictedChain (Ψ : D.Translations →₀ ℂ) :
    D.SourceForm →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  D.restrictToY ∘ₗ chainCombination ϑ Ψ D.translateDatum D.m ∘ₗ D.SourceForm.subtype

variable (D) in

@[grind! .]
lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by sorry

end LiftKernelDefs

section GoodDatumDefs

open Seesaw Space
open scoped TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : D.Twist)

noncomputable def gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
  doubleLiftGluing (D.InitIndex (2 * i)) (D.X (2 * i + 1)) D.piNPlaces D.N
    (D.InitIndex (2 * i + 1 + 1))
    (v (2 * i) ⊗ₜ v (2 * i + 1))

def admissibleTranslations (q : ℕ) : Set D.Translations :=
  {t : D.Translations | ∀ j : ℕ, t j ∈ translations (D.X (j + 1) × D.X j) q (star ↑D.piM)}

abbrev ChainTensor (D : Data P) : Type :=
  TensorChain (fun i : ℕ ↦ (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart)
    (D.ϱ + 1)

def ChainTensor.IsInvariant (ϑ : D.TameChar) (w : D.ChainTensor) : Prop :=
  ∀ b : ∀ j : ℕ, D.levelX j, b (2 * D.ϱ + 2) = 1 →
    TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j : ℕ ↦ b j) (D.ϱ + 1) w = w

variable (D) in

noncomputable def gluedVacuum (t : D.Translations) : D.ChainTensor :=
  TensorChain.pure (D.gluedDoubleLiftDatum (D.translateDatum t)) (D.ϱ + 1)

noncomputable def plainTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • TensorChain.pure
    (fun i : ℕ ↦ D.translateDatum x (2 * i) ⊗ₜ D.translateDatum x (2 * i + 1)) (D.ϱ + 1)

noncomputable def gluedTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.gluedVacuum x

def supportedTranslations (q : ℕ) : Set D.Translations :=
  {t | ∀ (j : ℕ) (i : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑q ∉ w.asIdeal → t j i w = 0}

structure IsChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends IsAdmissibleCoeffs
    (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
    ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) Ψ where

  isInvariant : (gluedTensor Ψ).IsInvariant ϑ

lemma IsChainDatum.mem_admissibleTranslations {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) {x : D.Translations} (hx : x ∈ Ψ.support) :
    x ∈ D.admissibleTranslations ϑ.normQ := by sorry

noncomputable def restrictToYOfEq {l : ℕ} (hl : D.m = l) :
    D.FormX l →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) := by
  subst hl
  exact D.restrictToY

lemma restrictToYOfEq_apply {l : ℕ} (hl : D.m = l) (F : ∀ j : ℕ, D.FormX j) :
    restrictToYOfEq hl (F l) = D.restrictToY (F D.m) := by sorry

noncomputable abbrev chainOfTensor (ϑ : D.TameChar) (φ : D.FormX 0) :
    D.ChainTensor →ₗ[ℂ] D.FormX (2 * D.ϱ + 2) :=
  TensorChain.lift (TensorChain.liftInPairs fun j : ℕ ↦ (D.liftKernel ϑ j).lift) φ (D.ϱ + 1)

noncomputable def compositeLift (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two (chainOfTensor ϑ φ (gluedTensor Ψ))

structure IsWeakChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends
    IsAdmissibleCoeffs (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      (Real.exp (D.x ^ 60)) Ψ where

  isJointlyInvariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
    (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum

end GoodDatumDefs

end New.Data

end
