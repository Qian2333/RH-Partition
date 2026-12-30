import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.Adelic.Hecke.Basic
import Lib.General.Topology

noncomputable section

section SpaceDefs

open NumberField MeasureTheory Measure Matrix GeneralLinearGroup WithZero Filter Valued

namespace New

section Components

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  (w : FinPlace E)

lemma matrix_ext_evalAt {m n : Type*} {M N : Matrix m n (𝔸f E)}
    (h : ∀ u : FinPlace E, M.map (evalAt u) = N.map (evalAt u)) : M = N := by sorry

@[simps!]
def evalInf (v : InfinitePlace E) : 𝔸 E →+* ℂ := (Pi.evalRingHom _ v).comp (RingHom.fst ..)

lemma matrix_ext_𝔸 {m n : Type*} {M N : Matrix m n (𝔸 E)}
    (h_inf : ∀ v : InfinitePlace E, M.map (evalInf v) = N.map (evalInf v))
    (h_fin : M.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) =
      N.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))) : M = N := by sorry

def singleGL : GL n (LocField w) →* GL n (𝔸f E) :=
  Units.map
    { toFun g := 1 + (g - 1).map (singleAdele w)
      map_one' := by simp
      map_mul' := by noncomm_ring [← Matrix.map_mul, ← Matrix.map_add _ (map_add _), implies_true] }

@[simp]
lemma evalAt_singleGL (g : GL n (LocField w)) :
    (singleGL w g : GL n (𝔸f E)).map (evalAt w) = g := by sorry

@[simp]
lemma evalAt_singleGL_of_ne {u w : FinPlace E} (h : u ≠ w) (g : GL n (LocField w)) :
    (singleGL w g).map (evalAt u) = 1 := by sorry

lemma GL_ext_evalAt {a b : GL n (𝔸f E)}
    (h : ∀ u : FinPlace E, a.map (evalAt u) = b.map (evalAt u)) : a = b := by sorry

variable {R : Type _} [CommRing R] {O : Subring R}

lemma units_matrix_eq_intGL : (O.matrix (n := n)).units = intGL n O := by sorry

lemma isOpen_intGL [TopologicalSpace R] (h : IsOpen (O : Set R)) : (intGL n O).IsOpen := by sorry

variable [TopologicalSpace R] [IsTopologicalRing R]

lemma isCompact_intGL [T2Space R] (h : IsCompact (O : Set R)) :
    IsCompact (intGL n O : Set (GL n R)) := by sorry

lemma isOpen_congruenceGL {m : Type*} {e : m → n} [Finite m] {M : Submodule O R}
    (hO : IsOpen (O : Set R)) (hM : IsOpen (M : Set R)) : (congruenceGL M e).IsOpen := by sorry

lemma eventually_congruenceGL_subset {ι : Type*} {l : Filter ι} {s : Set (GL n R)}
    {M : ι → Submodule O R} (h_small : Tendsto (fun i : ι ↦ (M i : Set R)) l (nhds 0).smallSets)
    (hs : s ∈ nhds (1 : GL n R)) :
    ∀ᶠ i : ι in l, ∀ g ∈ congruenceGL (M i) id, g ∈ s := by sorry

end Components

section Groups

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (w : FinPlace E)

abbrev localIntGL : Subgroup (GL n (LocField w)) := intGL n (LocInt w).toSubring

def basicDoubleCoset (j : ℕ) : Set (GL n (LocField w)) :=
  {g : GL n (LocField w) |
    (∀ a b : n, v (g a b) ≤ 1) ∧ (∀ a b : n, v (g⁻¹ a b) ≤ exp 1) ∧ v g.val.det = exp (-↑j)}

variable (E) [IsCMField E]

@[instance_reducible]
def Gf : Type _ := ↥(U (1 : Matrix n n (𝔸f E)))
  deriving Group, TopologicalSpace, MeasurableSpace, DistribMulAction _ (n → 𝔸f E), PolishSpace,
  CoeOut _ (GL n (𝔸f E)), CoeOut _ (Matrix n n (𝔸f E)), SecondCountableTopology

instance : ContinuousSMul (Gf E n) (n → 𝔸f E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.Defs.1571706749._hygCtx._hyg.3", "inst._@.Lib.Adelic.Unitary.Defs.1571706749._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Unitary.Defs.1571706749._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.Defs.1571706749._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.Defs.1571706749._hygCtx._hyg.18"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [IsEmpty n] in
deriving instance Subsingleton for Gf E n

@[simp]
lemma Gf.coe_mul (g k : Gf E n) : (g * k).val = g.val * k.val := by sorry

@[simp]
lemma Gf.coe_mul_U (g : Gf E n) (k : U 1) : (g * k).val = g.val * k.val := by sorry

@[simp]
lemma Gf.coe_inv (g : Gf E n) : g⁻¹.val = g.val⁻¹ := by sorry

@[simp]
lemma Gf.coe_one : (1 : Gf E n).val = 1 := by sorry

@[simp]
lemma Gf.subtype_eq_val (g : Gf E n) :
    DFunLike.coe (F := Gf E n →* GL n (𝔸f E)) (U (1 : Matrix n n (𝔸f E))).subtype g = g.val := by sorry

@[simp]
lemma Gf.codRestrict_eq_mk {M : Type*} [Monoid M] (f : M →* GL n (𝔸f E))
    (h : ∀ x : M, f x ∈ U (1 : Matrix n n (𝔸f E))) (x : M) :
    DFunLike.coe (F := M →* Gf E n) (f.codRestrict (U (1 : Matrix n n (𝔸f E))) h) x =
      ⟨f x, h x⟩ := by sorry

@[ext]
lemma Gf.val_ext {g k : Gf E n} (h : g.val = k.val) : g = k := by sorry

def stdLevel : Subgroup (Gf E n) := (intGL n (Ô E)).subgroupOf (U 1)

variable {n} (s : n → ℤˣ)

abbrev GInf : Type _ := InfinitePlace E → USign s

abbrev G : Type _ := GInf E s × Gf E n

instance : Coe (Gf E n) (G E s) := ⟨(1, ·)⟩

def stdForm : Matrix n n (𝔸 E) := diagonal (α := 𝔸 E) fun i ↦ (fun _ ↦ s i, 1)

end Groups

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

@[simp]
abbrev HasLevel {W : Sort*} {S : Type*} [Membership _ S] (F : G E s → W) (K : S) :=
  ∀ k ∈ K, ∀ g : G E s, F (g * (1, k)) = F g

def heckeGL {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
    (π : Representation A (GL n (LocField w)) W) (j : ℕ) : Module.End A W :=
  heckeFun π (localIntGL n w) ((basicDoubleCoset n w j).indicator 1)

lemma evalAt_star_eq_conjLoc {u w : FinPlace E} (h : star u = w) (x : 𝔸f E) :
    evalAt w (star x) = conjLoc h (evalAt u x) := by sorry

lemma evalAt_star_GL {u w : FinPlace E} (h : star u = w) (g : GL n (𝔸f E)) :
    (GeneralLinearGroup.map (evalAt w) (star g)).val =
      ((GeneralLinearGroup.map (evalAt u) g).val.map (conjLoc h))ᵀ := by sorry

@[local simp]
lemma evalAt_star_singleGL {u w : FinPlace E} (h : star u ≠ w) (g : GL n (LocField w)) :
    (star (singleGL w g)).map (evalAt u) = 1 := by sorry

def Gf.atPlace (w : FinPlace E) : Gf E n →* GL n (LocField w) :=
  MonoidHom.comp (GeneralLinearGroup.map (evalAt w)) (U 1).subtype

lemma singleGL_mul_star_singleGL_inv_mem_U {w : FinPlace E} (hw : w.IsSplit)
    (g : GL n (LocField w)) :
    singleGL w g * star (singleGL w g⁻¹) ∈ U (1 : Matrix n n (𝔸f E)) := by sorry

def ofSplitPlace : GL n (LocField w) →* Gf E n :=
  MonoidHom.mk' (fun g ↦ ⟨singleGL w g * star (singleGL w g⁻¹),
    singleGL_mul_star_singleGL_inv_mem_U hw g⟩) fun _ _ ↦
    Subtype.ext <| GL_ext_evalAt fun u ↦ by
      by_cases hu : u = w <;> aesop

@[simp]
lemma atPlace_ofSplitPlace {w : FinPlace E} (hw : w.IsSplit) (g : GL n (LocField w)) :
    (ofSplitPlace hw g).atPlace w = g := by sorry

variable (n) (S : Set (FinPlace E))

def stdLevel.map {S : Type*} [CommRing S] (f : Ô E →+* S) : stdLevel E n →* GL n S :=
  (intGL.map f).comp ((U 1).subtype.subgroupComap (intGL n (Ô E)))

def Gf.supportedOn : Subgroup (Gf E n) :=
  ⨅ w : FinPlace E, ⨅ _ : w ∉ S ∧ star w ∉ S, (atPlace (n := n) w).ker

def localLevel (K : (w : FinPlace E) → Subgroup (GL n (LocField w)) := fun w ↦ localIntGL n w) :
    Subgroup (Gf E n) where
  carrier := {g : Gf E n | ∀ w ∈ S, g.atPlace w ∈ K w}
  mul_mem' := by simp_all [mul_mem]
  one_mem' := by simp
  inv_mem' := by simp_all

def Gf.trivialOn : Subgroup (Gf E n) := ⨅ w ∈ S, (atPlace (n := n) w).ker

end SplitPlaces

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

def stdLevel.reduceAt (w : FinPlace E) : stdLevel E n →* GL n (ResField w) := map n (New.reduceAt w)

lemma mem_localLevel {S : Set (FinPlace E)} {K : (w : FinPlace E) → Subgroup (GL n (LocField w))}
    {g : Gf E n} : g ∈ localLevel n S K ↔ ∀ w ∈ S, g.atPlace w ∈ K w := by sorry

lemma mem_stdLevel {g : Gf E n} : g ∈ stdLevel E n ↔ ∀ i j : n, g.val i j ∈ Ô E := by sorry

lemma isOpen_stdLevel : (stdLevel E n).IsOpen := by sorry

lemma isCompact_stdLevel : IsCompact (stdLevel E n : Set (Gf E n)) := by sorry

class IsLevel (K : Subgroup (Gf E n)) : Prop where

  le : K ≤ stdLevel E n

  isOpen : K.IsOpen

instance : IsLevel (stdLevel E n) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.Defs.859151414._hygCtx._hyg.3", "inst._@.Lib.Adelic.Unitary.Defs.859151414._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Unitary.Defs.859151414._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.Defs.859151414._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.Defs.859151414._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev stdLevelIndex (K : Subgroup (Gf E n)) : ℕ := K.relIndex (stdLevel E n)

@[simps! apply_val]
def mkAdelicGL : (InfinitePlace E → GL n ℂ) × GL n (𝔸f E) →* GL n (𝔸 E) :=
  MonoidHom.toHomUnits
    { toFun g := of fun i j ↦ (fun v ↦ g.1 v i j, g.2 i j)
      map_one' := by
        ext <;> simp [apply_ite Prod.fst, apply_ite Prod.snd, ite_apply, Matrix.one_apply]
      map_mul' g h := Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, ← prod_mk_sum, funext_iff] }

def G.toUnitary : G E s ≃* U (stdForm E s) where
  toFun g :=
    ⟨mkAdelicGL (fun v ↦ g.1 v, g.2), by

      apply matrix_ext_𝔸
      · simp only [↓Matrix.map_mul, stdForm, evalInf_apply, Prod.fst_zero, Pi.zero_apply,
          diagonal_map]
        exact fun v ↦ (g.1 v).property
      · simp only [↓Matrix.map_mul, RingHom.coe_snd, stdForm, Prod.snd_zero, diagonal_map,
          diagonal_one]
        exact g.2.property⟩
  invFun g :=
    (fun v ↦ U.map (evalInf v) (by simp) (by simp [stdForm, signMatrix]) g,
      U.map (RingHom.snd ..) (by simp) (by simp [stdForm]) g)
  map_mul' g k := Subtype.ext (mkAdelicGL.map_mul (_, g.2.1) (_, k.2.1))

@[local simp]
def G.adeleMatrix : Matrix n n (𝔸 E) := g.toUnitary.val.val

@[simp]
lemma G.adeleMatrix_fst (g : G E s) (i j : n) (w : InfinitePlace E) :
    (g.adeleMatrix i j).1 w = (g.1 w).val i j := by sorry

@[simp]
lemma G.adeleMatrix_snd (g : G E s) (i j : n) : (g.adeleMatrix i j).2 = g.2.val i j := by sorry

@[simp]
lemma G.adeleMatrix_one : adeleMatrix (1 : G E s) = 1 := by sorry

@[simp]
lemma G.adeleMatrix_mul (g k : G E s) : (g * k).adeleMatrix = g.adeleMatrix * k.adeleMatrix := by sorry

@[fun_prop]
lemma G.continuous_adeleMatrix : Continuous (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by sorry

instance : PolishSpace (GL n (𝔸f E)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.Defs.806497892._hygCtx._hyg.3", "inst._@.Lib.Adelic.Unitary.Defs.806497892._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Unitary.Defs.806497892._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.Defs.806497892._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance LocallyCompactSpace, BorelSpace, IsTopologicalGroup for Gf E n, G E s

lemma IsLevel.isCompact {K : Subgroup (Gf E n)} [h : IsLevel K] : IsCompact (K : Set (Gf E n)) := by sorry

instance [h : IsLevel K] : CompactSpace K := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.Defs.770265674._hygCtx._hyg.3", "inst._@.Lib.Adelic.Unitary.Defs.770265674._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Unitary.Defs.770265674._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.Defs.770265674._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.Defs.770265674._hygCtx._hyg.16", "K", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : MeasureSpace (Gf E n) where
  volume := haarMeasure ⟨⟨_, isCompact_stdLevel⟩, by simp [isOpen_stdLevel.interior_eq]⟩

instance : (volume (α := Gf E n)).IsHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Unitary.Defs.2607418590._hygCtx._hyg.3", "inst._@.Lib.Adelic.Unitary.Defs.2607418590._hygCtx._hyg.6", "n", "inst._@.Lib.Adelic.Unitary.Defs.2607418590._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.Defs.2607418590._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.Defs.2607418590._hygCtx._hyg.16"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma volume_stdLevel : volume (stdLevel E n : Set (Gf E n)) = 1 := by sorry

end

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

structure Space (n : Type*) [Fintype n] [DecidableEq n] (s : n → ℤˣ) where

  J : Matrix n n E

  x : GL n (𝔸 E)

  gram_point : x.1ᴴ * J.map toAdele * x.1 = stdForm E s

namespace Space

variable {E} (V : Space E n s)

def toRatCoords : G E s ≃* U (V.J.map toAdele) := G.toUnitary.trans (U.conj V.x V.gram_point)

def ratEmbed : U V.J →* G E s := V.toRatCoords.symm.toMonoidHom.comp (U.map toAdele (by simp) rfl)

def embFin : U V.J →* Gf E n := (MonoidHom.snd ..).comp V.ratEmbed

def Γ : Subgroup (G E s) := V.ratEmbed.range

abbrev Γf : Subgroup (Gf E n) := V.embFin.range

def vecAtPoint : (n → E) →ₛₗ[(toAdele : E →+* 𝔸 E)] n → 𝔸 E :=
  V.x⁻¹.1.mulVecLin ∘ₛₗ LinearMap.mk (σ := toAdele) ⟨fun y ↦ toAdele ∘ y, by simp⟩
    (by simp [funext_iff])

lemma vecAtPoint_apply (y : n → E) : V.vecAtPoint y = V.x⁻¹.val *ᵥ (toAdele ∘ y) := by sorry

def baseLattice : AddSubgroup (n → E) where
  carrier := {y : n → E | ∀ i : n, (V.vecAtPoint y i).2 ∈ Ô E}
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp
  neg_mem' := by simp

end Space

variable (n)

@[simps]
def stdSpace : Space E n 1 where
  J := 1
  x := 1
  gram_point := by simp [stdForm, ← Pi.one_def, Prod.mk_one_one]

def mass (l : ℕ) : ℝ := (classSum (stdSpace E (Fin l)).Γf (stdLevel E (Fin l)) 1 : ℝ)

variable {E n}

abbrev stdEmbFin : U (stdSpace E n).J →* Gf E n := (stdSpace E n).embFin

abbrev stdRatPoints : Subgroup (Gf E n) := (stdSpace E n).Γf

end Levels

end New

end SpaceDefs

namespace New

variable {E : Type*} [Field E] [NumberField E]

lemma exists_isUnit_sub_star [h : NumberField.IsCMField E] : ∃ z : E, IsUnit (z - star z) := by sorry

end New

end
