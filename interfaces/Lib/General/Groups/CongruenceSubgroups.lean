import Lib.Base

noncomputable section

attribute [fun_prop] Continuous.mul_const

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

lemma Finite.int_weight_induction {ι : Type*} [Finite ι] (w : ι → ℤ) {P : ι → Prop}
    (h_step : ∀ a : ι, (∀ b : ι, w b < w a → P b) → P a) (a : ι) : P a := by sorry

section Reindex

variable {F : Sort*} {α β : Type*} [EquivLike F α β]

lemma New.forall_reindex_equiv (e : F) {p : β → Prop} : (∀ y : β, p y) ↔ ∀ x : α, p (e x) := by sorry

lemma New.exists_reindex_equiv (e : F) {p : β → Prop} : (∃ y : β, p y) ↔ ∃ x : α, p (e x) := by sorry

lemma New.sum_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M] (e : F)
    (f : β → M) : ∑ i : β, f i = ∑ i : α, f (e i) := by sorry

lemma New.prod_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [CommMonoid M] (e : F)
    (f : β → M) : ∏ i : β, f i = ∏ i : α, f (e i) := by sorry

lemma New.reindex_equiv (e : F) :
    (∀ {p : β → Prop}, (∀ y : β, p y) ↔ ∀ x : α, p (e x)) ∧
    (∀ {p : β → Prop}, (∃ y : β, p y) ↔ ∃ x : α, p (e x)) ∧
    ∀ [Fintype α] [Fintype β] {M : Type} (f : β → M),
      (∀ [AddCommMonoid M], ∑ i : β, f i = ∑ i : α, f (e i)) ∧
      ∀ [CommMonoid M], ∏ i : β, f i = ∏ i : α, f (e i) := by sorry

end Reindex

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

lemma IsCompact.preimage_val (hK : IsCompact K) (hs : IsClosed s := by infer_instance) :
    IsCompact (s ↓∩ K) := by sorry

lemma IsCompact.image_of_continuous (hs : IsCompact s) (f : X → Y)
    (hf : Continuous f := by fun_prop) :
    IsCompact (f '' s : Set Y) := by sorry

lemma IsOpen.preimage_of_continuous (hs : IsOpen s) (hf : Continuous f := by fun_prop) :
    IsOpen (f ⁻¹' s) := by sorry

lemma IsClosed.preimage_of_continuous (hs : IsClosed s) (hf : Continuous f := by fun_prop) :
    IsClosed (f ⁻¹' s) := by sorry

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

lemma IsCompact.integrableOn [T2Space X] (hK : IsCompact K) (f : X → E)
    (hf : Continuous f := by fun_prop) : IntegrableOn f K ν := by sorry

lemma HasCompactSupport.integrable (hc : HasCompactSupport f) (hf : Continuous f := by fun_prop) :
    Integrable f ν := by sorry

lemma New.DiscreteSeries.integrable_of_compactSpace [CompactSpace X]
    (hf : Continuous f := by fun_prop (disch := simp)) : Integrable f ν := by sorry

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [PolishSpace R]

instance : PolishSpace Rˣ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.Lib.General.Groups.CongruenceSubgroups.4282751135._hygCtx._hyg.48", "inst._@.Lib.General.Groups.CongruenceSubgroups.4282751135._hygCtx._hyg.51", "inst._@.Lib.General.Groups.CongruenceSubgroups.4282751135._hygCtx._hyg.54", "inst._@.Lib.General.Groups.CongruenceSubgroups.4282751135._hygCtx._hyg.57"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

deriving instance PolishSpace for Matrix m n R

variable [MeasurableSpace R] [BorelSpace R]

instance : MeasurableSpace (Matrix m n R) := .pi

instance : BorelSpace Rˣ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.48", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.51", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.54", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.57", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.60", "inst._@.Lib.General.Groups.CongruenceSubgroups.3825258282._hygCtx._hyg.63"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end

section

variable [Countable m] [Countable n] [TopologicalSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R]

deriving instance Countable, LocallyCompactSpace, BorelSpace for Matrix m n R

end

instance [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R) := .pi

def inclMatrix (R : Type*) [Zero R] [One R] (u : m → n) : Matrix n m R :=
  submatrix (1 : Matrix n n R) id u

def signMatrix (s : n → ℤˣ) : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ (s i : ℂ)

@[simp]
lemma signMatrix_one : signMatrix (n := n) 1 = 1 := by sorry

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

lemma mul_inclMatrix {l : Type*} (M : Matrix l n R) (u : m → n) :
    M * inclMatrix R u = M.submatrix id u := by sorry

omit [Fintype n] in
lemma one_map_ringHom (f : R →+* S) : (1 : Matrix n n R).map f = 1 := by sorry

lemma signMatrix_mul_self (ε : n → ℤˣ) : signMatrix ε * signMatrix ε = 1 := by sorry

def diagGL : (n → Rˣ) →* GL n R :=
  (Units.map (diagonalRingHom n R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

@[simp]
lemma coe_diagGL (t : n → Rˣ) : (diagGL t).val = Matrix.diagonal fun i : n ↦ ↑(t i) := by sorry

@[simps]
def transposeGL (g : GL n R) : GL n R where
  val := gᵀ
  inv := g⁻¹.1ᵀ
  val_inv := by simp [← transpose_mul]
  inv_val := by simp [← transpose_mul]

@[simps]
def transvectionGL {i j : n} (h : i ≠ j) (a : R) : GL n R where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := by simp [transvection_mul_transvection_same, h]
  inv_val := by simp [transvection_mul_transvection_same, h]

def intGL (n : Type*) [Fintype n] [DecidableEq n] (O : Subring R) : Subgroup (GL n R) :=
  (GeneralLinearGroup.map (n := n) O.subtype).range

lemma mem_intGL {g : GL n R} :
    g ∈ intGL n O ↔ (∀ i j : n, g i j ∈ O) ∧ ∀ i j : n, g⁻¹ i j ∈ O := by sorry

def intGL.toMatrix (k : intGL n O) : Matrix n n O :=
  of fun i j ↦ ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩

@[simp]
lemma intGL.toMatrix_apply (k : intGL n O) (i j : n) :
    toMatrix k i j = ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩ := by sorry

def intGL.map (f : O →+* S) : intGL n O →* GL n S :=
  (GeneralLinearGroup.map f).comp <| MonoidHom.toHomUnits
    { toFun := toMatrix
      map_one' := by aesop (add simp Matrix.one_apply)
      map_mul' := by aesop (add simp mul_apply) }

variable {f : O →+* S} {k : intGL n O}

@[simp]
lemma intGL.map_apply (i j : n) : map f k i j = f (toMatrix k i j) := by sorry

lemma intGL.map_eq_one :
    map f k = 1 ↔ ∀ i j : n, f (toMatrix k i j - toMatrix (1 : intGL n O) i j) = 0 := by sorry

@[simp]
lemma mem_span_singleton_iff_exists_mul {a x : R} : x ∈ O ∙ a ↔ ∃ y ∈ O, x = a * y := by sorry

def congruenceGL (M : Submodule O R) (e : m → n) : Subgroup (GL n R) :=
  Subgroup.ofDiv {g ∈ intGL n O | ∀ (i : m) (j : n), (g.1 - 1) (e i) j ∈ M} ⟨1, by simp⟩ <| by
    rintro g ⟨hg, hg_row⟩ k ⟨hk, hk_row⟩
    refine ⟨div_mem hg hk, fun i j ↦ ?_⟩

    have h_eq : (g * k⁻¹).1 - 1 = ((g.1 - 1) - (k.1 - 1)) * k⁻¹.1 := by simp [sub_mul]
    rw [h_eq, mul_apply]
    refine sum_mem fun l _ ↦ ?_
    rw [mul_comm]
    exact M.smul_mem ⟨k⁻¹.val l j, (mem_intGL.mp hk).right l j⟩ (sub_mem (hg_row i l) (hk_row i l))

end Matrices

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

lemma map_conjTranspose_mul_mul (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x))
    (z B : Matrix n n R) : (zᴴ * B * z).map f = (z.map f)ᴴ * B.map f * z.map f := by sorry

lemma gram_mul {c : Type*} [Fintype m] (X : Matrix n m R) (J : Matrix n n R) (Y : Matrix m c R) :
    (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y := by sorry

variable [DecidableEq n]

lemma gram_mul_of_gram_eq {J J' J'' : Matrix n n R} {x y : GL n R} (hx : x.valᴴ * J * x = J')
    (hy : y.valᴴ * J' * y = J'') : (x * y).valᴴ * J * (x * y).val = J'' := by sorry

lemma gram_inv_of_gram_eq {J J' : Matrix n n R} {x : GL n R} (hx : x.valᴴ * J * x = J') :
    x⁻¹.valᴴ * J' * x⁻¹ = J := by sorry

def U (J : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g : GL n R | g.1ᴴ * J * g.1 = J}
  mul_mem' := gram_mul_of_gram_eq
  one_mem' := by simp
  inv_mem' := gram_inv_of_gram_eq

abbrev USign (ε : n → ℤˣ) := U (signMatrix ε)

variable {J : Matrix n n R}

lemma mem_U {g : GL n R} : g ∈ U J ↔ g.valᴴ * J * g = J := by sorry

instance : CoeOut (U J) (Matrix n n R) := ⟨(·.val.val)⟩

namespace U

lemma form_mul_inv_eq (g : U J) : J * ((g⁻¹ : U J) : Matrix n n R) = (g : Matrix n n R)ᴴ * J := by sorry

lemma coe_inv (hJ : J * J = 1) (g : U J) :
    ((g⁻¹ : U J) : Matrix n n R) = J * (g : Matrix n n R)ᴴ * J := by sorry

lemma inv_val_eq_conjTranspose (g : U (1 : Matrix n n R)) :
    ((g⁻¹ : U (1 : Matrix n n R)) : Matrix n n R) = (g : Matrix n n R)ᴴ := by sorry

lemma gram_invariant (g : U J) {a b : Type*} (A : Matrix n a R) (B : Matrix n b R) :
    ((g : Matrix n n R) * A)ᴴ * J * ((g : Matrix n n R) * B) = Aᴴ * J * B := by sorry

lemma form_mulVec_mulVec (g : U J) (x y : n → R) :
    star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by sorry

@[simps! coe_val]
def of (hJ : IsUnit J) M (h : Mᴴ * J * M = J) : U J :=
  ⟨(isUnit_of_mul_isUnit_right (by rwa [h] : IsUnit (Mᴴ * J * M))).unit, h⟩

def map (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x) := by simp) {J : Matrix n n R}
    {J' : Matrix n n S} (h : J.map f = J' := by simp) : U J →* U J' :=
  ((GeneralLinearGroup.map f).comp (U J).subtype).codRestrict (U J') fun g ↦ by

    show ((g : Matrix n n R).map f)ᴴ * J' * (g : Matrix n n R).map f = J'
    rw [← h, ← map_conjTranspose_mul_mul f hf, mem_U.mp g.prop]

lemma mem_range_map {f : R →+* S} (hf_star : ∀ x : R, f (star x) = star (f x))
    (hf_inj : Injective f) {J : Matrix n n R} (hJ : IsUnit J) {J' : Matrix n n S}
    (hJ_map : J.map f = J') {g : U J'} {M : Matrix n n R}
    (hM_map : M.map f = (g : Matrix n n S)) :
    ∃ k : U J, (k : Matrix n n R) = M ∧ map f hf_star hJ_map k = g := by sorry

@[simps! apply_coe symm_apply_coe]
def conj (x : GL n R) {J} {J' : Matrix n n R} (h : x.1ᴴ * J * x = J') : U J' ≃* U J where
  toFun g := ⟨x * g * x⁻¹, gram_mul_of_gram_eq (gram_mul_of_gram_eq h g.2) (gram_inv_of_gram_eq h)⟩
  invFun g := ⟨x⁻¹ * g * x, gram_mul_of_gram_eq (gram_mul_of_gram_eq (gram_inv_of_gram_eq h) g.2) h⟩
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' g k := by simp [mul_assoc]

def det (hJ : IsUnit J.det) : U J →* unitary R :=
  MonoidHom.mk' (fun g ↦ ⟨(g : Matrix n n R).det, by

    have h_det : ((g : Matrix n n R)ᴴ * J * g).det = J.det := by rw [mem_U.mp g.prop]
    simpa [unitary, mul_comm, mul_assoc, hJ.mul_eq_left] using h_det⟩) (by simp)

lemma continuous_map {f : R →+* S} [TopologicalSpace R] [TopologicalSpace S]
    (hf_cont : Continuous f := by fun_prop) {hf_star : ∀ x : R, f (star x) = star (f x)}
    {J' : Matrix n n S} {hJ_map : J.map f = J'} :
    Continuous (map f hf_star hJ_map : U J → U J') := by sorry

end U

end Unitary

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

lemma isClosed_U (J : Matrix n n R) [T2Space R] : IsClosed (U J : Set (GL n R)) := by sorry

instance (J : Matrix n n R) [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "R", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.39", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.42", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.45", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.48", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.51", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.54", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.57", "J", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.64", "inst._@.Lib.General.Groups.CongruenceSubgroups.3899675304._hygCtx._hyg.67"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance (J : Matrix n n R) [PolishSpace R] : PolishSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "R", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.39", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.42", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.45", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.48", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.51", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.54", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.57", "J", "inst._@.Lib.General.Groups.CongruenceSubgroups.309594981._hygCtx._hyg.64"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {J : Matrix n n R} [T2Space R]

omit [IsTopologicalRing R] [ContinuousStar R] in

lemma isClosed_of_entries_eq_one {H : Subgroup (U J)} {p : n → n → Prop}
    (hH : ∀ {g : U J}, g ∈ H ↔ ∀ i j : n, p i j → (g : Matrix n n R) i j = (1 : Matrix n n R) i j) :
    IsClosed (H : Set (U J)) := by sorry

lemma U.isClosedEmbedding_coe (hJ : IsUnit J) :
    IsClosedEmbedding (fun g : U J ↦ (g : Matrix n n R)) := by sorry

lemma U_one_mem_unitaryGroup (g : U (1 : Matrix n n ℂ)) :
    (g : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by sorry

instance : CompactSpace (U (1 : Matrix n n ℂ)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.Groups.CongruenceSubgroups.4288485072._hygCtx._hyg.39", "inst._@.Lib.General.Groups.CongruenceSubgroups.4288485072._hygCtx._hyg.42"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : CompactSpace (U (signMatrix (n := n) 1)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.Groups.CongruenceSubgroups.1888764246._hygCtx._hyg.39", "inst._@.Lib.General.Groups.CongruenceSubgroups.1888764246._hygCtx._hyg.42"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance U.borelSpace {J : Matrix n n ℂ} : BorelSpace (U J) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.Groups.CongruenceSubgroups.2236865121._hygCtx._hyg.39", "inst._@.Lib.General.Groups.CongruenceSubgroups.2236865121._hygCtx._hyg.42", "J"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {A : Type*} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(volume (α := A)).IsAddHaarMeasure] [SigmaFinite (volume (α := A))] [MeasurableAdd A]

instance : SigmaFinite (volume (α := Matrix m n A)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["m", "n", "inst._@.Lib.General.Groups.CongruenceSubgroups.1708090097._hygCtx._hyg.42", "A", "inst._@.Lib.General.Groups.CongruenceSubgroups.1708090097._hygCtx._hyg.68", "inst._@.Lib.General.Groups.CongruenceSubgroups.1708090097._hygCtx._hyg.77", "inst._@.Lib.General.Groups.CongruenceSubgroups.1708090097._hygCtx._hyg.86"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance isAddHaarMeasure_pi : (volume (α := n → A)).IsAddHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.42", "A", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.71", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.74", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.77", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.80", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.86", "inst._@.Lib.General.Groups.CongruenceSubgroups.1644374123._hygCtx._hyg.92"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : (volume (α := Matrix m n A)).IsAddHaarMeasure := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["m", "n", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.42", "A", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.68", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.71", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.74", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.77", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.80", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.86", "inst._@.Lib.General.Groups.CongruenceSubgroups.3595307673._hygCtx._hyg.92"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Topology

end New

end
