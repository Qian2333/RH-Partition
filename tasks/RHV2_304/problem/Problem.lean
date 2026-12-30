import Lib.Adelic.Adeles.LocalFactors

noncomputable section

section GaussSumSign

open Finset IsPrimitiveRoot

lemma New.eq_one_of_apply_apply_eq_neg {X : Type*} [AddCommGroup X] [Fintype X]
    (h_tors : ∀ x : X, -x = x → x = 0) {f : X → X} (h_sq : ∀ x : X, f (f x) = -x)
    {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x) (h_order : ∀ x : X, IsOfFinOrder (F x))
    (h_zero : F 0 = 1) (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD 4])
    {a b : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by sorry

end GaussSumSign

namespace New.stdLattice

section FiniteHeisenberg

open NumberField Matrix AddChar Circle WeilData

variable (E ι : Type*) [Field E] [CMType E] [WeilData E] [Fintype ι]

def _root_.New.stdLattice (E ι : Type*) [Field E] [NumberField E] :
    AddSubgroup (ι → 𝔸f E) := (intVectors (Ô E) ι).toAddSubgroup

def selfDualAddChar : AddChar (𝔸f E) ℂ :=
  coeHom.compAddChar ((ψf E).mulShift (algebraMap E (𝔸f E) j * α.1 * star α.1))

variable {E ι}

def traceOneAdele : 𝔸f E := (WeilData.traceOne : E)

def half {E : Type*} [Field E] [NumberField E] : 𝔸f E := (2⁻¹ : E)

lemma selfDualAddChar_apply (z : 𝔸f E) : selfDualAddChar E z = ψf E
  (algebraMap E (𝔸f E) j * α.val * star α.val * z) := by sorry

@[simp]
lemma norm_selfDualAddChar (z : 𝔸f E) : ‖selfDualAddChar E z‖ = 1 := by sorry

@[fun_prop]
lemma continuous_selfDualAddChar : Continuous (selfDualAddChar E) := by sorry

lemma selfDualAddChar_star (z : 𝔸f E) : selfDualAddChar E (star z) = selfDualAddChar E (-z) := by sorry

lemma forall_selfDualAddChar_mul_eq_one_iff (z : 𝔸f E) :
    (∀ u ∈ Ô E, selfDualAddChar E (z * u) = 1) ↔ z ∈ Ô E := by sorry

lemma traceOneAdele_mem : traceOneAdele ∈ Ô E := by sorry

@[simp]
lemma traceOneAdele_add_star : traceOneAdele + star traceOneAdele = (1 : 𝔸f E) := by sorry

omit [WeilData E] in
lemma two_mul_half : 2 * half = (1 : 𝔸f E) := by sorry

omit [WeilData E] in
lemma star_half : star (half : 𝔸f E) = half := by sorry

attribute [grind .] traceOneAdele_add_star two_mul_half star_half

lemma selfDualAddChar_eq_one_of_mem {o : 𝔸f E} (ho : o ∈ Ô E) : selfDualAddChar E o = 1 := by sorry

lemma selfDualAddChar_congr {a b o : 𝔸f E} (t : 𝔸f E) (ho : o ∈ Ô E)
    (h_eq : a = b + (t + star t) + o) :
    selfDualAddChar E a = selfDualAddChar E b := by sorry

def semichar (x : ι → 𝔸f E) : ℂ := selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x)

lemma semichar_eq_ψf (x : ι → 𝔸f E) :
    semichar x = ψf E (-(half * half * star ((α.val : 𝔸f E) • x) ⬝ᵥ ((α.val : 𝔸f E) • x))) := by sorry

lemma isOfFinOrder_semichar (x : ι → 𝔸f E) : IsOfFinOrder (semichar x) := by sorry

lemma semichar_eq_one_of_dotProduct_self_eq_zero {x : ι → 𝔸f E} (hx : star x ⬝ᵥ x = 0) :
    semichar x = 1 := by sorry

open scoped Classical in

def finVac (x : ι → 𝔸f E) : ℂ :=
  if x ∈ stdLattice E ι then selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x) else 0

lemma finVac_of_mem {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) : finVac x = semichar x := by sorry

lemma finVac_of_notMem {x : ι → 𝔸f E} (hx : x ∉ stdLattice E ι) : finVac x = 0 := by sorry

variable (E ι)

def finHeisenberg : Heisenberg (ι → 𝔸f E) where
  β x y := selfDualAddChar E (half * star y ⬝ᵥ x)
  add_left := by simp [mul_add, map_add_eq_mul]
  add_right := by simp [mul_add, map_add_eq_mul]
  self_eq_one x := by

    rw [selfDualAddChar_congr (b := 0) (traceOneAdele * half * star x ⬝ᵥ x) (zero_mem _),
      map_zero_eq_one]
    simp [half, ← star_dotProduct, ← add_mul]
  norm_eq_one x y := norm_selfDualAddChar (half * star y ⬝ᵥ x)
  cont := by fun_prop

end FiniteHeisenberg

section FiniteVacuum

open NumberField MeasureTheory Measure Matrix AddChar Heisenberg

section

variable {E ι : Type*} [Field E] [NumberField E]

open scoped Classical in
lemma isOpen_stdLattice [Fintype ι] : (stdLattice E ι).IsOpen := by sorry

end

variable {E ι : Type*} [Field E] [CMType E]

lemma mem_stdLattice {x : ι → 𝔸f E} : x ∈ stdLattice E ι ↔ ∀ i : ι, x i ∈ Ô E := by sorry

lemma isCompact_stdLattice : IsCompact (stdLattice E ι).carrier := by sorry

variable [Fintype ι]

variable (E) in

noncomputable def _root_.New.latticeMeasure (n : Type*) [Fintype n] : Measure (n → 𝔸f E) :=
  addHaarMeasure ⟨⟨stdLattice E n, isCompact_stdLattice⟩, by simp [isOpen_stdLattice.interior_eq]⟩
  deriving IsAddHaarMeasure

@[simp]
lemma _root_.New.latticeMeasure_stdLattice : latticeMeasure E ι (stdLattice E ι) = 1 := by sorry

@[simp]
lemma star_mulVec_dotProduct_mulVec [DecidableEq ι] (g : Gf E ι) (x y : ι → 𝔸f E) :
    star (g.val.val *ᵥ x) ⬝ᵥ g.val.val *ᵥ y = star x ⬝ᵥ y := by sorry

omit [Fintype ι] in
lemma smul_mem_stdLattice {x : ι → 𝔸f E} {r : 𝔸f E} (hr : r ∈ Ô E) (hx : x ∈ stdLattice E ι) :
    r • x ∈ stdLattice E ι := by sorry

lemma star_dotProduct_mem {y z : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) (hz : z ∈ stdLattice E ι) :
    star z ⬝ᵥ y ∈ Ô E := by sorry

variable [WeilData E]

lemma semichar_add (x y : ι → 𝔸f E) :
    semichar x * semichar y * (finHeisenberg E ι).β x y =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) * semichar (x + y) := by sorry

lemma finVac_add {y : ι → 𝔸f E} (x : ι → 𝔸f E) (hy : y ∈ stdLattice E ι) :
    finVac x * finVac y * (finHeisenberg E ι).β x y = finVac (x + y) := by sorry

lemma semichar_mul_self {y : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) :
    semichar y * semichar y = 1 := by sorry

lemma mem_stdLattice_iff_selfDualAddChar {x : ι → 𝔸f E} :
    x ∈ stdLattice E ι ↔ ∀ y ∈ stdLattice E ι, selfDualAddChar E (star y ⬝ᵥ x) = 1 := by sorry

open scoped Classical in

lemma _root_.New.integral_selfDualAddChar_stdLattice (x : ι → 𝔸f E) :
    ∫ y : ι → 𝔸f E in stdLattice E ι, selfDualAddChar E (star x ⬝ᵥ y) ∂latticeMeasure E ι =
      if x ∈ stdLattice E ι then 1 else 0 := by sorry

open scoped Classical in

instance isVacuum_finVac : (finHeisenberg E ι).IsVacuum (latticeMeasure E ι) finVac := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "ι", "inst._@.Lib.Weil.Construction.FiniteMultiplier.2653855478._hygCtx._hyg.4", "inst._@.Lib.Weil.Construction.FiniteMultiplier.2653855478._hygCtx._hyg.7", "inst._@.Lib.Weil.Construction.FiniteMultiplier.2653855478._hygCtx._hyg.10", "inst._@.Lib.Weil.Construction.FiniteMultiplier.2653855478._hygCtx._hyg.13"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end FiniteVacuum

end New.stdLattice

namespace New

section

variable {E ι κ B B' : Type*} [Ring B] [Ring B'] {S : Subring B} {g u : Bˣ}

def IsSaturating (S : Subring B) (g u : Bˣ) : Prop :=
  ↑u ∈ S ∧ g.val * u ∈ S ∧ ∃ l ∈ S, ∃ m ∈ S, ↑u⁻¹ = l + m * g

lemma IsSaturating.inv_mul_mem (h : IsSaturating S g u) {x : B} (hx : x ∈ S)
    (hgx : g.val * x ∈ S) : u⁻¹.val * x ∈ S := by sorry

lemma IsSaturating.map_of_le_comap (h : IsSaturating S g u) (f : B →+* B') {S' : Subring B'}
    (h_le : S ≤ Subring.comap f S') : IsSaturating S' (g.map f) (u.map f) := by sorry

lemma IsSaturating.inv (h : IsSaturating S g u) : IsSaturating S g⁻¹ (g * u) := by sorry

lemma IsSaturating.mul_of_mem (h : IsSaturating S g u) {k k' : Bˣ} (hk : k.val ∈ S)
    (hk_inv : k⁻¹.val ∈ S) (hk' : k'.val ∈ S) (hk'_inv : k'⁻¹.val ∈ S) :
    IsSaturating S (k * g * k') (k'⁻¹ * u) := by sorry

lemma IsSaturating.of_mem (hg : ↑g ∈ S) : IsSaturating S g 1 := by sorry

lemma IsSaturating.val_mem (h : IsSaturating S g u) : u.val ∈ S := by sorry

lemma IsSaturating.mul_val_mem (h : IsSaturating S g u) : g.val * u.val ∈ S := by sorry

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  IsSaturating

variable [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] [Fintype κ]
  (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E}

@[local simp]
lemma mem_subring_matrix_iff {x : Matrix ι ι B} : x ∈ S.matrix ↔ ∀ i j : ι, x i j ∈ S := by sorry

lemma ideleAbs_locFullIdele (w : FinPlace E) (x : (LocField w)ˣ) :
    ideleAbs (locFullIdele w x) = ‖x.val‖ := by sorry

lemma IsSaturating.map_evalAt (h : IsSaturating (Ô E).matrix b u) (w : FinPlace E) :
    IsSaturating (LocInt w).matrix (b.map (evalAt w)) (u.map (evalAt w)) := by sorry

lemma IsSaturating.v_det_eq {x y z : GL ι (LocField w)}
    (hy : IsSaturating (LocInt w).matrix x y) (hz : IsSaturating (LocInt w).matrix x z) :
    v y.val.det = v z.val.det := by sorry

lemma IsSaturating.mul_of_mem_intGL (h : IsSaturating (Ô E).matrix b u) (hk : k ∈ intGL ι (Ô E))
    (hk' : k' ∈ intGL ι (Ô E)) : IsSaturating (Ô E).matrix (k * b * k') (k'⁻¹ * u) := by sorry

lemma exists_eq_mul_diagGL_mul :
    ∃ k ∈ intGL ι (Ô E), ∃ k' ∈ intGL ι (Ô E), ∃ d : ι → (𝔸f E)ˣ, g = k * diagGL d * k' := by sorry

def denominatorIdele (x : (𝔸f E)ˣ) : (𝔸f E)ˣ where
  val := idem {w : FinPlace E | v (x.val w) ≤ 1} +
    idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x⁻¹.val
  inv := idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val
  val_inv := by grind [idem_compl, idem_mul_self, Units.inv_mul]
  inv_val := by grind [idem_compl, idem_mul_self, Units.inv_mul]

lemma coe_inv_denominatorIdele (x : (𝔸f E)ˣ) :
    (denominatorIdele x)⁻¹.val =
      idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val := by sorry

lemma v_denominatorIdele (x : (𝔸f E)ˣ) (w : FinPlace E) :
    v ((denominatorIdele x).val w) = (max 1 (v (x.val w)))⁻¹ := by sorry

lemma isSaturating_diagGL (d : ι → (𝔸f E)ˣ) :
    IsSaturating (Ô E).matrix (diagGL d) (diagGL fun i : ι ↦ denominatorIdele (d i)) := by sorry

lemma IsSaturating.v_det_eq_prod (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E))
    {d : ι → (𝔸f E)ˣ} (h : IsSaturating (Ô E).matrix (k * diagGL d * k') u) (w : FinPlace E) :
    v (u.val.det w) = ∏ i : ι, (max 1 (v ((d i).val w)))⁻¹ := by sorry

lemma IsSaturating.exists_isSaturating :
    ∃ u : (Matrix ι ι (𝔸f E))ˣ, IsSaturating (Ô E).matrix g u := by sorry

def saturatingElem : Subtype (IsSaturating (Ô E).matrix g) :=
  (nonempty_subtype.mpr (IsSaturating.exists_isSaturating g)).some

lemma IsSaturating.v_det_saturatingElem {b : GL ι (𝔸f E)} {w : FinPlace E} {y : GL ι (LocField w)}
    (h : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    v ((saturatingElem b).val.val.det w) = v y.val.det := by sorry

lemma v_det_saturatingElem_eq_one (hb : b.map (evalAt w) = 1) :
    v ((saturatingElem b).val.val.det w) = 1 := by sorry

end

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  IsSaturating

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

@[local simp]
def chiAdelic : (𝔸 E)ˣ →* ℂ where
  toFun x := υ.1 x * (↑√(ideleAbs x))⁻¹
  map_one' := by simp
  map_mul' := by simp [field]

def chiFin : (𝔸f E)ˣ →* ℂ := chiAdelic (E := E).comp finIdeleIncl

lemma chiFin_congr {x y : (𝔸f E)ˣ} (h_val : ∀ w : FinPlace E, v (x.val w) = v (y.val w)) :
    chiFin x = chiFin y := by sorry

def glMultiplier : ℂ := chiFin (GeneralLinearGroup.det (saturatingElem g).val)

lemma IsSaturating.glMultiplier_eq (h : IsSaturating (Ô E).matrix b u) :
    glMultiplier b = chiFin u.det := by sorry

lemma chiFin_det_eq_one_of_mem (hk : k ∈ intGL ι (Ô E)) : chiFin k.det = 1 := by sorry

lemma glMultiplier_mul_of_mem (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E)) :
    glMultiplier (k * g * k') = glMultiplier g := by sorry

theorem glMultiplier_mul_diagGL_mul (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E))
    (d : ι → (𝔸f E)ˣ) :
    glMultiplier (k * diagGL d * k') = ∏ i : ι, chiFin (denominatorIdele (d i)) := by sorry

lemma chiFin_denominatorIdele_inv (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele x⁻¹) = chiFin x * chiFin (denominatorIdele x) := by sorry

lemma chiFin_star (x : (𝔸f E)ˣ) : chiFin (star x) = conj (chiFin x) := by sorry

lemma chiFin_denominatorIdele_star (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele (star x)) = conj (chiFin (denominatorIdele x)) := by sorry

lemma glMultiplier_inv : glMultiplier g⁻¹ = chiFin g.det * glMultiplier g := by sorry

lemma glMultiplier_transposeGL : glMultiplier (transposeGL g) = glMultiplier g := by sorry

lemma IsSaturating.glMultiplier_transpose (h : IsSaturating (Ô E).matrix b u)
    (h_transpose : b'.val = bᵀ) : glMultiplier b' = chiFin u.det := by sorry

lemma glMultiplier_map_star (γ : GL ι (𝔸f E)) :
    glMultiplier (γ.map (starRingEnd (𝔸f E))) = conj (glMultiplier γ) := by sorry

lemma glMultiplier_star : glMultiplier (star b) = conj (glMultiplier b) := by sorry

lemma glMultiplier_mul_of_map_evalAt_eq_one
    (h_supp : ∀ x : FinPlace E, b.map (evalAt x) = 1 ∨ b'.map (evalAt x) = 1) :
    glMultiplier (b * b') = glMultiplier b * glMultiplier b' := by sorry

omit [WeilData E] in

lemma reindexGL_blockGL_mem_intGL [DecidableEq κ] {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ ι ⊕ κ) {x : GL ι (𝔸f E)} {y : GL κ (𝔸f E)} (hx : x ∈ intGL ι (Ô E))
    (hy : y ∈ intGL κ (Ô E)) : reindexGL e.symm (blockGL (x, y)) ∈ intGL n (Ô E) := by sorry

lemma glMultiplier_fromBlocks [DecidableEq κ] (g' : GL κ (𝔸f E)) {n : Type*} [Fintype n]
    [DecidableEq n] (e : n ≃ ι ⊕ κ) {G : GL n (𝔸f E)}
    (h_block : G.val = (fromBlocks g.val 0 0 g'.val).submatrix e e) :
    glMultiplier G = glMultiplier g * glMultiplier g' := by sorry

lemma glMultiplier_star_inv_mul :
    glMultiplier (star b⁻¹) * glMultiplier b = ‖glMultiplier b‖ ^ 2 * conj (chiFin b.det) := by sorry

lemma glMultiplier_eq_pow_of_local {y : (Matrix ι ι (LocField w))ˣ}
    (h_away : ∀ x : FinPlace E, x ≠ w → b.map (evalAt x) = 1)
    (h_sat : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    glMultiplier b = (υ.atUniformizer w * √w.q) ^ (-(v y.val.det).log).toNat := by sorry

omit [WeilData E] in

lemma IsSaturating.setOf_mulVec_mem_stdLattice (h : IsSaturating (Ô E).matrix g u) :
    {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      u⁻¹.val.mulVec ⁻¹' stdLattice E ι := by sorry

lemma latticeMeasure_inter_eq_glMultiplier :
    (latticeMeasure E ι).real {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      (‖glMultiplier g‖ ^ 2)⁻¹ := by sorry

lemma norm_glMultiplier_sq (γ : GL ι (𝔸f E)) :
    ‖glMultiplier γ‖ ^ 2 = ((stdLattice E ι).comap γ.val.mulVecLin).relIndex (stdLattice E ι) := by sorry

def finMultiplier (g : Gf E ι) : ℂ := glMultiplier g.val

lemma finMultiplier_inv (g : Gf E ι) : finMultiplier g⁻¹ = conj (finMultiplier g) := by sorry

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in

lemma IsSaturating.v_det_mul_v_det (γ : Gf E ι) {y : GL ι (𝔸f E)}
    (hy : IsSaturating (Ô E).matrix γ.val y) (w : FinPlace E) :
    v (γ.val.val.det w) * v (y.val.det w) = v (y.val.det (star w)) := by sorry

lemma finMultiplier_eq_one_of_mem {k : Gf E ι} (hk : k ∈ stdLevel E ι) : finMultiplier k = 1 := by sorry

lemma finMultiplier_ne_zero (g : Gf E ι) : finMultiplier g ≠ 0 := by sorry

lemma norm_finMultiplier_sq (g : Gf E ι) :
    ‖finMultiplier g‖ ^ 2 =
      ((stdLattice E ι).comap g.val.val.mulVecLin).relIndex (stdLattice E ι) := by sorry

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in
lemma Gf.finIdeleAbs_det (g : Gf E ι) : finIdeleAbs g.val.det = 1 := by sorry

lemma upsilon_mul_finMultiplier (g : Gf E ι) :
    υ.val (finIdeleIncl g.val.det) * finMultiplier g = conj (finMultiplier g) := by sorry

lemma finMultiplier_eq_of_supportedOn {S : Set (FinPlace E)} (hS : Set.IsConjDisjoint S)
    {g : Gf E ι} (hg : g ∈ Gf.supportedOn ι S) :
    let a : GL ι (𝔸f E) := cutGL (idem_mul_self S) g.val
    finMultiplier g = ‖glMultiplier a‖ ^ 2 * conj (chiFin a.det) := by sorry

end New

namespace New.stdLattice

end New.stdLattice

end
