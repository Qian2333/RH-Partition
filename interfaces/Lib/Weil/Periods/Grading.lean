import Lib.Adelic.Unitary.RationalPoints
import Lib.DiscreteSeries.Rigidity.KernelFixes

noncomputable section

section Grading

open Matrix

namespace New

variable {R X X' ι ι' : Type*} {s s' : ℕ} [CommRing R]
  {E : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  (e' : X' ⊕ Fin s' ≃ ι') (e : X ⊕ Fin s ≃ ι) {ε : ι → ℤˣ} {N : E} (V : Space E ι ε)

abbrev gradedBlocks (A : Matrix X' X R) (B : Matrix (Fin s') (Fin s) R) : Matrix ι' ι R :=
  (fromBlocks (α := R) A 0 0 B).submatrix e'.symm e.symm

def gradedGram (N : R) : Matrix ι ι R :=
  gradedBlocks e e 1 (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -N else 1) else 0)

def Space.ratCoordMatrix : G E ε →* Matrix ι ι (𝔸 E) where
  toFun g := V.toRatCoords g
  map_one' := by simp
  map_mul' := by simp

structure Grading (N : E) (X : Type _) [DecidableEq X] (s : ℕ) where

  indexEquiv : X ⊕ Fin s ≃ ι

  gram_eq : V.J = gradedGram indexEquiv N

  N_ne_zero_and_star_eq : N ≠ 0 ∧ star N = N

  genericConst : {genericConst : E // genericConst ≠ 0 ∧ star genericConst = genericConst}

namespace Grading

variable {V} (Y : Grading V N X s)

@[local simp]
def gradeOf (i : ι) : ℤ :=
  (Y.indexEquiv.symm i).elim (0 : X → ℤ) fun a : Fin s ↦ s - 1 - 2 * (a : ℕ)

omit [Fintype X] in
@[simp]
lemma gradeOf_inl (a : X) : Y.gradeOf (Y.indexEquiv (Sum.inl a)) = 0 := by sorry

omit [Fintype X] in

@[simp]
lemma gradeOf_inr (a : Fin s) : Y.gradeOf (Y.indexEquiv (Sum.inr a)) = s - 1 - 2 * a := by sorry

def unipotent : Subgroup (G E ε) :=
  (unitriangular (fun i ↦ -Y.gradeOf i) (𝔸 E)).comap V.ratCoordMatrix.toHomUnits

def inclX : G E (1 : X → ℤˣ) →* G E ε :=
  ((U.reindex Y.indexEquiv (by

        erw [Y.gram_eq, ← submatrix_map]
        aesop (add simp fromBlocks_map))).trans V.toRatCoords.symm).toMonoidHom.comp
    ((U.sum rfl).comp ((G.toUnitary (s := 1)).toMonoidHom.prod 1))

lemma ratCoordMatrix_inclX (h : G E 1) :
    V.ratCoordMatrix (Y.inclX h) = gradedBlocks Y.indexEquiv Y.indexEquiv h.adeleMatrix 1 := by sorry

def besselGroup : Subgroup (G E ε) :=
  Subgroup.comap V.ratCoordMatrix.toHomUnits <| agreeWithOneOn
    (fun i k : ι ↦ (Y.indexEquiv.symm k).isRight ∧ 0 ≤ Y.gradeOf k ∧ Y.gradeOf i ≤ Y.gradeOf k)
    (𝔸 E) <| by

      intro i k j ⟨hj_string, hj_nonneg, hij⟩
      obtain hkj | hjk := le_or_gt (Y.gradeOf k) (Y.gradeOf j)
      · exact .inr ⟨hj_string, hj_nonneg, hkj⟩
      · refine .inl ⟨?_, hj_nonneg.trans hjk.le, hij.trans hjk.le⟩

        have hk_pos : 0 < Y.gradeOf k := hj_nonneg.trans_lt hjk
        cases hk : Y.indexEquiv.symm k <;> simp_all

omit [Fintype X] in

lemma mem_besselGroup {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, (Y.indexEquiv.symm k).isRight → 0 ≤ Y.gradeOf k → Y.gradeOf i ≤ Y.gradeOf k →
        V.ratCoordMatrix g i k = (1 : Matrix ι ι (𝔸 E)) i k := by sorry

abbrev ratBessel : Subgroup (G E ε) := V.Γ ⊓ Y.besselGroup

end Grading

end New

end Grading

namespace New

open Matrix Space

variable {E : Type*} [Field E] [CMType E] {ι X : Type _} [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)
  {ι' : Type*} [Fintype ι']

def HasDegreeGe {R ι ι' : Type*} [Zero R] (w' : ι' → ℤ) (w : ι → ℤ) (d : ℤ)
    (x : Matrix ι' ι R) : Prop :=
  ∀ (b : ι') (a : ι), w' b < w a + d → x b a = 0

lemma HasDegreeGe.mul {R ι κ : Type*} [CommRing R] {w'' : κ → ℤ} {w' : ι' → ℤ} {w : ι → ℤ}
    {d d' : ℤ} {y : Matrix ι' ι R} {x : Matrix κ ι' R} (hx : HasDegreeGe w'' w' d x)
    (hy : HasDegreeGe w' w d' y) {e : ℤ} (he : e ≤ d + d') :
    HasDegreeGe w'' w e (x * y) := by sorry

@[fun_prop]
lemma Space.isEmbedding_ratCoordMatrix : Topology.IsEmbedding V.ratCoordMatrix := by sorry

lemma Space.mem_Gamma_iff_ratCoordMatrix {g : G E ε} :
    g ∈ V.Γ ↔ ∀ i k : ι, V.ratCoordMatrix g i k ∈ toAdele.range := by sorry

@[simp]
lemma ratCoordMatrix_stdSpace (g : G E (1 : X → ℤˣ)) :
    (stdSpace E X).ratCoordMatrix g = g.adeleMatrix := by sorry

namespace Grading

omit [Fintype X] in

@[simp]
lemma mem_unipotent {g : G E ε} :
    g ∈ Y.unipotent ↔ HasDegreeGe Y.gradeOf Y.gradeOf 1 (V.ratCoordMatrix g - 1) := by sorry

omit [Fintype X] in

lemma hasDegreeGe_two_of_odd {g : G E ε} (hs : Odd s) (hg : g ∈ Y.unipotent) :
    HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix g - 1) := by sorry

omit [Fintype X] in

@[local simp] lemma mem_besselGroup_iff_sub_one {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, (if (Y.indexEquiv.symm k).isRight then 0 else 1) ≤ Y.gradeOf k →
        Y.gradeOf i ≤ Y.gradeOf k → (V.ratCoordMatrix g - 1) i k = 0 := by sorry

lemma inclX_mem_besselGroup (a : G E 1) : Y.inclX a ∈ Y.besselGroup := by sorry

omit [Fintype X] in

lemma unipotent_le_besselGroup : Y.unipotent ≤ Y.besselGroup := by sorry

instance isClosed_besselGroup : IsClosed (Y.besselGroup : Set (G E ε)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.Periods.Grading.4078790050._hygCtx._hyg.3", "inst._@.Lib.Weil.Periods.Grading.4078790050._hygCtx._hyg.6", "ι", "X", "inst._@.Lib.Weil.Periods.Grading.4078790050._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.Grading.4078790050._hygCtx._hyg.14", "inst._@.Lib.Weil.Periods.Grading.4078790050._hygCtx._hyg.20", "s", "ε", "N", "V", "Y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[fun_prop]
lemma continuous_inclX : Continuous Y.inclX := by sorry

lemma inclX_mem_ratBessel {a : G E (1 : X → ℤˣ)} (ha : a ∈ (stdSpace E X).Γ) :
    Y.inclX a ∈ Y.ratBessel := by sorry

end Grading

end New

namespace New.Grading

variable {E ι ι' X X' : Type} [DecidableEq X] [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {s s' : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E}
  {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s')
  (d : ι' → ℤ)

def stringReversal (i : ι) : ι := Y.indexEquiv ((Y.indexEquiv.symm i).map id Fin.rev)

def stringMap : Matrix ι' ι (𝔸 E) :=

  (gradedBlocks Y'.indexEquiv Y.indexEquiv 0 <| Matrix.of fun (b : Fin s') (a : Fin s) ↦
    if (b : ℕ) = a then
      (if Odd s ↔ 2 * a + 1 < s then 1 else ↑Y.genericConst) * (if 2 * a + 1 = s then -N else 1)
    else 0).map toAdele

abbrev AgreesWithStringMap (w : Matrix ι' ι (𝔸 E)) : Prop :=
  ∀ (b : ι') (a : ι), 0 < Y.gradeOf a → Y'.gradeOf b < Y.gradeOf a → w b a = Y.stringMap Y' b a

abbrev mapDegree (r : ι' × ι) : ℤ := d r.1 - Y.gradeOf r.2

def nonnegMaps : AddSubgroup (ratMatrices E ι' ι) where
  carrier := {w : ratMatrices E ι' ι | HasDegreeGe d Y.gradeOf 0 (w : Matrix ι' ι (𝔸 E))}
  add_mem' := by simp_all [HasDegreeGe]
  zero_mem' := by simp [HasDegreeGe]
  neg_mem' := by simp_all [HasDegreeGe]

def shift : Matrix ι ι (𝔸 E) :=

  (gradedBlocks Y.indexEquiv Y.indexEquiv 0 <| Matrix.of fun a b : Fin s ↦
    if (a : ℕ) = b + 1 then
      Y.genericConst * (if 2 * b + 1 = s then -N else if 2 * a = s then -N * Y.genericConst else 1)
    else 0).map toAdele

end New.Grading

namespace New

open Matrix Fintype Space

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {ε : ι → ℤˣ}
  {ε' : ι' → ℤˣ} {N : E} (V : Space E ι ε) (V' : Space E ι' ε')

noncomputable def Space.formAdjoint (y : Matrix ι' ι (𝔸 E)) : Matrix ι ι' (𝔸 E) :=
  V.J⁻¹.map toAdele * yᴴ * V'.J.map toAdele

lemma Space.formAdjoint_formAdjoint (x : Matrix ι' ι (𝔸 E)) :
    V'.formAdjoint V (V.formAdjoint V' x) = x := by sorry

lemma Space.formAdjoint_ratCoordMatrix_mul (g : G E ε) (y : Matrix ι ι' (𝔸 E)) :
    V'.formAdjoint V (V.ratCoordMatrix g * y) = V'.formAdjoint V y * V.ratCoordMatrix g⁻¹ := by sorry

variable {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s')

namespace Grading

omit [Fintype X] in
@[simp]
lemma gradeOf_stringReversal : ∀ i : ι, Y.gradeOf (Y.stringReversal i) = -Y.gradeOf i := by sorry

lemma map_gradedGram_mul_apply {R κ : Type} {M : E} [CommRing R] (f : E →+* R) (A : Matrix ι κ R) :
    ∀ (i : ι) (p : κ), ((gradedGram Y.indexEquiv M).map f * A) i p =
      f (gradedGram Y.indexEquiv M i (Y.stringReversal i)) * A (Y.stringReversal i) p := by sorry

lemma vecMul_J_apply (y : ι → 𝔸 E) :
    ∀ a : ι, (y ᵥ* V.J.map toAdele) a =
      y (Y.stringReversal a) * gradedGram Y.indexEquiv N (Y.stringReversal a) a := by sorry

@[simp]
lemma J_inv_eq_gradedGram : V.J⁻¹ = gradedGram Y.indexEquiv N⁻¹ := by sorry

lemma formAdjoint_apply (y : Matrix ι' ι (𝔸 E)) (a : ι) (b : ι') :
    V.formAdjoint V' y a b =
      gradedGram Y.indexEquiv N⁻¹ a (Y.stringReversal a) *
        star (y (Y'.stringReversal b) (Y.stringReversal a)) *
        gradedGram Y'.indexEquiv N (Y'.stringReversal b) b := by sorry

lemma mem_besselGroup_iff {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, Y.gradeOf i ≤ Y.gradeOf k →
        (Y.indexEquiv.symm i).isRight ∨ (Y.indexEquiv.symm k).isRight →
        V.ratCoordMatrix g i k = (1 : Matrix ι ι (𝔸 E)) i k := by sorry

lemma hasDegreeGe_zero_of_mem_besselGroup {g : G E ε} (hg : g ∈ Y.besselGroup) :
    HasDegreeGe Y.gradeOf Y.gradeOf 0 (V.ratCoordMatrix g) := by sorry

omit [Fintype X] in

lemma submatrix_inl_map_J :
    (V.J.map toAdele).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      stdForm E (1 : X → ℤˣ) := by sorry

lemma submatrix_inl_ratCoordMatrix_unitary {g : G E ε} (hg : g ∈ Y.besselGroup) :
    ((V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl))ᴴ *
        stdForm E (1 : X → ℤˣ) *
        (V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      stdForm E (1 : X → ℤˣ) := by sorry

lemma submatrix_inl_ratCoordMatrix_mul {g h : G E ε} (hg : g ∈ Y.besselGroup)
    (hh : h ∈ Y.besselGroup) :
    (V.ratCoordMatrix (g * h)).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      (V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) *
        (V.ratCoordMatrix h).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) := by sorry

def besselProj : Y.besselGroup →* G E (1 : X → ℤˣ) :=
  .mk'
    (fun r : Y.besselGroup ↦ G.toUnitary.symm <| U.of (by simp)
      ((V.ratCoordMatrix r).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl))
      (Y.submatrix_inl_ratCoordMatrix_unitary r.property))
    fun a b ↦ (stdSpace E X).isEmbedding_ratCoordMatrix.injective <| by
      simpa [G.adeleMatrix] using Y.submatrix_inl_ratCoordMatrix_mul a.property b.property

lemma adeleMatrix_besselProj (r : Y.besselGroup) :
    (Y.besselProj r).adeleMatrix =
      (V.ratCoordMatrix r).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) := by sorry

@[fun_prop]
lemma continuous_besselProj : Continuous Y.besselProj := by sorry

lemma besselProj_inclX (a : G E (1 : X → ℤˣ)) :
    Y.besselProj ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a := by sorry

lemma mem_unipotent_iff_besselProj_eq_one (r : Y.besselGroup) :
    (r : G E ε) ∈ Y.unipotent ↔ Y.besselProj r = 1 := by sorry

lemma mul_inv_inclX_besselProj_mem_unipotent (r : Y.besselGroup) :
    (r : G E ε) * (Y.inclX (Y.besselProj r))⁻¹ ∈ Y.unipotent := by sorry

lemma besselProj_mem_Gamma {r : Y.besselGroup} (hr : (r : G E ε) ∈ V.Γ) :
    Y.besselProj r ∈ (stdSpace E X).Γ := by sorry

lemma exists_besselGroup_proj :
    ∃ p : Y.besselGroup →* G E (1 : X → ℤˣ), Continuous p ∧
      (∀ r : Y.besselGroup, (r : G E ε) * (Y.inclX (p r))⁻¹ ∈ Y.unipotent) ∧
      (∀ a : G E (1 : X → ℤˣ), p ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a) ∧
      (∀ r : Y.besselGroup, (r : G E ε) ∈ Y.unipotent ↔ p r = 1) ∧
      ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → p r ∈ (stdSpace E X).Γ := by sorry

lemma exists_unipotent_mul_inclX {g : G E ε} (hg : g ∈ Y.besselGroup) :
    ∃ n ∈ Y.unipotent, ∃ a : G E (1 : X → ℤˣ), g = n * Y.inclX a := by sorry

end Grading

end New

section FiniteBesselGroup

open Matrix RingHom New Space

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

namespace New.Space

def ratCoordMatrixFin (g : Gf E ι) : Matrix ι ι (𝔸f E) := V.xFin.val * g * V.xFin⁻¹

lemma ratCoordMatrix_eq (g : G E ε) : V.ratCoordMatrix g = V.x * g.adeleMatrix * V.x⁻¹ := by sorry

lemma ratCoordMatrixFin_snd (g : G E ε) :
    V.ratCoordMatrixFin g.2 =
      (V.ratCoordMatrix g).map (snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) := by sorry

lemma ratCoordMatrix_inr (g : Gf E ι) (a b : ι) :
    V.ratCoordMatrix (1, g) a b =
      ((1 : Matrix ι ι (NumberField.InfinitePlace E → ℂ)) a b, V.ratCoordMatrixFin g a b) := by sorry

lemma gram_xFin : V.xFin.valᴴ * V.J.map ((↑) : E → 𝔸f E) * V.xFin.val = 1 := by sorry

end Space

namespace Grading

def besselFin : Subgroup (Gf E ι) := Y.besselGroup.comap (MonoidHom.inr (GInf E ε) (Gf E ι))

def inclXFin : Gf E X →* Gf E ι :=
  (MonoidHom.snd (GInf E ε) (Gf E ι)).comp (Y.inclX.comp (MonoidHom.inr (GInf E 1) (Gf E X)))

lemma ratCoordMatrixFin_inclXFin (h : Gf E X) :
    V.ratCoordMatrixFin (Y.inclXFin h) = gradedBlocks Y.indexEquiv Y.indexEquiv h 1 := by sorry

lemma inclX_inr (h : Gf E X) : Y.inclX (1, h) = (1, Y.inclXFin h) := by sorry

omit [Fintype X] in
lemma snd_mem_besselFin {g : G E ε} (hg : g ∈ Y.besselGroup) : g.2 ∈ Y.besselFin := by sorry

instance : IsClosed (Y.besselFin : Set (Gf E ι)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "X", "ι", "inst._@.Lib.Weil.Periods.Grading.4093313765._hygCtx._hyg.5", "inst._@.Lib.Weil.Periods.Grading.4093313765._hygCtx._hyg.8", "inst._@.Lib.Weil.Periods.Grading.4093313765._hygCtx._hyg.11", "inst._@.Lib.Weil.Periods.Grading.4093313765._hygCtx._hyg.14", "inst._@.Lib.Weil.Periods.Grading.4093313765._hygCtx._hyg.20", "ε", "s", "N", "V", "Y"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Grading

end New

end FiniteBesselGroup

namespace New

open DiscreteSeries Matrix MeasureTheory

variable {n : Type _} [Fintype n] [DecidableEq n]

class DiscreteSeries.SignFrame (J : outParam (Matrix n n ℂ)) (ε : outParam (n → ℤˣ)) where

  matrix : GL n ℂ

  gram_eq : matrix.1ᴴ * J * matrix.1 = signMatrix ε

variable {ε : n → ℤˣ} {A : ℕ} {J : Matrix n n ℂ}
  {l : HCParam (n := n) ε} [p : SignFrame J ε] [IsHermitianInvolution J]

def DiscreteSeries.frameEquiv : U J ≃ₜ* USign ε :=
  ContinuousMulEquiv.mk (U.conj p.matrix p.gram_eq).symm

def HCParam.dsCoeffInFrame (l : HCParam ε) (g : U J) : ℂ := l.dsCoeff (frameEquiv g)

omit [IsHermitianInvolution J] in
@[fun_prop]
theorem continuous_dsCoeffInFrame : Continuous l.dsCoeffInFrame := by sorry

lemma DiscreteSeries.measurePreserving_frameEquiv : MeasurePreserving (frameEquiv (p := p)) := by sorry

theorem DiscreteSeries.integral_comp_frameEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : USign ε → E) : ∫ g : U J, f (frameEquiv g) = ∫ g : USign ε, f g := by sorry

theorem isIdempotentKernel_dsCoeffInFrame [Nonempty n] (hl_gap : l.HasLargeGap A) :
    IsIdempotentKernel fun g : U J ↦ l.formalDegree * l.dsCoeffInFrame g := by sorry

end New

namespace New.Grading

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) {Y' : Grading V' N X' (s - 1)}

omit [Fintype X] [Fintype X'] in

lemma hasDegreeGe_neg_one_stringMap : HasDegreeGe Y'.gradeOf Y.gradeOf (-1) (Y.stringMap Y') := by sorry

lemma hasDegreeGe_zero_mul_stringMap_mul_sub {g : G E ε} {δ : G E ε'}
    (hg : g ∈ Y.besselGroup) (hδ : δ ∈ Y'.besselGroup) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0
      (V'.ratCoordMatrix δ * (Y.stringMap Y' * V.ratCoordMatrix g) - Y.stringMap Y') := by sorry

lemma formAdjoint_stringMap :
    V.formAdjoint V' (Y.stringMap Y') =
      (gradedBlocks Y.indexEquiv Y'.indexEquiv 0
        (Matrix.of fun (a : Fin s) (b : Fin (s - 1)) ↦
          if a.val = b + 1 then
            (if Odd s ↔ s < 2 * a + 1 then 1 else (Y.genericConst : E)) *
              (if 2 * a = s then -N else 1)
          else 0)).map toAdele := by sorry

lemma formAdjoint_stringMap_mul_stringMap_eq_shift :
    V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y' = Y.shift := by sorry

lemma stringMap_mul_formAdjoint_stringMap_eq_shift (hc : Y'.genericConst = Y.genericConst) :
    Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') = Y'.shift := by sorry

lemma formAdjoint_stringMap_mul_stringMap :
    V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y' = Y.shift ∧
    (Y'.genericConst = Y.genericConst → Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') =
      Y'.shift) := by sorry

end New.Grading

end
