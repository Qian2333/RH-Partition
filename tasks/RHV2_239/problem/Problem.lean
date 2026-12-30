import Lib.DiscreteSeries.Bruhat.FloorMeasures
import Lib.DiscreteSeries.Haar.CayleyChart

noncomputable section

namespace New

variable {A : Type _} [CommRing A] [StarRing A] {𝔰 : Shape} {N : A}

open Matrix Floors FloorGroups

@[local simp, simps! -isSimp apply_coe_val]
noncomputable def toBesselH (𝔰 : Shape) (N : A) : U (1 : Matrix 𝔰.κ 𝔰.κ A) →* (𝔰.middleGram N).G :=
  ((Units.map
        { toFun m := fromBlocks 1 0 0 ((m.fromBlocks 0 0 1).fromBlocks 0 0 1)
          map_one' := by simp
          map_mul' := by simp [fromBlocks_multiply] }).comp
      (U 1).subtype).codRestrict (𝔰.middleGram N).G

    (by simp [↓mem_U, middleGram, fromBlocks_conjTranspose, splitGram, fromBlocks_multiply,
      fromBlocks_mul_fromRows, fromCols_mul_fromBlocks])

@[simp]
lemma toBesselH_mem (u : U (1 : Matrix 𝔰.κ 𝔰.κ A)) : toBesselH 𝔰 N u ∈ besselH := by sorry

lemma exists_eq_toBesselH {h : (𝔰.middleGram N).G} (hh : h ∈ besselH) (hN : IsUnit N) :
    ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ A), h = toBesselH 𝔰 N u := by sorry

lemma exists_besselU_mul_toBesselH [TraceOne A] [IsHermitianUnit (𝔰.middleGram N).splitGram]
    {s : (𝔰.middleGram N).G} (hs : s ∈ besselS) (hN : IsUnit N) :
    ∃ u ∈ besselU, ∃ g : U (1 : Matrix 𝔰.κ 𝔰.κ A), s = u * toBesselH 𝔰 N g := by sorry

lemma exists_mem_besselU_frameMatrix_eq_one_add_row {A : Type} [CommRing A] [StarRing A]
    [TraceOne A] {N : A} [IsHermitianUnit (𝔰.middleGram N).splitGram] (hN : IsUnit N) (a : Fin 𝔰.ϱ)
    (r : Fin (𝔰.ϱ + 1) → A) (hr_zero : ∀ c : Fin (𝔰.ϱ + 1), c ≤ a.castSucc → r c = 0) :
    ∃ u ∈ (𝔰.middleGram N).besselU,
      frameMatrix u = 1 + vecMulVec (Pi.single a.castSucc 1) r := by sorry

lemma exists_mem_besselU_frameMatrix_eq {A : Type} [CommRing A] [StarRing A] [TraceOne A]
    {N : A} [IsHermitianUnit (𝔰.middleGram N).splitGram] (hN : IsUnit N)
    {M : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A}
    (hM_unitri : ∀ a b : Fin (𝔰.ϱ + 1), b ≤ a →
      M a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b) :
    ∃ u ∈ (𝔰.middleGram N).besselU, frameMatrix u = M := by sorry

end New

section RealFrame

open Matrix

namespace New.Shape

variable (𝔰 : Shape)

abbrev G₁ : Subgroup (GL 𝔰.BesselIndex ℂ) := (𝔰.middleGram (1 : ℂ)).G

abbrev FrameMatrix : Type := Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ

abbrev J₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram

abbrev frameCols : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ := inclMatrix ℂ 𝔰.besselFrame

abbrev dualFrameCols : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (Fin (𝔰.ϱ + 1)) ℂ :=
  inclMatrix ℂ (Fin.snoc eStar (𝔰.indexX₀ 𝔰.k₀))

abbrev isotropicCols : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex)

abbrev definiteCols : Matrix 𝔰.BesselIndex 𝔰.κ ℂ := inclMatrix ℂ 𝔰.indexX₀

abbrev dualCols : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (Fin 𝔰.ϱ) ℂ :=
  inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex)

abbrev zCol : Matrix 𝔰.BesselIndex Unit ℂ := inclMatrix ℂ fun _ : Unit ↦ 𝔰.z

abbrev UnipotentParams : Type := Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ

end Shape

variable {j : ℕ} {𝔰 : Shape}

def frameVector (y : 𝔰.G₁) (a : Fin (𝔰.ϱ + 1)) : EuclideanSpace ℂ 𝔰.BesselIndex :=
  WithLp.toLp 2 fun i : 𝔰.BesselIndex ↦ y⁻¹.1 i (𝔰.besselFrame a)

abbrev realFrameGram (y : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ :=
  (𝔰.middleGram 1).frameGram y.val.val

namespace RealPlace

@[simps apply_fst apply_snd]
def freeEntries (p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ →L[ℝ] (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) where
  toFun M := (fun x : Subtype p ↦ M (Sum.inl x.val.1) x.val.2,
    fun a : Fin 𝔰.ϱ ↦ (M (Sum.inl a) (eStar a)).im)
  map_add' := by simp [funext_iff]
  map_smul' := by simp [funext_iff]

@[simp]
def IsFreeEntry₀ (x : Fin 𝔰.ϱ × 𝔰.BesselIndex) : Prop :=
  (∃ i : 𝔰.κ, x.2 = 𝔰.indexX₀ i) ∨ ∃ b > x.1, x.2 = eStar b

def IsFreeEntry : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop
  | (a, Sum.inl b) | (a, eStar b) => a < b
  | (_, Sum.inr (Sum.inl _)) => True

attribute [simp] IsFreeEntry.eq_1 IsFreeEntry.eq_2 IsFreeEntry.eq_3

def actOnCols {m : Type*} [Fintype m] (C : Matrix 𝔰.BesselIndex m ℂ) (h : Matrix m m ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 - C * Cᴴ + C * h * Cᴴ

abbrev UpperEntries (j : ℕ) : Type := {p : Fin j × Fin j // p.1 < p.2} → ℂ

def unitriangularMatrix (x : UpperEntries j) : Matrix (Fin j) (Fin j) ℂ :=
  of fun a b : Fin j ↦ if h : a < b then x ⟨(a, b), h⟩ else if a = b then 1 else 0

@[fun_prop]
lemma continuous_unitriangularMatrix :
    Continuous (unitriangularMatrix : UpperEntries j → Matrix (Fin j) (Fin j) ℂ) := by sorry

instance isHermitianInvolution_J₁ : IsHermitianInvolution 𝔰.J₁ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Floors.IsHermitianUnit 𝔰.J₁ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["𝔰"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end RealPlace

end New

end RealFrame

section UnipotentCoords

namespace New.RealPlace

open Matrix CStarRing Norms.L2Operator Floors MeasureTheory Fin FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

theorem inclMatrix_gram_eq_zero (h_ne : ∀ (i : l) (j : m), e' i ≠ e j) :
    (inclMatrix ℂ e')ᴴ * inclMatrix ℂ e = 0 := by sorry

lemma inclMatrix_gram_eq_one [DecidableEq m] (h_inj : ∀ i j : m, e i = e j → i = j) :
    (inclMatrix ℂ e)ᴴ * inclMatrix ℂ e = 1 := by sorry

variable [Fintype m]

omit [DecidableEq n] in

theorem mul_mul_eq_of_mul_eq {A : Matrix l n ℂ} {B : Matrix n m ℂ} {C : Matrix l m ℂ}
    (h_mul : A * B = C) : A * (B * M) = C * M := by sorry

lemma inclMatrix_gram_mul_eq_zero (h_ne : ∀ (i : l) (j : m), e' i ≠ e j) :
    (inclMatrix ℂ e')ᴴ * (inclMatrix ℂ e * M) = 0 := by sorry

theorem inclMatrix_gram_mul_eq_self (h_inj : ∀ i j : m, e i = e j → i = j) :
    (inclMatrix ℂ e)ᴴ * (inclMatrix ℂ e * M) = M := by sorry

theorem norm_inclMatrix_le_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {e : n → m} (h_inj : e.Injective) : ‖inclMatrix ℂ e‖ ≤ 1 := by sorry

theorem J₁_eq :
    𝔰.J₁ = 𝔰.isotropicCols * 𝔰.dualColsᴴ + 𝔰.dualCols * 𝔰.isotropicColsᴴ +
        𝔰.definiteCols * 𝔰.definiteColsᴴ - 𝔰.zCol * 𝔰.zColᴴ := by sorry

def unipotentOf (q : 𝔰.UnipotentParams) : 𝔰.G₁ :=
  U.of IsHermitianUnit.isUnit
      (1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ - 𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ +
        𝔰.isotropicCols * (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) * 𝔰.dualColsᴴ) <| by

    simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, J₁_eq, Matrix.mul_add,
      Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero]
    module

abbrev embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (𝔰.middleGram (1 : ℂ)).G := (toBesselH 𝔰 1 h : 𝔰.G₁)

lemma norm_embedH_mul {u : 𝔰.G₁} (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ‖(embedH h * u).val.val‖ = ‖u.val.val‖ := by sorry

def liftUnitriangular (x : UpperEntries 𝔰.n) : 𝔰.G₁ :=

  let v : Matrix (Fin 𝔰.ϱ) Unit ℂ := (unitriangularMatrix x).submatrix castSucc fun _ : Unit ↦ 𝔰.top
  let a : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := (unitriangularMatrix x).submatrix castSucc castSucc
  U.of IsHermitianUnit.isUnit
      (𝔰.definiteCols * 𝔰.definiteColsᴴ + 𝔰.zCol * 𝔰.zColᴴ +
        𝔰.isotropicCols * (a * 𝔰.isotropicColsᴴ + v * 𝔰.zColᴴ) +
        (𝔰.dualCols + 𝔰.zCol * vᴴ + (2⁻¹ : ℂ) • (𝔰.isotropicCols * v * vᴴ)) * a.adjugateᴴ *
          𝔰.dualColsᴴ) <| by

    have a_det : a.det = 1 := det_eq_one_of_unitriangular (lev := id) <| by
      simp [a, unitriangularMatrix, Matrix.one_apply]
      lia

    simp [a_det, adjugate_conjTranspose, mul_mul_eq_of_mul_eq (mul_adjugate _),
      mul_mul_eq_of_mul_eq (adjugate_mul _), Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul,
      J₁_eq, Matrix.mul_sub, inclMatrix_gram_mul_eq_zero, inclMatrix_gram_mul_eq_self,
      Matrix.sub_mul]
    module

attribute [simps (attr := local simp) (rhsMd := .default) -isSimp coe_val, irreducible] unipotentOf
  liftUnitriangular

theorem coe_embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val = actOnCols 𝔰.definiteCols h.val.val := by sorry

lemma unipotentOf_mem_besselU0 (q : 𝔰.UnipotentParams) : unipotentOf q ∈ besselU0 := by sorry

lemma mul_embedH_mem_besselFixer {u : 𝔰.G₁} (hu : u ∈ besselU0)
    (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : u * embedH h ∈ besselFixer := by sorry

@[simp]
theorem frameMatrix_liftUnitriangular (x : UpperEntries 𝔰.n) :
    frameMatrix (liftUnitriangular x) = unitriangularMatrix x := by sorry

theorem liftUnitriangular_mem_besselU (x : UpperEntries 𝔰.n) : liftUnitriangular x ∈ besselU := by sorry

theorem exists_mul_unipotentOf_dualCols_eq {s : 𝔰.G₁} {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ}
    (h_dual : (s.val.val * 𝔰.frameCols)ᴴ * 𝔰.J₁ * B = inclMatrix ℂ castSucc)
    (h_isotropic : Bᴴ * 𝔰.J₁ * B = 0) :
    ∃ q : 𝔰.UnipotentParams, (s * unipotentOf q).val.val * 𝔰.dualCols = B := by sorry

theorem exists_embedH_eq_of_fix_frameCols {s : 𝔰.G₁}
    (h_fix : s.val.val * 𝔰.frameCols = 𝔰.frameCols) :
    ∃ (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)), s * unipotentOf q = embedH h := by sorry

lemma embedH_eq_one_of_mem_besselU0 {h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)}
    (h_mem : embedH h ∈ besselU0) : embedH h = 1 := by sorry

theorem mem_besselU0_iff_unipotentOf {u : 𝔰.G₁} :
    u ∈ besselU0 ↔ ∃ q : 𝔰.UnipotentParams, u = unipotentOf q := by sorry

def _root_.New.Shape.besselHaar₀ : Measure (besselU0 (T := 𝔰.middleGram (1 : ℂ))) :=
  volume.map (β := besselU0) fun q : 𝔰.UnipotentParams ↦ ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩

def _root_.New.Shape.besselHaar : Measure (besselU (T := 𝔰.middleGram (1 : ℂ))) :=
  (volume.prod 𝔰.besselHaar₀).map (β := besselU) fun q ↦
    ⟨q.2.1 * liftUnitriangular q.1, mul_mem q.2.2.1 (liftUnitriangular_mem_besselU q.1)⟩

abbrev _root_.New.besselQuotMeasure : Measure 𝔰.G₁ := orbitMeasure 𝔰.besselHaar volume

end New.RealPlace

end UnipotentCoords

namespace New

open Matrix MeasureTheory

noncomputable def convolve {G E : Type*} [Group G] [MeasureSpace G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : G → E) (x : G → ℂ) (y : G) : E :=
  ∫ a : G, x a⁻¹ • F (y * a)

variable {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
  (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)

structure IsBesselFunction (F : 𝔰.G₁ → EuclideanSpace ℂ I) extends IsBoundedMeasurable F where

  map_unipotent_mul : ∀ n ∈ besselU, ∀ y : 𝔰.G₁, F (n * y) = wave (simpleRootSum n) • F y

  map_unitary_mul (h : U 1) (y : 𝔰.G₁) : F (RealPlace.embedH h * y) = toEuclideanCLM (𝕜 := ℂ)
    (rep h) (F y)

noncomputable def DiscreteSeries.besselValueRep :
    U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
  (Unitary.map (StarMulEquiv.ofClass (toEuclideanCLM (𝕜 := ℂ))).toStarMonoidHom).toMonoidHom.comp
    rep

end New

end
