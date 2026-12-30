import Lib.SiegelWeil.SingularForms.CentreCoefficients
import Lib.Weil.MixedModel.AdaptedSplitting

noncomputable section

namespace New.Exchange

section LineRadical

open MeasureTheory Measure WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {m : Type} [Fintype m] [DecidableEq m] {t : m → ℤˣ}

instance : CompactSpace (maxCompact E t) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.399245191._hygCtx._hyg.3", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.399245191._hygCtx._hyg.6", "m", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.399245191._hygCtx._hyg.13", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.399245191._hygCtx._hyg.16", "t"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma map_conjugate_selfAdjoint {a : GL Unit (𝔸 E)}
    (μ : Measure (selfAdjoint (Matrix Unit Unit (𝔸 E)))) [IsAddHaarMeasure μ] :
    μ.map (β := selfAdjoint (Matrix Unit Unit (𝔸 E)))
        (fun b : selfAdjoint (Matrix Unit Unit (𝔸 E)) ↦
          ⟨a.val * b.val * star a.val, IsSelfAdjoint.conjugate b.property a.val⟩) =
      ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ := by sorry

end LineRadical

section SingularForms

open AddSubgroup Matrix Circle RingHom NumberField WeilData G Gf Space Splitting Prod
  stdLattice

variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
variable {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p}
variable {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  {W₂ : Space E n₂ s₂} {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {U : Set (FinPlace E)}

def closureIntegers {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    Subring (𝔸 E) := by

  use! {x | (idemAdele S.conjClosure * x).2 ∈ Ô E} <;> simp [Ô, idem_apply, ite_mem] <;> bound

def closurePart {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    G E s →* G E s :=
  MonoidHom.prodMap 1 (componentOn n S)

lemma mem_closureIntegers_iff {x : 𝔸 E} :
    x ∈ closureIntegers S ↔ (idemAdele S.conjClosure * x).2 ∈ Ô E := by sorry

@[simp high]
lemma idemAdele_conjClosure_mul_self :
    idemAdele S.conjClosure * idemAdele S.conjClosure = idemAdele S.conjClosure := by sorry

@[simp]
lemma star_idemAdele_conjClosure : star (idemAdele S.conjClosure) = idemAdele S.conjClosure := by sorry

lemma snd_idemAdele_conjClosure_mul_mul (x y : 𝔸 E) :
    (idemAdele S.conjClosure * (x * y)).2 =
      (idemAdele S.conjClosure * x).2 * (idemAdele S.conjClosure * y).2 := by sorry

instance {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Set (FinPlace E)} :
    IsStarStable (closureIntegers S) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.3867275679._hygCtx._hyg.127", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.3867275679._hygCtx._hyg.130", "inst._@.Lib.SiegelWeil.SingularForms.UnimodularCoefficients.3867275679._hygCtx._hyg.133", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma adeleMatrix_closurePart (g : G E s) :
    (closurePart (s := s) S g).adeleMatrix =
      idemAdele S.conjClosure • g.adeleMatrix + (1 - idemAdele S.conjClosure) • 1 := by sorry

variable [WeilData E]

def invDifferentIdele (E : Type) [Field E] [CMType E] [WeilData E] : (𝔸 E)ˣ :=
  Units.map (toAdele (E := E)) (Units.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)

lemma snd_invDifferentIdele :
    (invDifferentIdele E).val.2 = algebraMap E (𝔸f E) j * α.val * star α.val := by sorry

def siegelBracket (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : Matrix p p (𝔸 E) :=
  (invDifferentIdele E)⁻¹.1 • (γᴴ * T.map toAdele * γ)

lemma star_invDifferentIdele_inv :
    star (invDifferentIdele E)⁻¹.val = -(invDifferentIdele E)⁻¹.val := by sorry

lemma closurePart_radicalElement (c : Matrix n₁ p (𝔸 E)) (z : Matrix p p (𝔸 E)) :
    closurePart S (D.radicalElement c z) =
      D.radicalElement (idemAdele S.conjClosure • c) (idemAdele S.conjClosure • z) := by sorry

lemma closurePart_radicalCentre (M : Matrix p p (𝔸 E)) :
    closurePart S (D.radicalCentre M) = D.radicalCentre (idemAdele S.conjClosure • M) := by sorry

lemma stdAddChar_idemAdele_mul (x : 𝔸 E) :
    (stdAddChar E (idemAdele S.conjClosure * (invDifferentIdele E * x)) : ℂ) =
      selfDualAddChar E (idemAdele S.conjClosure * x).2 := by sorry

lemma centreCoeff_mul_radicalCentre (hf : IsAutFunction W f) {T : Matrix p p E} {X g : G E s}
    {c : Matrix p p (𝔸 E)} (hX : closurePart S X = closurePart S g) (hg : D.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 *
        D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) =
      D.centreCoeff T f X := by sorry

omit [WeilData E] in

lemma denomIndex_lt_of_mul_mem_of_mul_notMem {a b u y : 𝔸f E} (hu : u ∈ Ô E) (h_eq : a = u * b)
    (hy : y ∈ Ô E) (hay : a * y ∈ Ô E) (hby : b * y ∉ Ô E) :
    denomIndex (Ô E) a < denomIndex (Ô E) b := by sorry

def dualIndex (S : Set (FinPlace E)) (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : ℕ :=
  denomIndex (Ô E) (idemAdele S.conjClosure * (siegelBracket T γ)⁻¹.det).2

lemma dualIndex_lt_dualIndex_mul_of_det_inv_notMem {T : Matrix p p E} {γ r : Matrix p p (𝔸 E)}
    (hγ : IsIntMatrix (closureIntegers S) (siegelBracket T γ))
    (hr : IsIntMatrix (closureIntegers S) r) (hunit : IsUnit (siegelBracket T (γ * r)).det)
    (hr_inv : Ring.inverse r.det ∉ closureIntegers S) :
    dualIndex S T γ < dualIndex S T (γ * r) := by sorry

structure AgreesOnClosure (S : Set (FinPlace E)) {W : Space E n s} {W₁ : Space E n₁ s₁}
    (D : W.Splitting W₁ p) (X g : G E s) : Prop where

  closurePart_eq : closurePart S X = closurePart S g

  mem_frameStabilizer : X ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)

section

omit [WeilData E]

lemma AgreesOnClosure.closurePart_self (g : G E s) : AgreesOnClosure S D (closurePart S g) g := by sorry

lemma mem_frameStabilizer_of_mem_supportedOn {g : Gf E n} (hg : g ∈ supportedOn n S) :
    ((1, g) : G E s) ∈ D.frameStabilizer (1 - idemAdele S.conjClosure) := by sorry

lemma AgreesOnClosure.mul {X Y g k : G E s} (hX : AgreesOnClosure S D X g)
    (hY : AgreesOnClosure S D Y k) : AgreesOnClosure S D (X * Y) (g * k) := by sorry

end

lemma AgreesOnClosure.lineShift_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic) {X g : G E s}
    (hX : AgreesOnClosure S D X g) (a : Matrix Unit p (𝔸 E)) :
    AgreesOnClosure S D (A.lineShift B a * X) (A.lineShift B a * g) := by sorry

omit [WeilData E] in

lemma AgreesOnClosure.actsOnFrame {X g : G E s} {γ : Matrix p p (𝔸 E)}
    (hX : AgreesOnClosure S D X g) (hg : D.ActsOnFrame g γ) :
    D.ActsOnFrame X (idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) := by sorry

lemma isUnit_det_siegelBracket {γ : Matrix p p (𝔸 E)} (hT : T.det ≠ 0) (hγ : IsUnit γ.det) :
    IsUnit (siegelBracket T γ).det := by sorry

lemma invDifferentIdele_mul_siegelBracket_apply {γ : Matrix p p (𝔸 E)} (hγ : IsUnit γ.det)
    (x : Matrix p Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (t : Matrix Unit Unit (𝔸 E)) :
    invDifferentIdele E * ((γ⁻¹ * (bᴴ * t))ᴴ * (siegelBracket T γ * x)) () () =
      (T.map toAdele * (γ * x * tᴴ * b)).trace := by sorry

lemma centreCoeff_mul_closurePart (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S)) (X : G E s)
    {k : G E s} (hk : k.2 ∈ stdLevel E n) :
    D.centreCoeff T f (X * closurePart S k) = D.centreCoeff T f X := by sorry

lemma isIntMatrix_siegelBracket {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p}
    (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S)) (hf : IsAutFunction W f)
    [IsBaseAdapted A] [IsBaseAdapted B] (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {X u : G E s} {γ : Matrix p p (𝔸 E)}
    (hX : closurePart S X = closurePart S u) (hu : D.ActsOnFrame u γ)
    (h_ne : D.centreCoeff T f X ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T γ) := by sorry

omit [WeilData E] in

lemma isIntMatrix_closureIntegers_of_actsOnFrame [IsBaseAdapted D] {k : G E s}
    {a : Matrix p p (𝔸 E)} (hk : k.2 ∈ stdLevel E n) (ha : D.ActsOnFrame k a) :
    IsIntMatrix (closureIntegers S) a := by sorry

lemma exists_mem_stdLevel_actsOnFrame_fromBlocks (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (g : G E s) :
    ∃ (κ : G E s) (α : Matrix Unit Unit (𝔸 E)) (β : Matrix Unit p (𝔸 E)) (γ : Matrix p p (𝔸 E)),
      κ.2 ∈ stdLevel E n ∧ (A.comp B).ActsOnFrame (g * κ) (fromBlocks α β 0 γ) := by sorry

lemma exists_eq_radicalElement_mul_actsOnFrame {g : G E s} {α : Matrix Unit Unit (𝔸 E)}
    {β : Matrix Unit p (𝔸 E)} {γ : Matrix p p (𝔸 E)}
    (hg : (A.comp B).ActsOnFrame g (fromBlocks α β 0 γ)) :
    ∃ (c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E)) (z t t' : Matrix Unit Unit (𝔸 E)) (u : G E s),
      g = A.radicalElement c z * u ∧ (A.comp B).ActsOnFrame u (fromBlocks t 0 0 γ) ∧
      (A.symm.comp B).ActsOnFrame u (fromBlocks t' 0 0 γ) ∧ t'ᴴ * t = 1 := by sorry

lemma dualIndex_lt_of_actsOnFrame [IsBaseAdapted A] [IsBaseAdapted B] {h κ : G E s}
    {τ α : Matrix Unit Unit (𝔸 E)} {x : Matrix p Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)}
    {γ γ' : Matrix p p (𝔸 E)} (hκ : κ.2 ∈ stdLevel E n)
    (hh : (A.comp B).ActsOnFrame h (fromBlocks τ 0 x γ))
    (hhκ : (A.comp B).ActsOnFrame (h * κ) (fromBlocks α β 0 γ')) (hγ : IsUnit γ.det)
    (h_unit : IsUnit (siegelBracket T γ).det)
    (h_int : IsIntMatrix (closureIntegers S) (siegelBracket T γ'))
    (h_not_int : ¬IsIntMatrix (closureIntegers S) (γ⁻¹ * x)) :
    dualIndex S T γ' < dualIndex S T γ := by sorry

structure StraightPoint (S : Set (FinPlace E)) (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (D : W.Splitting W₁ p) where

  point : G E s

  blockPoint : G E s

  lineScalar : Matrix Unit Unit (𝔸 E)

  dualScalar : Matrix Unit Unit (𝔸 E)

  γ : Matrix p p (𝔸 E)

  agrees : AgreesOnClosure S D point blockPoint

  actsOnFrame_comp : (A.comp B).ActsOnFrame blockPoint (fromBlocks lineScalar 0 0 γ)

  actsOnFrame_symm_comp : (A.symm.comp B).ActsOnFrame blockPoint (fromBlocks dualScalar 0 0 γ)

  conjTranspose_mul : dualScalarᴴ * lineScalar = 1

namespace StraightPoint

variable (P : StraightPoint S A B D)

def symm : StraightPoint S A.symm B D where
  point := P.point
  blockPoint := P.blockPoint
  lineScalar := P.dualScalar
  dualScalar := P.lineScalar
  γ := P.γ
  agrees := P.agrees
  actsOnFrame_comp := P.actsOnFrame_symm_comp
  actsOnFrame_symm_comp := P.actsOnFrame_comp
  conjTranspose_mul := by simpa using congrArg conjTranspose P.conjTranspose_mul

omit [WeilData E] in

lemma actsOnFrame (hD : D.kAdelic = A.iAdelic * B.kAdelic) : D.ActsOnFrame P.blockPoint P.γ := by sorry

omit [WeilData E] in
lemma isUnit_det (hD : D.kAdelic = A.iAdelic * B.kAdelic) : IsUnit P.γ.det := by sorry

lemma exists_centreCoeff_ne_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (h_ne : A.shiftedMean B D T f P.point ≠ 0) :
    ∃ Y v : G E s, AgreesOnClosure S D Y v ∧ D.ActsOnFrame v P.γ ∧ D.centreCoeff T f Y ≠ 0 := by sorry

lemma isIntMatrix_siegelBracket (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (h_ne : A.shiftedMean B D T f P.point ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ) := by sorry

end StraightPoint

lemma exists_straightPoint (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    {X g κ : G E s} {α : Matrix Unit Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)} {γ : Matrix p p (𝔸 E)}
    (hX : AgreesOnClosure S D X g) (hκ : κ.2 ∈ stdLevel E n)
    (h_flag : (A.comp B).ActsOnFrame (g * κ) (fromBlocks α β 0 γ))
    (h_ne : A.partialMean B D T f X ≠ 0) :
    ∃ P : StraightPoint S A B D, P.γ = γ ∧ A.shiftedMean B D T f P.point ≠ 0 := by sorry

namespace StraightPoint

variable (P : StraightPoint S A B D)

lemma isIntMatrix_of_shiftedMean_ne_zero (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_min : ∀ Q : StraightPoint S A B D, A.shiftedMean B D T f Q.point ≠ 0 →
      dualIndex S T P.γ ≤ dualIndex S T Q.γ)
    {a : Matrix Unit p (𝔸 E)} (ha : A.shiftedMean B D T f P.point a ≠ 0) :
    IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)) := by sorry

lemma shiftedMean_add_of_isIntMatrix {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁}
    {f : G E s → ℂ} {D : W.Splitting W₁ p} {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} (P : StraightPoint S A B D)
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_supp : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar)))
    {x : Matrix p Unit (𝔸 E)} (hx : IsIntMatrix (closureIntegers S) (siegelBracket T P.γ * x))
    (y : Matrix Unit p (𝔸 E)) :
    A.shiftedMean B D T f P.point (y + idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ) =
      A.shiftedMean B D T f P.point y := by sorry

lemma isIntMatrix_inv_siegelBracket (hf : IsAutFunction W f)
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_ne : A.shiftedMean B D T f P.point ≠ 0)
    (h_plus : ∀ a : Matrix Unit p (𝔸 E), A.shiftedMean B D T f P.point a ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)))
    (h_minus : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar))) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ)⁻¹ := by sorry

end StraightPoint

theorem centreCoeff_eq_zero_of_unimodular (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f)
    {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
    {W₂ : Space E n₂ s₂} {U : Set (FinPlace E)}
    (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU_ne : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_shear_symm : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.symm.ShearInvariant B D T f (idemAdele U) g)
    (h_unimodular : ∀ (X : G E s) (γ : Matrix p p (𝔸 E)),
      D.ActsOnFrame X (idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) →
      IsPrimitiveMatrix (closureIntegers S) (siegelBracket T γ) → D.centreCoeff T f X = 0)
    {g : G E s} (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    D.centreCoeff T f g = 0 := by sorry

end SingularForms

end New.Exchange

end
