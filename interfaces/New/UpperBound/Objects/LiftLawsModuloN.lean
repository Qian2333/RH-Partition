import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.General.LinearAlgebra.TensorChains

noncomputable section

namespace New

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) : Prop where

  star_notMem : ∀ w ∈ P, star w ∉ P

  q_eq : ∀ w ∈ P, w.q = N

  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)

  natCast_mem_iff (w : FinPlace E) : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P

def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : 𝔸f E := adeleOfLocal P fun w : P ↦ (y w).val / N

open scoped Classical in
omit [Fact N.Prime] in
@[simp] lemma residueOverN_apply (y : P → ZMod N) (w : FinPlace E) :
    residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N : LocField w) else 0 := by sorry

lemma idem_mul_residueOverN (y : P → ZMod N) : idem P * residueOverN y = residueOverN y := by sorry

variable [WeilData E]

namespace IsSplitLevel

open scoped Classical in
variable (n S) in

def diagN [_Λ : IsSplitLevel P N] : GL (n ⊕ Unit) (LocProd P) :=
  diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
    MulEquiv.piUnits.symm fun w : P ↦ if ↑w ∈ S then .mk0 N NeZero.out else 1

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

def residueEquiv (w : P) : ResField w.1 ≃+* ZMod N :=
  letI : Fintype (ResField w.1) := Fintype.ofFinite (ResField w.1)
  (ZMod.ringEquivOfPrime (ResField w.1) Fact.out (by simp [← card_ResField, ← Λ.q_eq w])).symm

def reduction : O (F := LocProd P) →+* (P → ZMod N) :=
  RingHom.pi fun w : P ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

section

omit [WeilData E]

lemma reduction_eq_iff {x : O (F := LocProd P)} {c : P → ZMod N} :
    Λ.reduction x = c ↔ ∀ w : P, v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by sorry

instance : IsLocalHom Λ.reduction := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.UpperBound.Objects.LiftLawsModuloN.2859453030._hygCtx._hyg.6", "inst._@.New.UpperBound.Objects.LiftLawsModuloN.2859453030._hygCtx._hyg.9", "P", "N", "inst._@.New.UpperBound.Objects.LiftLawsModuloN.2859453030._hygCtx._hyg.25", "Λ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma reduction_surjective : Surjective Λ.reduction := by sorry

abbrev inclGL {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} :
    GL n (O (F := LocProd P)) →* GL n (LocProd P) := map (O (F := LocProd P)).subtype

abbrev reductionGL : GL n (O (F := LocProd P)) →* GL n (P → ZMod N) := map Λ.reduction

abbrev liftGL : GL n (P → ZMod N) → GL n (O (F := LocProd P)) :=
  surjInv (GL_map_surjective Λ.reduction reduction_surjective)

lemma reductionGL_liftGL (k : GL n (P → ZMod N)) : reductionGL (Λ.liftGL k) = k := by sorry

end

abbrev diagNInv : GL (n ⊕ Unit) (LocProd P) := (Λ.diagN n P)⁻¹

def psiN (y : P → ZMod N) : ℂ := stdLattice.selfDualAddChar E (-residueOverN y)

abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

lemma exists_GL_last_col_and_row {R : Type*} [CommRing R] :
    ∃ k : (n ⊕ Unit → R) → GL (n ⊕ Unit) R, ∀ y : n ⊕ Unit → R, IsUnit (y (.inr ())) →
      (k y).val.col (.inr ()) = y ∧ (k y).val.row (.inr ()) = y := by sorry

def lastRowColGL (y : n ⊕ Unit → P → ZMod N) : GL (n ⊕ Unit) (O (F := LocProd P)) :=
  Λ.liftGL (exists_GL_last_col_and_row.choose y)

section

omit [WeilData E]

lemma lastRowColGL_col_and_row {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    (reductionGL (Λ.lastRowColGL y)).val.col (.inr ()) = y ∧
      (reductionGL (Λ.lastRowColGL y)).val.row (.inr ()) = y := by sorry

lemma lastRowColGL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    reductionGL (Λ.lastRowColGL y) • lastBasisVector = y := by sorry

lemma lastBasisVector_vecMul_lastRowColGL {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    lastBasisVector ᵥ* (reductionGL (Λ.lastRowColGL y)).val = y := by sorry

open scoped Classical in

def upOperator : Module.End ℂ π :=
  π.ρ diagNInv * ∑ y : n ⊕ Unit → P → ZMod N with IsUnit (y (.inr ())),
    psiN (y (.inr ())) • π.ρ (inclGL (lastRowColGL y))

def mirabolic : Subgroup (GL (n ⊕ Unit) (LocProd P)) :=
  ((stabilizer (GL (n ⊕ Unit) (P → ZMod N)) (lastBasisVector : n ⊕ Unit → P → ZMod N)).comap
    Λ.reductionGL).map inclGL

lemma mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} :
    g ∈ Λ.mirabolic ↔ ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      Λ.reductionGL k • (lastBasisVector : n ⊕ Unit → P → ZMod N) = lastBasisVector ∧
      inclGL k = g := by sorry

def ramified : Set π :=
  {φ : π | ∀ w : P, ∃ x : (O (F := LocProd P))ˣ, (∀ w' : P, w' ≠ w → Λ.reduction x w' = 1) ∧
    φ ∈ (1 - π.ρ (inclGL (scalar (n ⊕ Unit) x))).range}

@[simps! -isSimp] abbrev liftFn :
    (Matrix n' n (P → ZMod N) → ℂ) →ₗ[ℂ] Matrix n' n (LocProd P) → ℂ :=
  liftIntegralFn Λ.reduction

lemma liftFn_comp_mul (f : Matrix n' n (P → ZMod N) → ℂ) (a : GL n (O (F := LocProd P)))
    (b : GL n' (O (F := LocProd P))) :
    (Λ.liftFn fun T : Matrix n' n (P → ZMod N) ↦
        f ((reductionGL b).val * T * (reductionGL a).val)) =
      fun T : Matrix n' n (LocProd P) ↦ Λ.liftFn f ((inclGL b).val * T * (inclGL a).val) := by sorry

lemma liftFn_inclGL (f : Matrix n n (P → ZMod N) → ℂ) (k : GL n (O (F := LocProd P))) :
    Λ.liftFn f (inclGL k).val = f (reductionGL k).val := by sorry

end

def lastRowDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
    if T (.inr ()) = lastBasisVector then 1 else 0

def lastColDatum (y : n' → P → ZMod N) : Matrix n' (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ if Tᵀ (.inr ()) = y then 1 else 0

def charDatum (y : n → P → ZMod N) : Matrix (n' ⊕ Unit) n (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) n (P → ZMod N) ↦ psiN (T (.inr ()) ⬝ᵥ y)

abbrev directDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.lastColDatum lastBasisVector

abbrev mirrorDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.charDatum lastBasisVector

def gluedDatum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) : ℂ :=
  Λ.liftFn (fun T' : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ Λ.charDatum (T'ᵀ (.inr ())) R) T

open scoped Classical in
omit [DecidableEq n] in

lemma gluedDatum_eq_sum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) :
    Λ.gluedDatum T R = ∑ y : n' → P → ZMod N, Λ.lastColDatum y T * Λ.charDatum y R := by sorry

open scoped Classical in

abbrev primitiveVectors (n : Type) [Fintype n] [DecidableEq n] : Finset (n → P → ZMod N) :=
  {y : n → P → ZMod N | ∀ w : P, ∃ a : n, IsUnit (y a w)}

structure LiftLaw (L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) :
    Prop where

  integral_equivariant (a : GL (n ⊕ Unit) (O (F := LocProd P)))
    (b : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) (φ : π) :
    π'.ρ (inclGL b) (L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      f ((reductionGL b).val * T * (reductionGL a).val)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ

  diagNInv_lastRowDatum (φ : π) :
    π'.ρ diagNInv (L lastRowDatum φ) = γ • L directDatum (π.ρ diagNInv φ)

variable {π π'} {φ : π}
  {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π'} {γ : ℂ}

omit [WeilData E] in

lemma reduction_eq_zero_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 0 ↔ ∀ w : P, v ((x : LocProd P) w) ≤ exp (-1) := by sorry

omit [WeilData E] in

lemma reduction_eq_one_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 1 ↔ ∀ w : P, v ((x : LocProd P) w - 1) ≤ exp (-1) := by sorry

omit [Fintype n] [WeilData E] in

lemma reduction_comp_eq_lastBasisVector_iff {x : n ⊕ Unit → O (F := LocProd P)} :
    (fun j : n ⊕ Unit ↦ Λ.reduction (x j)) = lastBasisVector ↔
      (∀ (j : n) (w : P), v ((x (.inl j) : LocProd P) w) ≤ exp (-1)) ∧
        ∀ w : P, v ((x (.inr ()) : LocProd P) w - 1) ≤ exp (-1) := by sorry

omit [DecidableEq n] [DecidableEq n'] [WeilData E] in

lemma liftFn_indicator_apply {p : Matrix n' n (P → ZMod N) → Prop} [DecidablePred p] {Q : Prop}
    [Decidable Q] (T : Matrix n' n (LocProd P))
    (hQ : ∀ hT : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P),
      p (of fun (i : n') (j : n) ↦ Λ.reduction ⟨T i j, hT i j⟩) ↔ Q) :
    Λ.liftFn (fun T' : Matrix n' n (P → ZMod N) ↦ if p T' then 1 else 0) T =
      if (∀ (i : n') (j : n) (w : P), v (T i j w) ≤ 1) ∧ Q then 1 else 0 := by sorry

open scoped Classical in
omit [DecidableEq n'] [WeilData E] in

lemma lastRowDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.lastRowDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (j : n) (w : P), v (T (.inr ()) (.inl j) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 := by sorry

open scoped Classical in
omit [DecidableEq n] [WeilData E] in

lemma directDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (i : n') (w : P), v (T (.inl i) (.inr ()) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 := by sorry

omit [WeilData E] in

lemma lastRowDatum_conj_diagNInv (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    lastRowDatum ((Λ.diagNInv (n := n'))⁻¹.val * T * (Λ.diagNInv (n := n)).val) =
      directDatum T := by sorry

omit [WeilData E] in

lemma exists_inclGL_eq {f : Matrix n n (P → ZMod N) → ℂ} {g : GL n (LocProd P)}
    (hg : Λ.liftFn f g ≠ 0) (hg_inv : Λ.liftFn f ↑g⁻¹ ≠ 0) :
    ∃ k : GL n (O (F := LocProd P)), f (reductionGL k).val ≠ 0 ∧ inclGL k = g := by sorry

omit [WeilData E] in

lemma directDatum_ne_zero_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    directDatum g.val ≠ 0 := by sorry

omit [WeilData E] in

lemma exists_inclGL_eq_conj_diagNInv {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      (Λ.reductionGL k).val (.inr ()) = lastBasisVector ∧
      inclGL k = Λ.diagNInv⁻¹ * g * Λ.diagNInv := by sorry

omit [WeilData E] in

lemma directDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum (h⁻¹.val * T * g.val) = Λ.directDatum T := by sorry

lemma mirrorDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.mirrorDatum ((Λ.diagNInv (n := n'))⁻¹.val * (h⁻¹.val * T * g.val)) =
      Λ.mirrorDatum ((Λ.diagNInv (n := n'))⁻¹.val * T) := by sorry

lemma mirabolic_fix_upOperator
    (hφ : ∀ a : GL (n ⊕ Unit) (LocProd P), a ∈ Λ.mirabolic → π.ρ a φ = φ)
    {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    π.ρ g (upOperator π φ) = upOperator π φ := by sorry

lemma commute_upOperator {T : Module.End ℂ π}
    (hT : ∀ g : GL (n ⊕ Unit) (LocProd P), Commute T (π.ρ g)) : Commute T (upOperator π) := by sorry

lemma scalar_commute_upOperator (x : (O (F := LocProd P))ˣ) :
    Commute (π.ρ (inclGL (scalar (n ⊕ Unit) x))) (upOperator π) := by sorry

omit [WeilData E] in

lemma map_mem_ramified (T : π →ₗ[ℂ] π')
    (hT : ∀ (x : (O (F := LocProd P))ˣ) (ψ : π),
      π'.ρ (inclGL (scalar (n' ⊕ Unit) x)) (T ψ) = T (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ))
    (hφ : φ ∈ ramified π) : T φ ∈ ramified π' := by sorry

lemma upOperator_mem_ramified (hφ : φ ∈ ramified π) : upOperator π φ ∈ ramified π := by sorry

lemma upOperator_pow_mem_ramified (hφ : φ ∈ ramified π) (q : ℕ) :
    (upOperator π ^ q) φ ∈ ramified π := by sorry

omit [WeilData E] in

lemma liftFn_comp_eq_sum_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι) (g : ι → ℂ) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ g (r T)) φ =
      ∑ y : ι, g y • L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
        if r T = y then 1 else 0) φ := by sorry

omit [CMType E] [WeilData E] [IsSplitLevel P N] in

lemma exists_GL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N}
    (hy : ∀ w : P, ∃ a : n ⊕ Unit, IsUnit (y a w)) :
    ∃ k : GL (n ⊕ Unit) (P → ZMod N), k • lastBasisVector = y := by sorry

namespace LiftLaw

section

omit [WeilData E]

lemma mem_ramified (H : LiftLaw π π' L γ) (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ)
    (hφ : φ ∈ ramified π) : L (liftFn f) φ ∈ ramified π' := by sorry

lemma apply_liftFn_eq_zero_of_smul_invariant (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) (w : P)
    {f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ}
    (hf : ∀ c : P → ZMod N, IsUnit c → (∀ w' : P, w' ≠ w → c w' = 1) →
      ∀ T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N), f (c • T) = f T) :
    L (liftFn f) φ = 0 := by sorry

lemma apply_liftFn_indicator_eq_zero (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) {ι : Type}
    [DecidableEq (ι → P → ZMod N)] (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι → P → ZMod N)
    (hr : ∀ (c : P → ZMod N) (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)), r (c • T) = c • r T)
    {y : ι → P → ZMod N} {w : P} (hy : ∀ a : ι, y a w = 0) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ if r T = y then 1 else 0) φ =
      0 := by sorry

lemma inclGL_lastColDatum (H : LiftLaw π π' L γ) (k : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (y : n' ⊕ Unit → P → ZMod N) :
    π'.ρ (inclGL k) (L (lastColDatum y) φ) = L (lastColDatum (reductionGL k • y)) φ := by sorry

end

lemma charDatum_inclGL (H : LiftLaw π π' L γ) (k : GL (n ⊕ Unit) (O (F := LocProd P)))
    (y : n ⊕ Unit → P → ZMod N) :
    L (charDatum (reductionGL k • y)) (π.ρ (inclGL k) φ) = L (charDatum y) φ := by sorry

open scoped Classical in

lemma mirrorDatum_eq_unitCorner (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    L mirrorDatum φ = L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      if IsUnit (T (.inr ()) (.inr ())) then psiN (T (.inr ()) (.inr ())) else 0) φ := by sorry

lemma mirror_eq_upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = upOperator π' (L directDatum φ) := by sorry

lemma mirror_eq_direct_upOperator (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = γ • L directDatum (upOperator π φ) := by sorry

lemma upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    upOperator π' (L directDatum φ) = γ • L directDatum (upOperator π φ) := by sorry

open scoped Classical in

lemma sum_charDatum_lastColDatum (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ ramified π) :
    ∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ) =
      #(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • L' mirrorDatum (L directDatum φ) := by sorry

open scoped Classical in

lemma glued_eq_direct_direct_upOperator (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ ramified π) :
    π''.ρ Λ.diagNInv (∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ)) =
      (#(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • (γ' * γ)) •
        L' directDatum (L directDatum (upOperator π φ)) := by sorry

end LiftLaw

end IsSplitLevel

end

namespace IsSplitLevel

variable {E : Type} [Field E] [CMType E] [WeilData E] {P : Finset (FinPlace E)}
  {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

variable {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
  (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
  {L : ∀ j : ℕ,
    (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
  {γ : ℕ → ℂ}

omit [WeilData E] in

lemma compUpTo_direct_mem_ramified (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ ramified (π 0)) (j : ℕ) :
    compUpTo (fun l : ℕ ↦ L l directDatum) j φ ∈ ramified (π j) := by sorry

lemma upOperator_compUpTo_direct (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ ramified (π 0)) (j : ℕ) :
    upOperator (π j) (compUpTo (fun l : ℕ ↦ L l directDatum) j φ) =
      (∏ l ∈ range j, γ l) •
        compUpTo (fun l : ℕ ↦ L l directDatum) j (upOperator (π 0) φ) := by sorry

abbrev gluedLift
    (L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1))
    (d : ℕ → ℂ) (i : ℕ) : π (2 * i) →ₗ[ℂ] π (2 * (i + 1)) :=
  open scoped Classical in
  d i • (π (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
    ∑ y : X (2 * i + 1) ⊕ Unit → P → ZMod N,
      L (2 * i + 1) (charDatum y) ∘ₗ L (2 * i) (lastColDatum y)

open scoped Classical in

lemma compUpTo_gluedLift_eq_smul (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j)) {φ : π 0}
    {d : ℕ → ℂ} (hφ : φ ∈ ramified (π 0)) (p : ℕ) :
    compUpTo (M := fun i : ℕ ↦ π (2 * i)) (gluedLift π L d) p φ =
    (∏ i ∈ range p, d i * #(primitiveVectors (P := P) (N := N) (X (2 * i + 1) ⊕ Unit)) •
        ∏ l ∈ range (2 * i + 2), γ l) •
      compUpTo (fun l : ℕ ↦ L l directDatum) (2 * p) ((upOperator (π 0) ^ p) φ) := by sorry

end IsSplitLevel

end New

end
