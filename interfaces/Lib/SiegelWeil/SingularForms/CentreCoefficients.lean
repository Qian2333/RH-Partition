import Lib.Adelic.Witt.IwasawaDecomposition
import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.Weil.MixedModel.ZeroTerm

namespace New.Space.Splitting

open Matrix Exchange MeasureTheory QuotientAddGroup IsDualFamily

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n p n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype n₀]
  [DecidableEq n₀] {s : n → ℤˣ}

def _root_.New.Exchange.IsAutFunction (W : Space E n s) (D : G E s → ℂ) : Prop :=
  Continuous D ∧ W.Γ.FixesLeft D

variable {W : Space E n s} {D : G E s → ℂ} {s₀ : n₀ → ℤˣ} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

lemma isContPeriodic_radicalCentre (hD : IsAutFunction W D) (g : G E s) :
    IsContPeriodic (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦ D (H.radicalCentre M * g) := by sorry

lemma centreCoeff_mul_right_sub_smul {D' : G E s → ℂ} (hD : IsAutFunction W D)
    (hD' : IsAutFunction W D') (c : ℂ) (Y : G E s) (T : Matrix p p E) (g : G E s) :
    H.centreCoeff T ((fun x : G E s ↦ D (x * Y)) - c • D') g =
      H.centreCoeff T D (g * Y) - c * H.centreCoeff T D' g := by sorry

lemma centreCoeff_add {D' : G E s → ℂ} (hD : IsAutFunction W D) (hD' : IsAutFunction W D')
    (T : Matrix p p E) (g : G E s) :
    H.centreCoeff T (D + D') g = H.centreCoeff T D g + H.centreCoeff T D' g := by sorry

variable (hD : IsAutFunction W D) {T : Matrix p p E}
include hD

@[fun_prop]
lemma continuous_centreCoeff : Continuous (H.centreCoeff T D) := by sorry

lemma centreCoeff_radicalCentre_mul (M : Matrix p p (𝔸 E)) (g : G E s) :
    stdAddChar E (T.map toAdele * M).trace * H.centreCoeff T D (H.radicalCentre M * g) =
      H.centreCoeff T D g := by sorry

lemma centreCoeff_rat_mul (T : Matrix p p E) {γ : G E s} (hγ : γ ∈ W.Γ) (c : Matrix p p E)
    (h_frame : H.ActsOnFrame γ (c.map toAdele)) (g : G E s) :
    H.centreCoeff T D (γ * g) = H.centreCoeff (cᴴ * T * c) D g := by sorry

lemma centreCoeff_rat_mul_of_actsOnFrame_one {γ : G E s} (hγ : γ ∈ W.Γ)
    (h_frame : H.ActsOnFrame γ 1) (g : G E s) :
    H.centreCoeff T D (γ * g) = H.centreCoeff T D g := by sorry

end New.Space.Splitting

namespace New.Exchange

open Matrix NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n b m : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

noncomputable def componentsAt : (InfinitePlace E → ℂ) × 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
  (evalPlaces 𝔠.ramifiedPlaces).comp (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E) : 𝔸 E →+* 𝔸f E)

noncomputable def _root_.New.atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E]
    (P : Finset (FinPlace E)) : Gf E n →* GL n (LocProd P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype

structure IsEquivariantLift (X : Space E m r)
  (M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ))
    (𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ) : Prop where

  le_schwartzBruhat : M ≤ schwartzBruhat HasLeftInv

  isAutFunction {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) : IsAutFunction X (𝒟 Ψ)

  map_translate {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) (g : Gf E m)
      (hg : g ∈ Gf.supportedOn m 𝔠.ramifiedPlaces) :
    let Φ (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
      Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)
    Φ ∈ M ∧ ∀ x : G E r, 𝒟 Φ (x * (1, g)) =
      𝒟 Ψ x / localChar 𝔠.ramifiedPlaces WeilData.υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^
        Fintype.card b

  invariant_off (Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΨ : Ψ ∈ M) (k : Gf E m)
      (hk : k ∈ stdLevel E m ⊓ Gf.trivialOn m 𝔠.ramifiedPlaces) (x : G E r) :
        𝒟 Ψ (x * (1, k)) = 𝒟 Ψ x

section

variable {E : Type} [Field E] [NumberField E] (x : Matrix n b (𝔸 E))

abbrev atRealPlace (v : InfinitePlace E) : Matrix n b ℂ := x.map fun a ↦ a.1 v

def RepresentedBy (t : b → ℤˣ) (T : Matrix b b (𝔸 E)) : Prop :=
  ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ, cᴴ * signMatrix t * c = atRealPlace T v

end

omit [WeilData E] [Fintype b] [DecidableEq b] in

lemma gram_atRealPlace (v : InfinitePlace E) :
    (atRealPlace x v)ᴴ * signMatrix s * atRealPlace x v = atRealPlace (xᴴ * stdForm E s * x) v := by sorry

end New.Exchange

namespace New.Space.Splitting

section CompositeSplitting

open Matrix

variable {E n n₂ p : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₂ : n₂ → ℤˣ}
  {W : Space E n s} {W₂ : Space E n₂ s₂} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

@[simp]
lemma symm_kAdelic (H : W.Splitting W₂ p) : H.symm.kAdelic = H.lAdelic := by sorry

@[simp]
lemma symm_iAdelic (H : W.Splitting W₂ p) : H.symm.iAdelic = H.iAdelic := by sorry

@[simp]
lemma symm_lCoord (H : W.Splitting W₂ p) : H.symm.lCoord = H.kCoord := by sorry

@[simp]
lemma symm_iCoord (H : W.Splitting W₂ p) : H.symm.iCoord = H.iCoord := by sorry

@[simp]
lemma symm_symm (H : W.Splitting W₂ p) : H.symm.symm = H := by sorry

@[simp]
lemma comp_lCoord : (A.comp B).lCoord = fromRows A.lCoord (B.lCoord * A.iCoord) := by sorry

end CompositeSplitting

section PartialMeans

open Matrix Exchange WeilData IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

def frameStabilizer (D : W.Splitting W₁ p) (e : 𝔸 E) : Subgroup (G E s) where
  carrier := {g : G E s | g.adeleMatrix * e • D.kAdelic = e • D.kAdelic}
  mul_mem' {g h : G E s} hg hh := by
    change (g * h).adeleMatrix * e • D.kAdelic = e • D.kAdelic
    rw [G.adeleMatrix_mul, Matrix.mul_assoc, hh, hg]
  one_mem' := by simp
  inv_mem' {g : G E s} hg := by
    change g⁻¹.adeleMatrix * e • D.kAdelic = e • D.kAdelic
    rw [← hg, ← Matrix.mul_assoc, ← G.adeleMatrix_mul, inv_mul_cancel, hg]
    simp

lemma mem_frameStabilizer {D : W.Splitting W₁ p} {e : 𝔸 E} {g : G E s} :
    g ∈ D.frameStabilizer e ↔ g.adeleMatrix * e • D.kAdelic = e • D.kAdelic := by sorry

lemma ActsOnFrame.mul {D : W.Splitting W₁ p} {g h : G E s} {a b : Matrix p p (𝔸 E)}
    (hg : D.ActsOnFrame g a) (hh : D.ActsOnFrame h b) : D.ActsOnFrame (g * h) (a * b) := by sorry

lemma ActsOnFrame.mem_frameStabilizer {D : W.Splitting W₁ p} {g : G E s}
    (hg : D.ActsOnFrame g 1) (e : 𝔸 E) : g ∈ D.frameStabilizer e := by sorry

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

noncomputable def lineShift (a : Matrix Unit p (𝔸 E)) : G E s :=
  (A.symm.comp B).radicalCentre (fromBlocks 0 a 0 0)

lemma lineShift_add (a b : Matrix Unit p (𝔸 E)) :
    A.lineShift B (a + b) = A.lineShift B a * A.lineShift B b := by sorry

lemma lineShift_zero : A.lineShift B 0 = 1 := by sorry

@[fun_prop]
lemma continuous_lineShift : Continuous (A.lineShift B) := by sorry

lemma lineShift_mem {a : Matrix Unit p (𝔸 E)} (ha : a ∈ ratMatrices E Unit p) :
    A.lineShift B a ∈ W.Γ := by sorry

lemma actsOnFrame_lineShift (a : Matrix Unit p (𝔸 E)) :
    (A.comp B).ActsOnFrame (A.lineShift B a) (fromBlocks 1 0 (-aᴴ) 1) := by sorry

variable (D : W.Splitting W₁ p) (T : Matrix p p E) (f : G E s → ℂ)

noncomputable def partialMean (g : G E s) : ℂ :=
  quotMean (ratMatrices E Unit p) fun b : Matrix Unit p (𝔸 E) ↦
    D.centreCoeff T f (A.symm.lineShift B b * g)

noncomputable def shiftedMean (g : G E s) (a : Matrix Unit p (𝔸 E)) : ℂ :=
  A.partialMean B D T f (A.lineShift B a * g)

lemma shiftedMean_apply_zero (g : G E s) :
    A.shiftedMean B D T f g 0 = A.partialMean B D T f g := by sorry

variable {A B D T f}

lemma exists_centreCoeff_ne_zero {g : G E s} (h_ne : A.partialMean B D T f g ≠ 0) :
    ∃ b : Matrix Unit p (𝔸 E), D.centreCoeff T f (A.symm.lineShift B b * g) ≠ 0 := by sorry

omit [WeilData E] in

lemma lCoord_eq_lCoord_mul_iCoord (hD : D.kAdelic = A.iAdelic * B.kAdelic) :
    D.lCoord = B.lCoord * A.iCoord := by sorry

lemma actsOnFrame_lineShift_one (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (a : Matrix Unit p (𝔸 E)) : D.ActsOnFrame (A.lineShift B a) 1 := by sorry

lemma lineShift_mul_lineShift_symm (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (a b : Matrix Unit p (𝔸 E)) :
    A.lineShift B a * A.symm.lineShift B b =
      D.radicalCentre (-(aᴴ * b)) * (A.symm.lineShift B b * A.lineShift B a) := by sorry

lemma centreCoeff_lineShift_symm_mul_lineShift (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (a b : Matrix Unit p (𝔸 E)) (g : G E s) :
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) =
      stdAddChar E (T.map toAdele * -(aᴴ * b)).trace *
        D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g)) := by sorry

lemma isContPeriodic_centreCoeff_lineShift (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (g : G E s) :
    IsContPeriodic (ratMatrices E Unit p)
      fun a : Matrix Unit p (𝔸 E) ↦ D.centreCoeff T f (A.lineShift B a * g) := by sorry

lemma continuous_partialMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f) :
    Continuous (A.partialMean B D T f) := by sorry

lemma partialMean_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    {f' : G E s → ℂ} (hf' : IsAutFunction W f') (g : G E s) :
    A.partialMean B D T (f + f') g = A.partialMean B D T f g + A.partialMean B D T f' g := by sorry

lemma partialMean_lineShift_symm_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.partialMean B D T f (A.symm.lineShift B b * g) = A.partialMean B D T f g := by sorry

lemma partialMean_radicalCentre_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (M : Matrix p p (𝔸 E)) (g : G E s) :
    stdAddChar E (T.map toAdele * M).trace * A.partialMean B D T f (D.radicalCentre M * g) =
      A.partialMean B D T f g := by sorry

lemma shiftedMean_lineShift_mul (a x : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f (A.lineShift B a * g) x = A.shiftedMean B D T f g (x + a) := by sorry

lemma shiftedMean_symm_lineShift_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (a b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.symm.shiftedMean B D T f (A.lineShift B a * g) b =
      stdAddChar E (T.map toAdele * -(aᴴ * b)).trace * A.symm.shiftedMean B D T f g b := by sorry

lemma shiftedMean_rat_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (a₀ : Matrix Unit p E) (a : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f g (a₀.map toAdele + a) =
      quotMean (ratMatrices E Unit p) fun b : Matrix Unit p (𝔸 E) ↦
        stdAddChar E ((-(T * a₀ᴴ)).map toAdele * b).trace *
          D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by sorry

lemma centreCoeff_eq_mul_of_shiftedMean_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) (a b : Matrix Unit p (𝔸 E)) :
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g')) =
      c * D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by sorry

lemma shiftedMean_symm_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) :
    A.symm.shiftedMean B D T f g' = c • A.symm.shiftedMean B D T f g := by sorry

lemma centreCoeff_eq_zero_of_shiftedMean_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g : G E s}
    (h_zero : A.shiftedMean B D T f g = 0) : D.centreCoeff T f g = 0 := by sorry

lemma shiftedMean_symm_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (hT : T.det ≠ 0) {g : G E s} (h_zero : A.shiftedMean B D T f g = 0) :
    A.symm.shiftedMean B D T f g = 0 := by sorry

end PartialMeans

section Singularity

open Matrix Exchange WeilData

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

def ShearInvariant (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p) (D : W.Splitting W₁ p)
    (T : Matrix p p E) (f : G E s → ℂ) (e : 𝔸 E) (g : G E s) : Prop :=
  ∀ ⦃ν : G E s⦄ (c : Matrix Unit n (𝔸 E)) (a : Matrix n n (𝔸 E)),
    c * A.kAdelic = 0 →
    ν.adeleMatrix = 1 + (star e • (A.kAdelic * c :) - e • a) →
    A.partialMean B D T f (ν * g) = A.partialMean B D T f g

noncomputable abbrev borderedCentreCoeff (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (T : Matrix p p E) (f : G E s → ℂ) : G E s → ℂ :=
  (A.comp B).centreCoeff (fromBlocks 0 0 0 T) f

variable {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {D : W.Splitting W₁ p}

lemma radicalCentre_comp_fromBlocks (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (z : Matrix Unit Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (c : Matrix p Unit (𝔸 E))
    (N : Matrix p p (𝔸 E)) :
    (A.comp B).radicalCentre (fromBlocks z b c N) =
      D.radicalCentre N * (A.symm.lineShift B (b - cᴴ) * A.radicalCentre z) := by sorry

lemma borderedCentreCoeff_eq_quotMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) (T : Matrix p p E) (g : G E s) :
    A.borderedCentreCoeff B T f g =
      quotMean (ratMatrices E Unit Unit) fun z : Matrix Unit Unit (𝔸 E) ↦
        A.partialMean B D T f (A.radicalCentre z * g) := by sorry

lemma actsOnFrame_radicalCentre_one (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (z : Matrix Unit Unit (𝔸 E)) : D.ActsOnFrame (A.radicalCentre z) 1 := by sorry

lemma ShearInvariant.partialMean_radicalCentre_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    ∀ z : Matrix Unit Unit (𝔸 E),
      A.partialMean B D T f (A.radicalCentre z * g) = A.partialMean B D T f g := by sorry

lemma ShearInvariant.borderedCentreCoeff_eq (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    A.borderedCentreCoeff B T f g = A.partialMean B D T f g := by sorry

lemma borderedCentreCoeff_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
  {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty)
    {g : G E s} (h_shear : ∀ z : Matrix Unit Unit (𝔸 E),
      A.ShearInvariant B D T f (idemAdele U) (A.radicalCentre z * g))
    (z : Matrix Unit Unit (𝔸 E)) :
    ∀ c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E),
      A.borderedCentreCoeff B T f (A.radicalElement c z * g) = A.borderedCentreCoeff B T f g := by sorry

lemma partialMean_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty) {e : 𝔸 E}
    (h_shear : ∀ g ∈ D.frameStabilizer e, A.ShearInvariant B D T f (idemAdele U) g) {g : G E s}
    {c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E)} {z : Matrix Unit Unit (𝔸 E)}
    (hg : g ∈ D.frameStabilizer e) (h_mem : A.radicalElement c z * g ∈ D.frameStabilizer e) :
    A.partialMean B D T f (A.radicalElement c z * g) = A.partialMean B D T f g := by sorry

end Singularity

end New.Space.Splitting
