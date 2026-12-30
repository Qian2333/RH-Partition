import Lib.Weil.MixedModel.NamedData

noncomputable section

namespace New

section PairDefs

open Matrix Kronecker WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {m m' R : Type*}
  (a b : AutChar E)

abbrev homSigns (s : n → ℤˣ) (s' : n' → ℤˣ) : n' × n → ℤˣ := pairSign 1 s' s

def matrixToVec (x : Matrix m' m R) (p : m' × m) : R := x p.1 p.2

def vecToMatrix (y : m' × m → R) : Matrix m' m R := of fun i j ↦ y (i, j)

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

omit [Fintype n] [Fintype n'] [NumberField.IsCMField E] in

@[simp]
lemma stdForm_homSigns : stdForm E (homSigns s s') = stdForm E s' ⊗ₖ (stdForm E s)ᵀ := by sorry

def G.onHom : G E s × G E s' →* G E (homSigns s s') :=
  toUnitary.symm.toMonoidHom.comp
    ((U.kroneckerHom stdForm_mul_self stdForm_homSigns).comp
      (toUnitary.toMonoidHom.prodMap toUnitary.toMonoidHom))

def G.det : G E s →* unitary (𝔸 E) :=
  (U.det (isUnit_stdForm.map detMonoidHom)).comp (toUnitary : G E s ≃* U (stdForm E s)).toMonoidHom

@[simp]
abbrev detFin (s : n → ℤˣ) (g : Gf E n) : unitary (𝔸 E) := G.det (s := s) (1, g)

end

@[simps -isSimp J]
def Space.hom : Space E (n' × n) (homSigns s s') where
  J := T.J ⊗ₖ S.J⁻¹ᵀ
  x :=
    { val := T.x ⊗ₖ S.x⁻¹.1ᵀ
      inv := ↑T.x⁻¹ ⊗ₖ S.xᵀ
      val_inv := by simp [← mul_kronecker_mul, ← transpose_mul]
      inv_val := by simp [← mul_kronecker_mul, ← transpose_mul] }

  gram_point := by
    simp [gram_point, map_J_inv, map_kronecker, conjTranspose_nonsing_inv, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, transpose_map, ← mul_kronecker_mul,
      ← transpose_mul]

def WeilData.upsilonU1 : AutChar E :=
  ⟨υ.1.comp ⟨Unitary.toUnits, Continuous.of_coeHom_comp (by fun_prop)⟩, fun _ hx ↦ υ.2 _ hx⟩

lemma WeilData.upsilonU1_apply (u : unitary (𝔸 E)) :
    upsilonU1.val u = υ.val (Unitary.toUnits u) := by sorry

def AutChar.spaceChar (k : ℕ) : HeckeChar E := a.baseChange * υ⁻¹ ^ k

def rankTwist (n : Type*) [Fintype n] : AutChar E := a * upsilonU1 ^ (Fintype.card n / 2)

def stdChar {n : Type*} [Fintype n] (s : n → ℤˣ) : AutChar E := upsilonU1 ^ Exchange.negCount s

lemma stdChar_sum {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] (s₁ : n₁ → ℤˣ) (s₂ : n₂ → ℤˣ) :
    (stdChar (s₁ ⊕ᵥ s₂) : AutChar E) = stdChar s₁ * stdChar s₂ := by sorry

lemma stdChar_neg {n : Type*} [Fintype n] (s : n → ℤˣ) :
    (stdChar (-s) : AutChar E) = (stdChar s)⁻¹ * upsilonU1 ^ Fintype.card n := by sorry

def pairChar : G E s × G E s' →* ℂ :=
  Circle.coeHom.comp ((b⁻¹.1.toMonoidHom.comp G.det).coprod (a.1.toMonoidHom.comp G.det))

def pairWeil : G E s × G E s' →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) where
  toFun p := pairChar a b p • (S.hom T).ω (G.onHom p)
  map_one' := by simp
  map_mul' := by simp [← smul_mul_smul]

def pairTheta (f : 𝒮 (S.hom T)) (p : G E s × G E s') : ℂ := (S.hom T).θ (pairWeil S T a b p f)

end PairDefs

section ModulusKernel

open NumberField Ideal Space

section

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

structure Modulus where

  ideal : Ideal (𝓞 E)

  ne_bot : ideal ≠ ⊥

  not_le_star (w : FinPlace E) : ideal ≤ w → ¬ideal ≤ star w

variable {E} (𝔪 : Modulus E)

namespace Modulus

abbrev ResidueRing : Type _ := 𝓞 E ⧸ 𝔪.ideal

instance : Fintype 𝔪.ResidueRing :=
  haveI := finiteQuotientOfFreeOfNeBot 𝔪.ideal 𝔪.ne_bot
  Fintype.ofFinite _

instance : DecidableEq 𝔪.ResidueRing := Classical.decEq _

def places : Set (FinPlace E) := {w : FinPlace E | 𝔪.ideal ≤ w}

instance : Finite 𝔪.places := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.DualPair.Defs.1708829020._hygCtx._hyg.3", "inst._@.Lib.Weil.DualPair.Defs.1708829020._hygCtx._hyg.6", "inst._@.Lib.Weil.DualPair.Defs.1708829020._hygCtx._hyg.9", "𝔪"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def reduction : Ô E →+* 𝔪.ResidueRing := (exists_reduction_and_idele_generator 𝔪.ne_bot).choose

open scoped Classical in

@[simps -isSimp]
def liftFn {n : Type*} : ((n → 𝔪.ResidueRing) → ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ where
  toFun Ψ x :=
    if h : ∀ i : n, idem 𝔪.places * x i ∈ Ô E then
      Ψ fun i ↦ 𝔪.reduction ⟨idem 𝔪.places * x i, h i⟩
    else 0
  map_add' Ψ Ψ' := by ext x; simp [dite_add_dite]
  map_smul' c Ψ := by ext x; simp [apply_dite (c * ·)]

end Modulus

end

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n n' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

def modDatum (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s')))) :
      𝒮 (S.hom T) :=
  (S.hom T).integrated v
    ((S.hom T).schrodingerOp (Modulus.places 𝔪) (𝔪.liftFn (Ψ ∘ vecToMatrix)) (S.hom T).vacElem)

def modKernel (a b : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s → G E s' → ℂ :=
  fun g h ↦
    pairTheta S T a b (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) P)) (g, h)

abbrev stdKernel (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s → G E s' → ℂ :=
  modKernel S T (stdChar s) (stdChar s') 𝔪 Ψ P

end ModulusKernel

end New

namespace New.Modulus

open NumberField Finset RingHom MeasureTheory Ideal Quotient Function Space stdLattice

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  [DecidableEq n] (𝔪 : Modulus E) (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E)

structure IsGenerator (𝔪 : Modulus E) (t : (𝔸f E)ˣ) : Prop where

  mem : t.val ∈ Ô E

  apply_of_notMem (w : FinPlace E) (hw : w ∉ 𝔪.places) : t.val w = 1

  reduction_eq_zero_iff (x : Ô E) : 𝔪.reduction x = 0 ↔ t⁻¹.val * x ∈ Ô E

  valued_apply (w : FinPlace E) : Valued.v (t.val w) = .exp (-multiplicity w.asIdeal 𝔪.ideal)

  forall_smul_mem_iff (y : 𝔸f E) : (∀ c ∈ 𝔪.ideal, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E

lemma exists_generator : ∃ t : (𝔸f E)ˣ, 𝔪.IsGenerator t := by sorry

noncomputable def generator : (𝔸f E)ˣ := 𝔪.exists_generator.choose

lemma isGenerator_generator : 𝔪.IsGenerator 𝔪.generator := by sorry

lemma isConjDisjoint_places : 𝔪.places.IsConjDisjoint := by sorry

@[simp]
lemma reduction_algebraMap (a : 𝓞 E) : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = a := by sorry

lemma reduction_surjective : Surjective 𝔪.reduction := by sorry

lemma isValuationPair_residueRing : IsValuationPair (⊤ : Subring 𝔪.ResidueRing) := by sorry

lemma generator_mem : 𝔪.generator.val ∈ Ô E := by sorry

lemma generator_apply_of_notMem {w : FinPlace E} (hw : w ∉ 𝔪.places) : 𝔪.generator.val w = 1 := by sorry

lemma reduction_eq_zero_iff_generator_inv_mul_mem (x : Ô E) :
    𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.val * x ∈ Ô E := by sorry

lemma generator_spec :
    𝔪.generator.val ∈ Ô E ∧ (∀ w : FinPlace E, w ∉ 𝔪.places → 𝔪.generator.val w = 1) ∧
    ∀ x : Ô E, 𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.val * x ∈ Ô E := by sorry

lemma valued_generator (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    Valued.v (𝔪.generator.val w) = .exp (-multiplicity w.asIdeal 𝔪.ideal) := by sorry

lemma reduction_eq_zero_iff {z : Ô E} :
    𝔪.reduction z = 0 ↔ z ∈ 𝔪.ideal.map (algebraMap (𝓞 E) (Ô E)) := by sorry

lemma reduction_congr {x y : Ô E} (hxy : ∀ w : FinPlace E, w ∈ 𝔪.places → x.val w = y.val w) :
    𝔪.reduction x = 𝔪.reduction y := by sorry

lemma reduction_idem_mul :
    𝔪.reduction (⟨idem 𝔪.places, idem_mem_Ô 𝔪.places⟩ * x) = 𝔪.reduction x := by sorry

section

omit [DecidableEq n]

lemma liftFn_one : 𝔪.liftFn 1 = boxIndicator n 𝔪.places := by sorry

lemma liftFn_single (x₀ : n → Ô E) :
    𝔪.liftFn (Pi.single (𝔪.reduction ∘ x₀) 1) =
      cosetIndicator 𝔪.places 𝔪.generator fun i : n ↦ x₀ i := by sorry

lemma liftFn_reduction_add (F : (n → 𝔪.ResidueRing) → ℂ) (z : n → Ô E) (x : n → 𝔸f E) :
    𝔪.liftFn (fun v : n → 𝔪.ResidueRing ↦ F (𝔪.reduction ∘ z + v)) x =
      𝔪.liftFn F ((fun i : n ↦ (z i : 𝔸f E)) + x) := by sorry

end

lemma apply_reduction_eq_of_algebraMap {S : Type*} [CommRing S] {f : 𝔪.ResidueRing →+* S}
    {g : Ô E →+* S} (h_agree : ∀ a : 𝓞 E, f a = g (algebraMap (𝓞 E) (Ô E) a)) :
    f (𝔪.reduction x) = g x := by sorry

@[simp]
lemma factor_reduction {𝔫 : Modulus E} (h_le : 𝔫.ideal ≤ 𝔪.ideal) :
    factor h_le (reduction 𝔫 x) = 𝔪.reduction x := by sorry

end

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n] (𝔪 : Modulus E)
  (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E) [WeilData E]

open scoped Classical in

instance isSchwartzBruhat_liftFn : IsSchwartzBruhat 𝔪.places (𝔪.liftFn Ψ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Weil.DualPair.Defs.3863580116._hygCtx._hyg.3", "inst._@.Lib.Weil.DualPair.Defs.3863580116._hygCtx._hyg.6", "n", "inst._@.Lib.Weil.DualPair.Defs.3863580116._hygCtx._hyg.10", "inst._@.Lib.Weil.DualPair.Defs.3863580116._hygCtx._hyg.13", "𝔪", "Ψ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma localInner_liftFn (Ψ' : (n → 𝔪.ResidueRing) → ℂ) :
    localInner 𝔪.places (𝔪.liftFn Ψ) (𝔪.liftFn Ψ') =
      star Ψ ⬝ᵥ Ψ' / Fintype.card (n → 𝔪.ResidueRing) := by sorry

lemma exists_isPrimitive_addChar :
    ∃ ψ' : AddChar 𝔪.ResidueRing ℂ, ψ'.IsPrimitive ∧
      ∀ x : Ô E, ψ' (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹.val * x) := by sorry

noncomputable def primAddChar : AddChar 𝔪.ResidueRing ℂ := 𝔪.exists_isPrimitive_addChar.choose

@[simp]
lemma primAddChar_reduction :
    𝔪.primAddChar (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹ * x) := by sorry

lemma isPrimitive_primAddChar : 𝔪.primAddChar.IsPrimitive := by sorry

lemma rho_star_idem_smul_projOn {s : n → ℤˣ} (V : Space E n s) (f : 𝒮 V) (y : n → 𝔸f E) :
    V.ϱ (finVec (star (idem 𝔪.places) • y)) (V.projOn 𝔪.places f) =
      V.schrodingerOp 𝔪.places
        (fun x : n → 𝔸f E ↦ selfDualAddChar E (star y ⬝ᵥ idem 𝔪.places • x) *
          boxIndicator n 𝔪.places x) f := by sorry

lemma schrodingerOp_char_eq_translate_projOn {s : n → ℤˣ} (V : Space E n s) {f : 𝒮 V}
    (u : n → Ô E) :
    V.schrodingerOp 𝔪.places (𝔪.liftFn fun x : n → 𝔪.ResidueRing ↦
      𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ u)) f =
      V.ϱ (finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u))) (V.projOn 𝔪.places f) := by sorry

lemma schrodingerOp_single_eq_mean_translate_projOn {s : n → ℤˣ} (V : Space E n s) (f : 𝒮 V)
    (a : n → 𝔪.ResidueRing) {u : (n → 𝔪.ResidueRing) → n → Ô E}
    (hu : ∀ b : n → 𝔪.ResidueRing, 𝔪.reduction ∘ u b = b) :
    V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) f =
      ∑ b : n → 𝔪.ResidueRing, (Fintype.card (n → 𝔪.ResidueRing) : ℂ)⁻¹ • 𝔪.primAddChar (-a ⬝ᵥ b) •
        V.finHeisenbergOp (star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u b))
          (V.projOn 𝔪.places f) := by sorry

end New.Modulus

section PairRationalMaps

open Matrix Kronecker

namespace New.Space

variable {E : Type*} [Field E] [CMType E]

lemma hom_point_inv_mul_kronecker {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {V : Space E n s} (T : Space E n' s')
    {m m' : Type*} (A : Matrix n' m' E) (B : Matrix m n E) :
    (V.hom T).x⁻¹.val * (A ⊗ₖ Bᵀ).map toAdele =
      (T.x⁻¹.val * A.map toAdele) ⊗ₖ (B.map toAdele * V.x.val)ᵀ := by sorry

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}

noncomputable instance : Invertible V.J := V.isUnit_J.invertible

end New.Space

end PairRationalMaps

end
