import Lib.ClassField.LocalDuality.CrystallineDuality
import Lib.PadicHodge.ArtinSchreierSequence
import Lib.PadicHodge.Kisin.KummerChartDeRham

noncomputable section

namespace New.Lift

open Period WittVector Submodule Set FrobGroup Module Fintype Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

instance : SMulCommClass ℤ_[p] Ainf WittCFlat := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.Modules.1582096365._hygCtx._hyg.5"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def saturateBy (M : Submonoid R) (P : Submodule R X) : Submodule R X :=

  ((torsion' R (X ⧸ P) M).comap P.mkQ).copy {x : X | ∃ r ∈ M, r • x ∈ P}
    (by simp [← Quotient.mk_smul])

lemma mem_saturateBy_of_mem {M : Submonoid R} {x : X} (hx : x ∈ Q) : x ∈ saturateBy M Q := by sorry

lemma mem_saturateBy_of_smul {M : Submonoid R} {r s : R} {x : X} (hrs : r ∣ s) (hs : s ∈ M)
    (hx : r • x ∈ saturateBy M Q) : x ∈ saturateBy M Q := by sorry

@[elab_as_elim]
lemma saturateBy_induction {ι : Sort*} {x : X} {f : ι → R} {C : X → Prop}
    (hx : x ∈ saturateBy (Submonoid.closure (range f)) Q) (h₀ : ∀ x ∈ Q, C x)
    (h₁ : ∀ (a : ι) (x : X), C (f a • x) → C x) : C x := by sorry

namespace KummerChart

def Letter : Type := (flatFq k.f)ˣ
  deriving CommGroup, Finite, IsCyclic

instance : Fintype Letter := .ofFinite _

instance : Invertible (card Letter : ℤ_[p]) :=
  IsUnit.invertible <| .of_map PadicInt.toZMod _ <| by
    simp [↓card_eq_nat_card, Letter, Nat.card_units, NeZero.pos, ZMod.natCast_self]

def letterFrob : Equiv.Perm Letter :=
  (Units.mapEquiv (frobeniusEquiv (flatFq k.f) p).toMulEquiv).toEquiv

def letterTeich : Letter →* k.S :=
  (algebraMap (WittFq k.f) k.S).toMonoidHom.comp ((teichmuller p).comp (Units.coeHom (flatFq k.f)))

abbrev LetterRoot (O : Type*) [Monoid O] : Type _ := {ζ : O // ζ ^ Nat.card Letter = 1}

structure Coeffs where

  (O : Type)

  [commRing : CommRing O]

  [padicIntegerRing : PadicIntegerRing O p]

  ζ : LetterRoot O

attribute [instance] Coeffs.commRing Coeffs.padicIntegerRing

instance : CoeSort Coeffs Type := ⟨Coeffs.O⟩

structure JumpLattice (O : Coeffs) extends toGalLattice : GalLattice O Γ where

  jumpSet : Letter → Finset ℤ

  embJumps : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ

  inClass : InClass (Filter.map k.subgroup.subtype ⊤) ⊥ embJumps toGalLattice

  embJumps_subset {g : O →ₐ[ℤ_[p]] ℂ_[p]} {i : Letter} :
      g O.ζ = (theta (k.letterTeich i)).1 → embJumps g ⊆ jumpSet i

variable {k} {O : Coeffs} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

@[simp]
abbrev Letter.stepBack : Letter := (k.letterFrob ^ a)⁻¹ i

@[grind]
def stdOrders : ℤ := if a < l then 0 else -u

namespace JumpLattice

abbrev Ambient : Type := DiagTensor (Rep.of (overZp L.ρ))

abbrev wittMap (F : L.Carrier →ₗ[O] L'.Carrier) : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  DiagTensor.map F

def ainfLattice : Submodule Ainf L.Ambient := span Ainf (M := L.Ambient) (range (DiagTensor.mk 1))

abbrev Functional : Type := L.Ambient →ₗ[Ainf] BdR

def forms : Set L.Functional :=
  {μ : L.Functional | ∀ (t : L.Carrier) (g : k.subgroup),
    μ (DiagTensor.mk 1 (L.ρ g t)) = toGp g.val • μ (DiagTensor.mk 1 t)}

lemma frobGroup_smul_smul (m : FrobGroup Γ) (r : Ainf) (x : L.Ambient) :
    m • r • x = (m • r) • m • x := by sorry

@[simps]
def semilinearAct (m : FrobGroup Γ) :
    L.Ambient →ₛₗ[MulSemiringAction.toRingHom (FrobGroup Γ) Ainf m] L.Ambient where
  toFun x := m • x
  map_add' := smul_add m
  map_smul' := frobGroup_smul_smul m

def kisinAinf : Submodule Ainf L.Ambient :=
  saturateBy (Submonoid.powers tau) L.ainfLattice ⊓
    { carrier := {x : Ambient | ∀ n : ℕ, ∀ μ ∈ L.forms, μ (φ ^ (n + 1) • x) ∈ hodgeFil 0}
      add_mem' := by aesop
      zero_mem' := by simp
      smul_mem' := by simp_all [frobGroup_smul_smul, smul_of_tower_mem] }

def crysForms : Set L.Functional :=
  {μ ∈ L.forms | ∃ l : L.Carrier →ₗ[ℤ_[p]] Bmax, ∀ t : Rep.of (overZp L.ρ),
    μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t)}

def valueFieldPoints (Q : Submodule Ainf L.Ambient) : Submodule k.S L.Ambient where
  carrier := {x ∈ Q | ∀ μ ∈ L.forms, μ x ∈ valueField 0}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' s x hx := by
    obtain ⟨hx_mem, hx_val⟩ := hx
    refine ⟨smul_mem _ _ hx_mem, fun μ hμ ↦ ?_⟩

    simpa [phiInvToBdR, smul_def', IsScalarTower.algebraMap_apply k.S Ainf BdR] using
      mul_mem (phiInvToBdR_mem_valueField s) (hx_val μ hμ)

abbrev kisinModule : Submodule k.S L.Ambient := valueFieldPoints L.kisinAinf

def frobKisinAinf : Submodule Ainf L.Ambient := L.kisinAinf.comap (semilinearAct (φ ^ l)⁻¹)

def kisinLocAinf : Submodule Ainf L.Ambient :=
  saturateBy (Submonoid.closure (range fun a ↦ (k.frobE a).1)) L.kisinAinf

def kisinLoc : Submodule k.S L.Ambient := L.valueFieldPoints kisinLocAinf

abbrev Hom : Type := L.ρ.IntertwiningMap L'.ρ

abbrev Hom.wittMap {L' : JumpLattice O} (F : L.Hom L') : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  L.wittMap L' F.toLinearMap

def mulZeta : L.Hom L := ⟨LinearMap.lsmul O L.Carrier O.ζ, by aesop⟩

def letterOp : L.Ambient →ₗ[WittCFlat] L.Ambient := k.letterTeich i⁻¹ • L.mulZeta.wittMap

def letterPart : Submodule Ainf L.Ambient := (L.letterOp i - 1).ker.restrictScalars Ainf

def letterProj : L.Ambient →ₗ[WittCFlat] L.Ambient :=
  ⅟(card Letter : ℤ_[p]) • ∑ n ∈ Finset.range (card Letter), L.letterOp i ^ n

def formsOfType : Set L.Functional :=
  {μ ∈ L.forms | ∀ t : Rep.of (overZp L.ρ), μ (L.letterProj i (DiagTensor.mk 1 t)) ∈ hodgeFil (-u)}

open scoped Classical in

abbrev jumpMultiplicity : ℕ :=
  ∑ γ : O.O →ₐ[ℤ_[p]] ℂ_[p] with γ O.ζ = ↑(theta (k.letterTeich i)), jump L.ρ γ u

abbrev fracSpan : Submodule Ainf L.Ambient := saturateBy (nonZeroDivisors Ainf) L.ainfLattice

def jumpBound : ℕ :=
  sInf {a : ℕ | ∀ u : ℤ,
    jump ((overZp L.ρ).comp k.subgroup.subtype) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -a ≤ u ∧ u ≤ a}

def valueAt (μ : L.Functional) : L.Ambient →ₛₗ[phiInvToBdR a] BdR where
  toAddHom := μ.toAddHom.comp (semilinearAct (φ ^ a)⁻¹).toAddHom
  map_smul' := by simp [phiInvToBdR, smul_def']

end JumpLattice

end KummerChart

end New.Lift

namespace New.Lift.KummerChart.JumpLattice

open Period WittVector Submodule Set FrobGroup Module RingHom Finset Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

@[simp] lemma Hom.wittMap_smul (x : L.Ambient) : F.wittMap (m • x) = m • F.wittMap x := by sorry

lemma wittMap_mem_ainfLattice (F : L.Carrier →ₗ[O.O] L'.Carrier) :
    x ∈ L.ainfLattice → L.wittMap L' F x ∈ L'.ainfLattice := by sorry

lemma Hom.comp_wittMap_mem_forms {μ : L'.Functional} :
    μ ∈ L'.forms → μ ∘ₗ F.wittMap ∈ L.forms := by sorry

lemma Hom.wittMap_mem_kisinAinf : x ∈ L.kisinAinf → F.wittMap x ∈ L'.kisinAinf := by sorry

lemma Hom.wittMap_mem_kisinModule (hx : x ∈ L.kisinModule) : F.wittMap x ∈ L'.kisinModule := by sorry

lemma Hom.wittMap_mem_frobKisinAinf :
    x ∈ L.frobKisinAinf l → F.wittMap x ∈ L'.frobKisinAinf l := by sorry

@[simp]
lemma letterOp_pow_mk (n : ℕ) (a : WittCFlat) (t : Rep.of (overZp L.ρ)) :
    (L.letterOp i ^ n) (no_index (DiagTensor.mk a t)) =
      k.letterTeich i⁻¹ ^ n • .mk a (O.ζ.val ^ n • t) := by sorry

lemma mem_letterPart_iff_mulZeta :
    x ∈ letterPart i ↔ L.mulZeta.wittMap x = k.letterTeich i • x := by sorry

lemma smul_eq_val_smul (s : k.S) : s • x = s.val • x := by sorry

@[simp] lemma Hom.wittMap_letterProj (x : L.Ambient) :
    F.wittMap (L.letterProj i x) = L'.letterProj i (F.wittMap x) := by sorry

lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by sorry

lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by sorry

lemma phi_pow_smul_letterTeich :
    φ ^ l • (k.letterTeich i⁻¹).val = k.letterTeich ((k.letterFrob ^ l) i)⁻¹ := by sorry

lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by sorry

lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by sorry

lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i := by sorry

lemma phi_pow_smul_mem_letterPart_iff :
    φ ^ a • x ∈ letterPart i ↔ x ∈ letterPart (i.stepBack a) := by sorry

lemma frobKisinAinf_zero : L.frobKisinAinf 0 = L.kisinAinf := by sorry

lemma frobEUnit_pow_smul (n : ℕ) : k.frobEUnit a ^ n • x = (k.frobE a).val ^ n • x := by sorry

omit Γ in

lemma finrank_wittFq {f : ℕ+} : Module.finrank ℤ_[p] (WittFq f) = f := by sorry

lemma zTauUnit_smul : k.zTauUnit • x = k.zTau • x := by sorry

@[simp]
lemma frobEUnit_smul : k.frobEUnit a • x = (k.frobE a).val • x := by sorry

noncomputable def basisValues : L.Functional →ₗ[BdR] Fin (Module.finrank ℤ_[p] L.Carrier) → BdR :=
  LinearMap.pi fun l ↦ LinearMap.applyₗ' BdR
    (DiagTensor.mk 1 (finBasis ℤ_[p] (Rep.of (overZp L.ρ)) l))

lemma ainfLattice_eq_span_basis :
    L.ainfLattice = span Ainf
      (Set.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p] (Rep.of (overZp L.ρ)))) := by sorry

lemma apply_eq_of_mem_fracSpan (f f' : L.Functional) (h_values : basisValues f = basisValues f') :
    x ∈ L.fracSpan → f x = f' x := by sorry

@[simp]
lemma inr_smul {r : Ainf} (g : Γ) : inr g • r = toGp g • r := by sorry

@[simps]
noncomputable def conjForm (μ : L.Functional) (g : Γ) : L.Functional :=
  ⟨⟨fun x ↦ (toGp g)⁻¹ • μ (inr g • x), by simp⟩, by simp [smul_distrib_smul]⟩

lemma form_gal_smul (hμ : μ ∈ L.forms) (hx : x ∈ L.fracSpan) : μ (g • x) = g • μ x := by sorry

lemma smul_mem_ainfLattice : x ∈ L.ainfLattice → m • x ∈ L.ainfLattice := by sorry

lemma smul_mem_fracSpan : x ∈ L.fracSpan → m • x ∈ L.fracSpan := by sorry

lemma valueAt_frobEUnit_zpow_smul :
    ∀ x : L.Ambient,
      valueAt a μ (k.frobEUnit b ^ n • x) = phiInvToBdR a (k.frobE b) ^ n * valueAt a μ x := by sorry

lemma mk_one_mem_ainfLattice (t : Rep.of (overZp L.ρ)) : no_index (.mk 1 t) ∈ L.ainfLattice := by sorry

lemma letterProj_mk_mem_ainfLattice (t : Rep.of (overZp L.ρ)) :
    L.letterProj i (DiagTensor.mk 1 t) ∈ L.ainfLattice := by sorry

lemma comp_letterProj_mem_forms (h : μ ∈ L.forms) : μ ∘ₗ L.letterProj i ∈ L.forms := by sorry

lemma valueAt_comp_wittMap {μ : L'.Ambient →ₗ[Ainf] BdR} :
    valueAt a (μ ∘ₗ F.wittMap) x = valueAt a μ (F.wittMap x) := by sorry

lemma sum_letterProj (x : L.Ambient) : ∑ i : Letter, L.letterProj i x = x := by sorry

lemma exists_span_formsOfType_mod_pred (i : Letter) (u : ℤ) :
    ∃ r ≤ L.jumpMultiplicity i u, ∃ ν : Fin r → L.formsOfType i u, ∀ μ ∈ L.formsOfType i u,
      ∃ c : Fin r → PadicAlgCl p,
      μ - ∑ m : Fin r, c m • (ν m).val ∈ formsOfType i (u - 1) := by sorry

lemma formsOfType_subset_pred_of_notMem (h : n ∉ L.jumpSet i) :
    L.formsOfType i n ⊆ L.formsOfType i (n - 1) := by sorry

end New.Lift.KummerChart.JumpLattice

end
