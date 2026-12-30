import Lib.Adelic.Adeles.LocalFactors
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.Cyclotomic.Voronoi
import Lib.General.Algebra.FittingIdealsAndLengths

noncomputable section

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

class CMFieldWithRoot5040 (E : Type*) [Field E] extends EmbeddedNumberField E,
  NumberField.IsCMField E, HasPrimitiveRoot5040 E

def ellVal (x : PadicAlgCl ℓ) : ENNReal := if ‖x‖ = 0 then ⊤ else ENNReal.ofReal (-Real.logb ℓ ‖x‖)

def cmConj : Gal(Ω/ℚ) := (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose

lemma isComplexConj_cmConj : IsComplexConj cmConj := by sorry

def placesDividing (N : ℕ) : Set (FinPlace E) := {v : FinPlace E | ↑N ∈ v.asIdeal}

instance : Fintype (placesDividing E ℓ) := (finite_natCast_mem ℓ).fintype

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

@[simp]
lemma cmConj_cmConj (x : Ω) : cmConj (cmConj x) = x := by sorry

@[simp]
lemma cmConj_algebraMap (x : E) : cmConj (algebraMap E Ω x) = algebraMap E Ω (star x) := by sorry

def conjGal : Gal(Ω/E) →* Gal(Ω/E) :=
  MonoidHom.mk' (fun g ↦ { cmConj * g.restrictScalars ℚ * cmConj with commutes' := by simp })
    (by aesop)

structure IsFromU1 (S I : Set (FinPlace E)) (χ : Gal(Ω/E) →* C) where

  isLocallyConstant : IsLocallyConstant χ

  exists_ideleChar : ∃ η : (𝔸f E)ˣ →* C,
    (∀ x : Eˣ, η (principalIdele x) = 1) ∧
    (∀ a ∈ idelesUnitOff (Set.conjClosure S),
      (∀ w ∈ I \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
    ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = η (x / star x)

def twistRep (e : O →+* O') (ψ : G →* O') (ρ : G →* Matrix n n O) : G →* Matrix n n O' :=
  smulMonoidHom.comp (ψ.prod (e.mapMatrix.toMonoidHom.comp ρ))

variable (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]

def locConst [TopologicalSpace G] : Submodule O (G → B) where
  carrier := {f | IsLocallyConstant f}
  add_mem' hf hg := hf.add hg
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' c _ hf := hf.comp fun b ↦ c • b

def selmerModule : Submodule O (Gal(Ω/E) → n → B) :=
  obeying (cocycleRelations ρ ∪ (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ L) B ⊓
    locConst (n → B)

end New

namespace New.Selmer

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e ν : ℕ)

def cyclotomicInv : Gal(Ω/E) →* Λ :=
  (Units.coeHom Λ).comp (cyclotomicCharIn (Γ := Gal(Ω/E)) Λ Ω ℓ)⁻¹

def tateTwist : Gal(Ω/E) →* Matrix Unit Unit Λ :=
  (Matrix.scalar Unit).toMonoidHom.comp (cyclotomicInv ℓ E Λ ^ e)

lemma tateTwist_apply (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
    (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e : ℕ) (g : Gal(Ω/E)) :
    tateTwist ℓ E Λ e g () () = cyclotomicInv ℓ E Λ g ^ e := by sorry

def shaLocalSet : Set Gal(Ω/E) :=
  {g : Gal(Ω/E) | ∃ A : ClosurePlace, A.valuation ℓ < 1 ∧
    if e = 0 then g ∈ inertiaGroup Gal(Ω/E) A
    else g ∈ decompGroup Gal(Ω/E) A ∧ cyclotomicChar Ω ℓ g = 1}

def shaOdd : Submodule Λ (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : Λ)) where
  carrier := {z : Gal(Ω/E) → Unit → QuotSpan ((ℓ : Λ) ^ ν) | (∀ g ∈ shaLocalSet ℓ E e, z g = 0) ∧
    (e ≠ 0 → ∀ g : Gal(Ω/E), z (conjGal g) = -z g) ∧
    z ∈ selmerModule (tateTwist ℓ E Λ e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : Λ))}
  add_mem' := by
    rintro z z' ⟨hz_local, hz_odd, hz_sel⟩ ⟨hz'_local, hz'_odd, hz'_sel⟩
    exact ⟨fun g hg ↦ by simp [hz_local g hg, hz'_local g hg],
      fun he g ↦ by simp [hz_odd he g, hz'_odd he g, add_comm], add_mem hz_sel hz'_sel⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ neg_zero.symm, zero_mem _⟩
  smul_mem' := by
    rintro c z ⟨hz_local, hz_odd, hz_sel⟩
    exact ⟨fun g hg ↦ by simp [hz_local g hg], fun he g ↦ by simp [hz_odd he g],
      Submodule.smul_mem _ c hz_sel⟩

lemma mem_shaOdd {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] {Λ : Type} [CommRing Λ] [Algebra ℤ_[ℓ] Λ] {e ν : ℕ}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : Λ)} :
    z ∈ shaOdd ℓ E Λ e ν ↔
      (∀ g ∈ shaLocalSet ℓ E e, z g = 0) ∧
      (e ≠ 0 → ∀ g : Gal(Ω/E), z (conjGal g) = -z g) ∧
      z ∈ selmerModule (tateTwist ℓ E Λ e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : Λ)) := by sorry

end New.Selmer

namespace New.OddPart

section

variable {O : Type*} [CommRing O] {N : ℕ} (l e : ℕ) [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  (ψ : DirichletCharacter O N)

def _root_.New.cyclotomicPowDirichlet : Gal(Ω/ℚ) →* Oˣ :=
  cyclotomicCharIn (Γ := Gal(Ω/ℚ)) O Ω l ^ e * ψ.toUnitHom.comp (cyclotomicCharMod Ω N)

def vanishingCocycles (χ : Gal(Ω/ℚ) →* Oˣ) (B : Type*) [AddCommGroup B] [Module O B]
    (s : Set Gal(Ω/ℚ)) : Submodule O (Gal(Ω/ℚ) → B) :=
  locConst B ⊓
    { carrier := {x : Gal(Ω/ℚ) → B |
        (∀ g h : Gal(Ω/ℚ), x (g * h) = x g + (χ g).val • x h) ∧ ∀ g ∈ s, x g = 0}
      add_mem' := by simp_all [add_add_add_comm]
      zero_mem' := by simp
      smul_mem' := by simp_all [smul_comm (χ _).1] }

def inertiaOff (N l : ℕ) [NeZero N] (T : Finset Nat.Primes) : Set Gal(Ω/ℚ) :=
  {g : Gal(Ω/ℚ) | ∃ A : ClosurePlace,
    (g ∈ cycloGalGroup N ∧ A.valuation l = 1 ∧ g ∈ inertiaGroup Gal(Ω/ℚ) A) ∧
    ∀ r ∈ T, ¬A.valuation (r : Ω) < 1}

abbrev component (ν : ℕ) : Submodule O (Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)) :=
  vanishingCocycles (cyclotomicPowDirichlet l e ψ)⁻¹ (QuotSpan (l ^ ν : O))
    (insert cmConj
      (cycloGalGroup N ∩ (inertiaAbove (placesDividing ℚ l)ᶜ ∪ Selmer.shaLocalSet l ℚ 1)))

end

section LocalBasics

noncomputable abbrev galUnitsRep : Representation ℤ Gal(Ω/ℚ) (DiscreteUnits Ω) := unitsRep

noncomputable def principalUnits (B : ClosurePlace) : AddSubgroup (DiscreteUnits Ω) :=
  B.principalUnitGroup.toAddSubgroup

lemma exists_isPlaceOver_prime {q : ℕ} {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) :
    ∃ v : FinPlace ℚ,
      IsPlaceOver B v ∧ v.q = q ∧ ordRat ℚ B (DiscreteUnits.ofNeZero q NeZero.out) = 1 := by sorry

lemma decompGroup_le_cycloGalGroup {q m : ℕ} [NeZero m] {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) (hq_modEq : q ≡ 1 [MOD m]) :
    decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup m := by sorry

end LocalBasics

end New.OddPart

end
