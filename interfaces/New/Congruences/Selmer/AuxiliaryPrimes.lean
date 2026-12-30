import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Global.ExistenceTheorem
import Lib.General.NumberTheory.FrobeniusOrbits

noncomputable section

namespace New

structure Selmer.AuxPrimeData (E : Type*) [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (q : ℕ) where

  place : ClosurePlace

  tameGenerator : Gal(Ω/E)

  frob : Gal(Ω/E)

  character : Gal(Ω/E) →* Multiplicative (ZMod q)

structure IsAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (T : Set (FinPlace E))
    (P : FinPlace E) {q : ℕ} (l : Selmer.AuxPrimeData E q) :
      Prop extends IsFromU1 T {P} l.character where

  norm_modEq : P.q ≡ 1 [MOD q]

  isPlaceOver : IsPlaceOver l.place P

  isFrob : IsFrob l.place P.q l.frob

  notMem : P ∉ T

  star_ne : star P ≠ P

  tame_gen :
      l.tameGenerator ∈ inertiaGroup Gal(Ω/E) l.place ∧
      l.character l.tameGenerator = Multiplicative.ofAdd 1 ∧
      isPlaceOver.tameGenerator = l.tameGenerator

@[grind]
def IsAuxiliary {E : Type*} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S I : Finset (FinPlace E)) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ v.q.Prime ∧ star v ∉ I ∧ star v ∉ S

end New

section AnticyclotomicChar

open NeZero Nat Subgroup QuotientGroup MonoidHom Valued Multiplicative
open scoped Pointwise

lemma New.Selmer.exists_discreteLog {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hp : P.q.Prime) (hk : P.q = 1 + q * k) {u : (LocField P)ˣ}
    (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    ∃ lg : (LocField P)ˣ →* Multiplicative (ZMod q),
      lg u = ofAdd 1 ∧
      (∀ t : (LocField P)ˣ, v (t.val - 1) < 1 → lg t = 1) ∧
      ∀ t : (LocField P)ˣ, v ((t ^ k).val - 1) < 1 → lg t = 1 := by sorry

lemma New.Selmer.valuation_pow_sub_one_lt_one_of_isFrob {E : Type*} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {A : ClosurePlace} {P : FinPlace E} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    {n k : ℕ} [NeZero n] (hk : P.q = 1 + n * k) {T : Set (FinPlace E)} (hPT : P ∉ T) {u : Eˣ}
    (hu : u ∈ T.unit E) {y : Ω} (hy : y ^ n = algebraMap E Ω u) (hy_fix : σ • y = y) :
    v ((ideleAt P (principalIdele u) ^ k).val - 1) < 1 := by sorry

lemma New.Selmer.exists_ideleClassChar_of_local {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {P : FinPlace E}
    {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_cont : Continuous lg) (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    ∃ θ : (𝔸f E)ˣ →* C,
      Continuous θ ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      ∀ a ∈ idelesUnitOff T, θ a = lg (ideleAt P a) := by sorry

lemma New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {q k : ℕ} [NeZero q] {T : Set (FinPlace E)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {s : Finset (Additive (T.unit E))}
    (hs : Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤) {P : FinPlace E}
    (hp : P.q.Prime) (hk : P.q = 1 + q * k) (hPT : P ∉ T) (hP_ne_star : star P ≠ P)
    {A : ClosurePlace} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    (h_fix : ∀ u ∈ s, ∃ y : Ω, y ^ q = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • y = y) :
    ∃ (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)),
      Continuous χ ∧
      χ hA.tameGenerator = ofAdd 1 ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      (∀ a ∈ idelesUnitOff T, v ((ideleAt P a).val - 1) < 1 → θ a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = θ (x / star x) := by sorry

lemma New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {q : ℕ} [NeZero q] {T R : Set (FinPlace E)} (hRT : ∀ w ∈ R, w ∉ T)
    (hq : ∀ (w : FinPlace E) (A : ClosurePlace), w ∉ T → IsPlaceOver A w → A (q : Ω) = 1)
    {y : E → Ω} (hy : ∀ x : E, y x ^ q = algebraMap E Ω x) (s : Finset (Additive (T.unit E)))
    {z : Gal(Ω/E)} (hz_mem : z ∈ normalClosure (inertiaAbove R)) :
    z ∈ (cyclotomicCharMod Ω q).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ)) := by sorry

lemma New.Selmer.exists_isAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ℓ : ℕ}
    [ThePrime ℓ] (N : ℕ) (S : Finset (FinPlace E)) {R : Set (FinPlace E)} (hR_fin : R.Finite)
    {z : Gal(Ω/E)} {W : Set Gal(Ω/E)}
    (hz_mem : z ∈ normalClosure (inertiaAbove (R \ (Set.conjClosure S ∪ placesDividing E ℓ))))
    (hW : W ∈ nhds z) :
    ∃ P : FinPlace E, P ∉ R.conjClosure ∧
      P.q.Prime ∧
      ∃ auxData : AuxPrimeData E (ℓ ^ N),

        auxData.frob ∈ W ∧ auxData.character auxData.frob = 1 ∧

        ∀ T : Set (FinPlace E), T ⊆ ↑S ∪ placesDividing E ℓ → IsAuxPrimeDataAt T P auxData := by sorry

end AnticyclotomicChar

namespace New.Selmer

open IsDiscreteValuationRing Module Fintype Matrix.Module

open scoped Classical in

@[grind] def unionWithConj {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S J : Finset (FinPlace E)) :
    Finset (FinPlace E) :=
  S ∪ (J ∪ J.image star)

@[simps] def pointChar {G O σ : Type} [CommRing O] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q]
    (h : σ → G →* Multiplicative (ZMod q)) (y : σ → O) (hy : ∀ j : σ, y j ^ q = 1) : G →* O where
  toFun g := ∏ j : σ, y j ^ (h j g).toAdd.val
  map_one' := by simp
  map_mul' := by simp [ZMod.val_add, ← pow_eq_pow_mod, hy, pow_add, Finset.prod_mul_distrib]

def reduceModPow {G O n : Type} [CommRing O] [Fintype n] [DecidableEq n] [Monoid G] (l M : ℕ)
    (ρ : G →* Matrix n n O) : G →* Matrix n n (QuotSpan (l ^ M : O)) :=
  (algebraMap O (QuotSpan (l ^ M : O))).mapMatrix.toMonoidHom.comp ρ

open scoped Classical in

structure IsTiedPrimes (ℓ : ℕ) {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
    (S₀ : Finset (FinPlace E)) (U : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) (N : ℕ)
    (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : Prop where

  auxiliary : IsAuxiliary S₀ J

  first_mem : P₀ ∈ J

  isAuxPrimeDataAt : ∀ v ∈ J, IsAuxPrimeDataAt (placesDividing E ℓ) v (x v).1

  char_frob_eq_ite : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J,
    (x w).1.character (x v).1.frob = if w = P₀ then Multiplicative.ofAdd 1 else 1

  first_frob_mem : (x P₀).1.frob ∈ W

  first_slope : (x P₀).2 = 0

  notMem_placesDividing : ∀ v : FinPlace E, v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀ → v ∉ placesDividing E P₀.q

  frob_of_slope_ne_zero : ∀ v ∈ J, ∀ i : ι,
    (x v).2 i ≠ 0 → U i (x v).1.frob ∧ U i (conjGal (x v).1.frob)⁻¹

lemma IsTiedPrimes.apply_idOrConjInv_of_slope_ne_zero {ℓ : ℕ} {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] {S₀ : Finset (FinPlace E)} {U : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} (hJ : IsTiedPrimes ℓ S₀ U W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) {i : ι} (h_slope : (x v).2 i ≠ 0) (b : Bool) :
    U i (idOrConjInv b (x v).1.frob) := by sorry

def tieRelations {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [DecidableEq n] {q : ℕ}
    (J : Finset (FinPlace E)) (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) :
    Set (Gal(Ω/E) →₀ Matrix n n O) :=
  Set.range fun p : J × Bool ↦
    Finsupp.single (idOrConjInv p.2 (x p.1).1.tameGenerator) 1 -
      Finsupp.single (idOrConjInv p.2 (x p.1).1.frob) ((x p.1).2 i • 1)

lemma idOrConjInv_mem_inertiaAbove {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {A : ClosurePlace}
    {P : FinPlace E} {S : Set (FinPlace E)} {τ : Gal(Ω/E)} (hA : IsPlaceOver A P)
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) A) (hS : P ∈ S ∧ star P ∈ S) (b : Bool) :
    idOrConjInv b τ ∈ inertiaAbove S := by sorry

end New.Selmer

end
