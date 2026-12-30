import Lib.GaloisRep.LocalGlobal.LabelCompatibility
import Lib.GaloisRep.Main.DivisibleSelmerModules
import New.Congruences.LocalLoss.Basic
import New.OneLift.TestedForms
import New.UpperBound.Objects.Rows

noncomputable section

namespace New.Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

noncomputable instance : CMFieldWithRoot5040 D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

lemma _root_.New.Data.algebraMap_mem_cycloField (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cyclotomicConductor := by sorry

abbrev AbsGal : Type := Gal(Ω/D.E)

def placesAboveM : Set (FinPlace D.E) :=
  {v : FinPlace D.E | ∃ i : Fin 2, ↑(D.levelPrime i) ∈ v.asIdeal}

noncomputable def badPlaces : Finset (FinPlace D.E) :=
  (finite_natCast_mem (K := D.E) (ℓ * (D.M * D.N))).toFinset

lemma placesDividing_union_subset_badPlaces :
    placesDividing D.E ℓ ∪ placesAboveM D ⊆ badPlaces D ℓ := by sorry

variable {D ℓ}

lemma _root_.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D := by sorry

@[simp, grind =]
lemma star_mem_placesAboveM {v : FinPlace D.E} : star v ∈ placesAboveM D ↔ v ∈ placesAboveM D := by sorry

lemma norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl ℓ} {N : ℕ} :
    x ^ N = 1 → y ^ N = 1 → x ≠ y → ‖(N : PadicAlgCl ℓ)‖ ≤ ‖x - y‖ := by sorry

@[fun_prop]
lemma continuous_cyclotomicInv : Continuous (cyclotomicInv ℓ D.E (PadicAlgCl ℓ)) := by sorry

lemma cyclotomicInv_frob (x : FrobeniusDatum D.E) (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x.frob = x.place.q := by sorry

variable [PadicIso ℓ]

noncomputable def _root_.New.Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom (PadicAlgCl ℓ)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

lemma avatar_conjGal_mul_frob {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (x : FrobeniusDatum D.E) (hψ : ψ x.place = 1) (hψ_star : ψ (star x.place) = 1)
    (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by sorry

lemma avatar_conjGal_mul_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (g : Gal(Ω/D.E)) :
    (ha.toAlgebraic k j).avatar (conjGal g) * (ha.toAlgebraic k j).avatar g =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ g ^ (2 * j - k) := by sorry

lemma isLabelledAt_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    {w : FinPlace D.E} {A : ClosurePlace} {f : ℕ} (hψ_star : ψ (star w) = 1) (hw : w.IsSplit) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    IsLabelledAt A T f (PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A)
      (X - C (charName T (ψ w)).val) := by sorry

end New.Selmer

lemma New.Data.TameChar.tamePart_eq_one_of_isChosen {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    {v : FinPlace D.E} (hv : D.IsChosen v) : ϑ.tamePart v = 1 := by sorry

lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by sorry

lemma New.Selmer.isChosen_chosenPlace {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) :
    D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) ∧
    ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace i) = 1 ∧
    (D.levelPlaces ϑ).chosenPlace i ∈ placesAboveM D := by sorry

namespace New.Selmer

section RowColumnDefs

open Fintype GaloisRep Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

structure IsConjSelfDual : Prop where

  continuous : Continuous R

  nondeg : IsTraceNondeg R

  trace_conj (g : Gal(Ω/D.E)) :
      (R (conjGal g)).1.trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (t - 1) * (R g⁻¹).1.trace

variable (ℓ D) in

noncomputable def twistError : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

noncomputable def selmerCocycles {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O)
    (Q : Finset (FinPlace D.E)) (m : ℕ)
    (γ : AbsGal D) : Submodule O (AbsGal D → n → QuotSpan (ℓ ^ m : ↑O)) :=
  selmerModule ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q) (crysRelations ρ)
    (QuotSpan (ℓ ^ m : ↑O)) ⊓ (LinearMap.proj γ).ker

section SelmerLength

variable (γ : AbsGal D) (ζ : intQpBar ℓ)

structure IsTwistedLattice {O : CoeffRing ℓ} (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O)
    (ζ' : ↑O) : Prop where

  scalar_eq : ζ'.1 = ζ

  isLatticeIn : IsLatticeIn R u

  twist_eq (g : AbsGal D) : ψ' g = ψ g

  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1

  isUnit_sub_one : IsUnit (ζ' - 1)

  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ

variable {ψ R γ ζ} in
omit [PadicIso ℓ] in

lemma IsTwistedLattice.cyclotomicChar_eq_one {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}
    {ψ' : AbsGal D →* O} {ζ' : ↑O} (h : IsTwistedLattice ψ R γ ζ u ψ' ζ') :
    cyclotomicChar Ω ℓ γ = 1 := by sorry

def HasTwistedLattice : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ'

end SelmerLength

noncomputable def crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}
    (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (γ : AbsGal D) : ℕ∞ :=
  divisibleSelmerLength ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

def HasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E n) (Q : Finset (FinPlace D.E)) (γ : AbsGal D)
    (ζ : intQpBar ℓ) (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q γ) ≤ sel

omit [PadicIso ℓ] in

lemma length_selmerCocycles_le_crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (M : ℕ)
    (γ : AbsGal D) :
    Module.length O (selmerCocycles ρ Q M γ) ≤ crystallineSelmerLength ρ Q γ := by sorry

omit [PadicIso ℓ] in

lemma HasDivisibleSelmerLengthLe.hasTwistedLattice {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel) :
    HasTwistedLattice ψ R γ ζ := by sorry

omit [PadicIso ℓ] in

lemma HasDivisibleSelmerLengthLe.mono {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel sel' : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel)
    (h_le : sel ≤ sel') : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel' := by sorry

variable (D)

structure IsConjSelfDualOfLevel : Prop extends IsConjSelfDual t R where

  local_conditions : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v →
    IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveM D → GaloisRep.IsGoodAt R A)

structure IsMainSummandLike : Prop extends IsConjSelfDualOfLevel D t J ∅ R,
  IsMainSummandWeights D (card n) t J where

  inertia_above_M : ∀ v ∈ placesAboveM D \ placesDividing D.E ℓ,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v), ∃ (γ : inertiaGroup Gal(Ω/D.E) A) (N : ℕ),
    (D.IsChosen v → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/D.E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder

  span_eq_top : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤

  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1

  exists_scalar_inertia :
      ∃ᵉ (γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ)) (y : PadicAlgCl ℓ),
        (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Icc 1 (4 * card n + 2)), ‖y ^ (ℓ ^ a * j) - 1‖ = 1

variable {D t J R}

theorem IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one
    (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      Submodule.span O (Set.range u) = ⊤ ∧
      ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1 := by sorry

theorem IsMainSummandLike.eventually_eq_bot_or_eq_top (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      ∀ (k : Type) [Field k] (f : O →+* k) (U : Submodule k (n → k)),
        (∀ g : Gal(Ω/D.E), ∀ v ∈ U, ((u g).map f).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤ := by sorry

theorem IsMainSummandLike.eventually_lattice_unique {ℓ : ℕ} [ThePrime ℓ] {P : Parameters}
    {D : Data P} [PadicIso ℓ] {n : Type} [Fintype n] [DecidableEq n] {t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E n} (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ (u u' : Gal(Ω/D.E) →* Matrix n n O) (Q Q' : GL n (PadicAlgCl ℓ)),
        (∀ g : Gal(Ω/D.E), (Q⁻¹ * R g * Q).val = (u g).map O.val.val) →
        (∀ g : Gal(Ω/D.E), (Q'⁻¹ * R g * Q').val = (u' g).map O.val.val) →
        ∃ (α : (PadicAlgCl ℓ)ˣ) (k : GL n O), Q'.val = α.val • (Q.val * k.val.map O.val.val) := by sorry

end RowColumnDefs

section AptTupleDefs

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

abbrev normalizingAvatar (O : DescentPair D.E r n) : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

omit [DecidableEq n] in

lemma normalizingAvatar_eq_of_isFrob_inv {O : DescentPair D.E r n} {w : FinPlace D.E}
    {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal) (d : ℕ) {s : AbsGal D}
    (hs : IsFrob A (w.q ^ d) s⁻¹) :
    normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d := by sorry

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E m)

abbrev normalisedRep (R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)) : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ) :=
  twistByChar (m := n) (normalizingAvatar O) R

def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).1

structure IsLiftSetting (ϑ : D.Twist) where

  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ

  exists_tamePart_eq_chiMLocal_zpow_mul : ∃ j ∈ Icc 1 D.m,
    O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

  odd : Odd (card r) ∧ Odd O.rankDiff

  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t

  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)

  exists_primitive_or_one (k : Fin 2) : ∃ i : O.ChosenIndex,
    ↑(D.levelPrime k) ∈ (O.chosenPlace i).1 ∧
    (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)

  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

open scoped Classical in

abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

def HasLiftTrace (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E m) (t : ℕ)
    (u : GalRep ℓ D.E n) : Prop :=
  ∀ g : AbsGal D, (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e

def IsMainSummand (z : FinPlace D.E → ℕ → ℂ) (R : GalRep ℓ D.E r) : Prop :=

  (∃ τ : (D.E →+* ℂ) → Multiset ℤ, IsMainSummandLike D O.rankDiff τ R) ∧

  ∀ {ϑ : D.TameChar} {V : DescentPair D.E r n} {y : V.FormV} {H : FinPlace D.E → ℂ[X]}
    {S : GalRep ℓ D.E n},
    V.u1Char = O.u1Char * ϑ.toAutChar → V.HasLiftHeckePolynomial y z → IsEigenform y H →
      Attached H S → HasLiftTrace ϑ.invAvatar R V.rankDiff (normalisedRep V S)

structure IsRepOfType extends IsConjSelfDualOfLevel (n := m) D k J S R where

  labelled ⦃i : O.ChosenIndex⦄ ⦃A : ClosurePlace⦄ :
      IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
        (PolyKillsAt R A) (c i)

end AptTupleDefs

section AptTuples

open Fintype GaloisRep Gf Module.End LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

lemma IsLiftSetting.card_le (hc : IsLiftSetting O c ϑ) : card n ≤ 2 * D.n D.m := by sorry

lemma IsLiftSetting.isChosen_chosenPlace (hc : IsLiftSetting O c ϑ) (i : O.ChosenIndex) :
    D.IsChosen (O.chosenPlace i) := by sorry

open scoped Classical in

lemma IsLiftSetting.isSymmetric_typeProjection [DecidableEq n] : (typeProjection O c).IsSymmetric := by sorry

open scoped Classical in

lemma IsLiftSetting.typeProjection_eq_self_of_mem_range [DecidableEq n] {y : O.FormV}
    (hy : y ∈ (typeProjection O c).range) : typeProjection O c y = y := by sorry

end Labels

lemma IsLiftSetting.range_typeProjection_mem_invtSubmodule {O : DescentPair D.E r n}
    {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} [DecidableEq n]
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_places : w ∉ O.places.conjClosure) (x : ℂ) :
    (typeProjection O c).range ∈ (O.heckePolyOnForms hw hw_places x).invtSubmodule := by sorry

lemma frequently_isSplit_notMem_places (O : DescentPair D.E r n) :
    ∃ᶠ w : FinPlace D.E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by sorry

end AptTuples

end New.Selmer

end
