import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
import Lib.ClassField.GreenbergWiles.SelmerLevels
import Lib.General.NumberTheory.CoefficientRings
import New.Congruences.Selmer.AuxiliaryPrimes

noncomputable section

namespace New.Selmer

section Data

open IsDiscreteValuationRing Module Matrix.Module

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

section Terms

variable {O n : Type} [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) →* Matrix n n O)

def conjDualHom (a : O) :
    Submodule O ((n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)) where
  carrier := {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a) |
    ∀ (g : Gal(Ω/E)) (u m : n → QuotSpan a),
    η (ρ g • u) m = η u ((cyclotomicCharIn O Ω ℓ (conjGal g) : O) • ρ (conjGal g)⁻¹ • m)}
  zero_mem' _ _ _ := rfl
  add_mem' {η η'} hη hη' g u m := by
    show η (ρ g • u) m + η' (ρ g • u) m = η u _ + η' u _
    rw [hη g u m, hη' g u m]
  smul_mem' t η hη g u m := by simpa [smul_comm t] using hη g u (t • m)

def congruenceTerm : ℕ∞ := ⨆ (a : O) (_ : a ≠ 0), length O (conjDualHom ℓ ρ a)

def localTerm (v : FinPlace E) : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0),
    length O (localCocycles ρ ∅ (placeOver v) (QuotSpan a)) - length O (n → QuotSpan a)

open scoped Classical in

def placeTerms (S : Finset (FinPlace E)) : ℕ∞ :=
  ∑ v ∈ S with v ∉ placesDividing E ℓ, localTerm ρ v

def firstPrimeTerms (g₀ : Gal(Ω/E)) : ℕ∞ :=
  ∑ b : Bool, addVal O (ρ (idOrConjInv b g₀) - 1).det

end Terms

structure SelmerDatum (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) (O : Type) [CommRing O]
    [PadicIntegerRing O ℓ] (n : Type) [Fintype n] [DecidableEq n] where

  nonempty : Nonempty n

  ρ : Gal(Ω/E) →* Matrix n n O

  isLocallyConstant (M : ℕ) : IsLocallyConstant (reduceModPow ℓ M ρ)

  places : Finset (FinPlace E)

  subset : places ⊆ S₀

  placesDividing_subset : placesDividing E ℓ ⊆ places

  unramified : ∀ g ∈ inertiaAbove placesᶜ, ρ g = 1

  Z (w : placesDividing E ℓ) : Submodule O (decompGroup Gal(Ω/E) (placeOver w.1) → n → O)

  finite_Z (w : placesDividing E ℓ) : Module.Finite O (Z w)

  apply_mul_of_mem_Z (w : placesDividing E ℓ) : ∀ z ∈ Z w,
    ∀ g h : decompGroup Gal(Ω/E) (placeOver w.1), z (g * h) = z g + ρ g • z h

  coboundary_mem_Z (w : placesDividing E ℓ) (b : n → O) :
    (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ ρ g • b - b) ∈ Z w

  span_range_eq_top : Submodule.span O (Set.range ρ) = ⊤

  sum_finrank_Z_le : ∑ w : placesDividing E ℓ, finrank O (Z w) ≤
    (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) * Fintype.card n

  congruenceTerm_ne_top : congruenceTerm ℓ ρ ≠ ⊤

  localTerms_ne_top : placeTerms ℓ ρ places + firstPrimeTerms ℓ ρ g₀ ≠ ⊤

  γ : Gal(Ω/E)

  ζ : O

  γ_mem_inertiaAbove : γ ∈ inertiaAbove (places \ placesDividing E ℓ)

  ρ_eq_smul_one (b : Bool) : ρ (idOrConjInv b γ) = ζ • 1

  isUnit_sq_sub_one : IsUnit (ζ ^ 2 - 1)

end Data

namespace SelmerDatum

open IsDiscreteValuationRing Module Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

abbrev globalTerm : ℕ∞ := congruenceTerm ℓ T.ρ

abbrev placesTerm : ℕ∞ := placeTerms ℓ T.ρ T.places

abbrev firstPrimeTerm : ℕ∞ := firstPrimeTerms ℓ T.ρ g₀

abbrev localTerms : ℕ∞ := T.placesTerm + T.firstPrimeTerm

def β : ℕ∞ := T.globalTerm + T.localTerms

lemma β_ne_top : T.β ≠ ⊤ := by sorry

lemma isUnit_ζ_sub_one : IsUnit (T.ζ - 1) := by sorry

def localRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ w : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (T.Z w)

lemma mem_obeying_localRelations_iff {B : Type} [AddCommGroup B] [Module O B]
    {c : Gal(Ω/E) → n → B} :
    c ∈ obeying T.localRelations B ↔ ∀ w : placesDividing E ℓ,
      (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ c g) ∈ obeying (relationsOn (T.Z w)) B := by sorry

lemma coboundary_mem_obeying_localRelations (a : O) (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (O := O) T.localRelations (QuotSpan a) := by sorry

lemma length_localCocycles_le_finrank_mul (a : O) (w : placesDividing E ℓ) :
    length O (localCocycles T.ρ T.localRelations (placeOver w.1) (QuotSpan a)) ≤
      finrank O (T.Z w) * length O (QuotSpan a) := by sorry

def classRelations : Set (Gal(Ω/E) →₀ Matrix n n O) := T.localRelations ∪ {Finsupp.single T.γ 1}

def tiedSelmer {ι : Type} {q : ℕ} (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (a : O) :
    Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule T.ρ (unionWithConj T.places R) (T.classRelations ∪ tieRelations J x i) (QuotSpan a)

lemma apply_γ_eq_zero {ι : Type} {q : ℕ} {R J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) : z T.γ = 0 := by sorry

end SelmerDatum

section Values

open Matrix.Module

variable {E n O B : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [CommRing B] [Algebra O B]

def evalConjPair (g : Gal(Ω/E)) : (Gal(Ω/E) → n → B) →ₗ[O] Bool × n → B where
  toFun z p := z (idOrConjInv p.1 g) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalConjPair_apply (g : Gal(Ω/E)) (z : Gal(Ω/E) → n → B) (p : Bool × n) :
    evalConjPair (O := O) g z p = z (idOrConjInv p.1 g) p.2 := by sorry

lemma mem_selmerZ1_of_mem_selmerModule {E n O B : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B] [DecidableEq n]
    [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O}
    {S P Q : Set (FinPlace E)} {K L : Set (Gal(Ω/E) →₀ Matrix n n O)} {z : Gal(Ω/E) → n → B}
    {A : FinPlace E → ClosurePlace} {hρ : Continuous (Function.uncurry
      fun (g : Gal(Ω/E)) (b : n → B) ↦ actionRep O (n → B) ρ g b)}
    (hz : z ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hS : S ⊆ P ∪ Q) :
    z ∈ selmerZ1 (.of (actionRep O (n → B) ρ) hρ) P A
      (fun v : FinPlace E ↦ localCocycles ρ K (A v) B) Q := by sorry

end Values

section Eligible

open Matrix Module Set

variable {ℓ : ℕ} {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {N : ℕ}
  {P₀ : FinPlace E} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
variable (ℓ S₀ V P₀ J x) in

structure IsNewAuxiliaryPrime (i : ι) (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)) : Prop where

  prime_norm : P.q.Prime

  notMem : P ∉ J

  star_notMem : star P ∉ J

  notMem_bad : P ∉ S₀

  star_notMem_bad : star P ∉ S₀

  notMem_placesDividing : P ∉ placesDividing E P₀.q

  anticyclotomic : ∀ X : Set (FinPlace E), X ⊆ ↑(J.erase P₀) ∪ placesDividing E ℓ →
    IsAuxPrimeDataAt X P l

  char_frob_eq_one : l.character l.frob = 1

  char_frob_eq_ite : ∀ v ∈ J,
    (x v).1.character l.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1

  apply_idOrConjInv_frob (b : Bool) : V i (idOrConjInv b l.frob)

open scoped Classical in

lemma IsTiedPrimes.character_tameGenerator_eq_ite (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) (w : FinPlace E) (hw : w ∈ J) :
    (x w).1.character (x v).1.tameGenerator = if w = v then Multiplicative.ofAdd 1 else 1 := by sorry

open scoped Classical in

lemma IsTiedPrimes.insert_of_isNewAuxiliaryPrime [DecidableEq ι]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {i : ι} {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (t : O) :
    IsTiedPrimes ℓ S₀ V W N P₀ (insert P J) (Function.update x P (l, Pi.single i t)) := by sorry

end Eligible

section Sah

open Matrix.Module Subgroup commutatorElement

lemma smul_mem_span_of_forall_smul_mem {O n B : Type} [CommRing O] [Fintype n] [DecidableEq n]
    [AddCommGroup B] [Module O B] (A : Matrix n n O) {s : Set (n → B)}
    (h : ∀ u ∈ s, A • u ∈ Submodule.span O s) {u : n → B} (hu : u ∈ Submodule.span O s) :
    A • u ∈ Submodule.span O s := by sorry

lemma eq_top_of_stable_of_isUnit {O n : Type} [CommRing O] [Fintype n] [DecidableEq n] {a : O}
    {s : Set (Matrix n n O)} (hs : Submodule.span O s = ⊤) {X : Submodule O (n → QuotSpan a)}
    (h_stable : ∀ B ∈ s, ∀ u ∈ X, B • u ∈ X) {u : n → QuotSpan a} (hu : u ∈ X) {j : n}
    (hu_unit : IsUnit (u j)) : X = ⊤ := by sorry

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

lemma ρ_γ : T.ρ T.γ = T.ζ • 1 := by sorry

lemma ρ_conjGal_γ_inv : T.ρ (conjGal T.γ)⁻¹ = T.ζ • 1 := by sorry

lemma cyclotomicChar_γ : cyclotomicChar Ω ℓ T.γ = 1 := by sorry

def sahGroup : Subgroup Gal(Ω/E) :=
  closure (Set.range (fun g : Gal(Ω/E) ↦ ⁅g, T.γ⁆) ∪ Set.range fun g : Gal(Ω/E) ↦ ⁅g, conjGal T.γ⁆)

lemma commutator_γ_mem (g : Gal(Ω/E)) : ⁅g, T.γ⁆ ∈ T.sahGroup := by sorry

lemma commutator_conjGal_γ_mem (g : Gal(Ω/E)) : ⁅g, conjGal T.γ⁆ ∈ T.sahGroup := by sorry

lemma sahGroup_le {K : Subgroup Gal(Ω/E)} (hγ : ∀ g : Gal(Ω/E), ⁅g, T.γ⁆ ∈ K)
    (hγ' : ∀ g : Gal(Ω/E), ⁅g, conjGal T.γ⁆ ∈ K) : T.sahGroup ≤ K := by sorry

instance : T.sahGroup.Normal := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.5", "E", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.9", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.12", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.15", "S₀", "g₀", "O", "n", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.33", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.36", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.40", "inst._@.New.Congruences.Selmer.SelmerData.661555331._hygCtx._hyg.43", "T"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable {T}

lemma conjGal_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : conjGal h ∈ T.sahGroup := by sorry

lemma map_eq_one_of_mem_sahGroup {C : Type*} [CommGroup C] (χ : Gal(Ω/E) →* C) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) : χ h = 1 := by sorry

lemma ρ_eq_one_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : T.ρ h = 1 := by sorry

lemma sahGroup_le_normalClosure {T : SelmerDatum ℓ S₀ g₀ O n} {R : Set (FinPlace E)}
    (hR : ∀ v ∈ T.places, v ∉ placesDividing E ℓ → v ∈ R ∧ star v ∈ R) :
    T.sahGroup ≤ normalClosure (inertiaAbove R) := by sorry

section Cocycles

variable {B : Type} [AddCommGroup B] [Module O B]

lemma bijective_γ_smul_sub (T : SelmerDatum ℓ S₀ g₀ O n) {B : Type} [AddCommGroup B]
    [Module O B] : Function.Bijective fun b : n → B ↦ T.ρ T.γ • b - b := by sorry

lemma cocycle_conj_of_fixed {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (g : Gal(Ω/E)) {h : Gal(Ω/E)}
    (hh : ∀ b : n → B, T.ρ h • b = b) : z (g * h * g⁻¹) = T.ρ g • z h := by sorry

lemma cocycle_commutator_γ {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0) (g : Gal(Ω/E)) :
    z ⁅g, T.γ⁆ = (1 - T.ζ) • z g := by sorry

lemma cocycle_eq_zero_of_sahGroup {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hH : ∀ h ∈ T.sahGroup, z h = 0) : z = 0 := by sorry

end Cocycles

lemma exists_mem_sahGroup_isUnit_apply {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    [Nontrivial (QuotSpan a)] {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    ∃ h ∈ T.sahGroup, ∃ j : n, IsUnit (z h j) := by sorry

lemma span_image_sahGroup_eq_top {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    Submodule.span O (z '' T.sahGroup) = ⊤ := by sorry

end SelmerDatum

end Sah

section Global

open IsDiscreteValuationRing Module Matrix.Module Submodule

variable {O n : Type} [CommRing O] [Fintype n] [DecidableEq n]

lemma length_torsionBy_pi_quot_le [DVR O] (a ε : O) :
    length O (torsionBy O (n → QuotSpan a) ε) ≤ Fintype.card n * addVal O ε := by sorry

lemma span_range_smul_single_eq_top {G : Type} [Monoid G] {ρ : G →* Matrix n n O}
    (hρ : span O (Set.range ρ) = ⊤) (a : O) (i : n) :
    span O (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → QuotSpan a)) = ⊤ := by sorry

lemma length_torsionBy_characterModule_le {ℓ : ℕ} [ThePrime ℓ] [PadicIntegerRing O ℓ] {X : Type}
    [AddCommGroup X] [Module O X] [Finite X] (ε : O) :
    length O (torsionBy O (CharacterModule X) ε) ≤ length O (torsionBy O X ε) := by sorry

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIntegerRing O ℓ] {E : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] {ρ : Gal(Ω/E) →* Matrix n n O}

lemma smul_apply_eq_zero_of_mem_conjDualHom {g : Gal(Ω/E)} {α α' a : O} (hα : ρ g = α • 1)
    (hα' : ρ (conjGal g)⁻¹ = α' • 1)
    {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)} (hη : η ∈ conjDualHom ℓ ρ a)
    (u : n → QuotSpan a) : (α - cyclotomicCharIn O Ω ℓ (conjGal g) * α') • η u = 0 := by sorry

lemma congruenceTerm_le [Nonempty n] (hρ : span O (Set.range ρ) = ⊤) {g : Gal(Ω/E)} {α α' : O}
    (hα : ρ g = α • 1) (hα' : ρ (conjGal g)⁻¹ = α' • 1) :
    congruenceTerm ℓ ρ ≤ Fintype.card n * addVal O
      (α - cyclotomicCharIn O Ω ℓ (conjGal g) * α') := by sorry

end Global

end New.Selmer

end
