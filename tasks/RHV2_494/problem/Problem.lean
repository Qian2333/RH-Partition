import New.Congruences.Selmer.Count

noncomputable section

namespace New.Selmer

open Module Matrix.Module Finset Subgroup commutatorElement

lemma isTameGeneratorFor_conjGal_inv {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {m : ℕ} [NeZero m]
    {B : ClosurePlace} {P : FinPlace E} (hB : IsPlaceOver B P) {δ : Gal(Ω/E)}
    (hδ : IsTameGeneratorFor (K := E) m B δ) :
    IsTameGeneratorFor (K := E) m (conjPlace B) (conjGal δ)⁻¹ := by sorry

lemma characterModule_add_apply {X : Type*} [AddCommGroup X] (f f' : CharacterModule X) (u : X) :
    (f + f') u = f u + f' u := by sorry

lemma characterModule_zero_apply {X : Type*} [AddCommGroup X] (u : X) :
    (0 : CharacterModule X) u = 0 := by sorry

lemma characterModule_eq_zero_of_span {O X : Type*} [CommRing O] [AddCommGroup X] [Module O X]
    {s : Set X} (hs : Submodule.span O s = ⊤) {f : CharacterModule X}
    (hf : ∀ t : O, ∀ u ∈ s, f (t • u) = 0) : f = 0 := by sorry

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

def reductionKerInfConj (M N : ℕ) : Subgroup Gal(Ω/E) :=
  (T.reductionKer M N).toSubgroup ⊓ (T.reductionKer M N).toSubgroup.comap conjGal

lemma mem_reductionKerInfConj {g : Gal(Ω/E)} :
    g ∈ T.reductionKerInfConj M N ↔ g ∈ T.reductionKer M N ∧ conjGal g ∈ T.reductionKer M N := by sorry

lemma isOpen_reductionKerInfConj : IsOpen (T.reductionKerInfConj M N : Set Gal(Ω/E)) := by sorry

lemma sahGroup_le_reductionKerInfConj : T.sahGroup ≤ T.reductionKerInfConj M N := by sorry

lemma mem_reductionKerInfConj_of_mem_inertiaGroup {P : FinPlace E} (hP : P ∉ S₀) (hP' : star P ∉ S₀)
    {B : ClosurePlace} (hB : IsPlaceOver B P) {τ : Gal(Ω/E)} (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) :
    τ ∈ T.reductionKerInfConj M N := by sorry

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

lemma γ₀_mem_reductionKerInfConj (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    (x P₀).1.tameGenerator ∈ T.reductionKerInfConj M N := by sorry

open scoped Classical in

lemma γ₀_mul_mem_normalClosure_inertiaAbove (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) {R : Set (FinPlace E)} (hP₀R : P₀ ∈ R)
    (hS₀R : ∀ v ∈ S₀, v ∈ R ∧ star v ∈ R) :
    (x P₀).1.tameGenerator * h ∈
      normalClosure (inertiaAbove (R \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ))) := by sorry

lemma exists_isNewAuxiliaryPrime (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) (R : Finset (FinPlace E)) {X : Set Gal(Ω/E)}
    (hX : X ∈ nhds ((x P₀).1.tameGenerator * h)) :
    ∃ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l ∧ P ∉ R ∧ star P ∉ R ∧ l.frob ∈ X := by sorry

lemma exists_apply_pair_eq_nsmul (hN : M < N) (ha : a ∣ ℓ ^ M) {P : FinPlace E} (hP : P ∉ S₀)
    (hP' : star P ∉ S₀) {B : ClosurePlace} (hB : IsPlaceOver B P) {τ δ : Gal(Ω/E)}
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) (hδ : IsTameGeneratorFor (K := E) (ℓ ^ N) B δ)
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hz_lc : IsLocallyConstant z) :
    ∃ k : ℕ, z τ = k • z δ ∧ z (conjGal τ)⁻¹ = k • z (conjGal δ)⁻¹ := by sorry

def mirrorForm (z : Gal(Ω/E) → n → QuotSpan a) (y : Gal(Ω/E) → CharacterModule (n → QuotSpan a))
    (t : O) (h h' : Gal(Ω/E)) : AddCircle (1 : ℚ) :=
  y h' (t • z h) - y (conjGal h) (t • z (conjGal h'))

open scoped Classical in

abbrev frobInTameImage (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) (a : O) (P : FinPlace E)
    (l : AuxPrimeData E (ℓ ^ N)) : Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  ((T.tiedSelmer (insert P J) J x i a).map (evalConjPair l.tameGenerator)).comap
    (evalConjPair l.frob)

section Steps

variable {T}

lemma apply_conj_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (g : Gal(Ω/E)) {u : Gal(Ω/E)} (hu : u ∈ T.reductionKer M N) (m : n → QuotSpan a) :
    y (g * u * g⁻¹) m = y u ((cyclotomicCharIn O Ω ℓ g : O) • T.ρ g⁻¹ • m) := by sorry

lemma apply_first_tameGenerator_eq_zero_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R) :
    y (x P₀).1.tameGenerator = 0 ∧ y (conjGal (x P₀).1.tameGenerator) = 0 := by sorry

lemma eq_zero_of_mem_dualSelmer_of_forall_sahGroup {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hH : ∀ h ∈ T.sahGroup, y h = 0) : y = 0 := by sorry

open scoped Classical in

lemma dualSelmer_frob_add_conj_frob_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l)
    (hPR : P ∉ R) (hPR' : star P ∉ R) (hφ : l.frob ∈ T.reductionKer M N)
    (hφ_conj : conjGal l.frob ∈ T.reductionKer M N) {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : z ∈ T.tiedSelmer (insert P J) J x i a) (t : O) :
    y l.frob (t • z l.tameGenerator) + y (conjGal l.frob) (t • z (conjGal l.tameGenerator)⁻¹) =
      0 := by sorry

lemma mirrorForm_self_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    mirrorForm z y t h h = 0 := by sorry

lemma mirrorForm_add_swap_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' + mirrorForm z y t h' h = 0 := by sorry

lemma mirrorForm_conj_γ_left {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y t (T.γ * h * T.γ⁻¹) h' = mirrorForm z y (T.ζ * t) h h' := by sorry

lemma mirrorForm_conj_γ_right {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y (T.ζ * t) h' (T.γ * h * T.γ⁻¹) = mirrorForm z y t h' h := by sorry

lemma mirrorForm_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' = 0 := by sorry

lemma exists_linearMap_apply_eq_dualSelmer_conj {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤) :
    ∃ η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a),
      ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h) := by sorry

lemma mem_conjDualHom_of_apply_eq {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g')
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤)
    {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)}
    (hη : ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h)) : η ∈ conjDualHom ℓ T.ρ a := by sorry

end Steps

theorem length_dualSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E))
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j))
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l) :
    length O (T.dualSelmer hp hV hN ha A R) ≤ T.globalTerm := by sorry

end SelmerDatum

end New.Selmer

end
