import New.Congruences.GaloisRepresentations.AttachedRepresentations
import New.Congruences.Selmer.AuxiliaryPrimes

namespace New.Selmer

open Matrix Polynomial Fintype GaloisRep Fact IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open Multiset hiding card
open scoped NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

lemma norm_pow_sub_pow_eq_one {x : PadicAlgCl ℓ} (hx : IsOfFinOrder x) (a b : ℕ)
    (h_ne : ∀ u : ℕ, (x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u) : ‖x ^ a - x ^ b‖ = 1 := by sorry

lemma ellVal_det_sub_one_le_card_mul {i : Fin 2} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : ∀ y ∈ μ, y ≠ 1 ∧ ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime i ^ d - 1) = 1)
    {Z : Matrix r r (PadicAlgCl ℓ)} (h_kill : aeval Z (μ.map (X - C ·)).prod = 0) :
    ellVal (Z - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder := by sorry

lemma not_q₂_dvd_mul_pow_mul {j t : ℕ} (hj : j ∈ Set.Icc 1 D.m)
    (ht : t ∈ Set.Icc 1 (4 * D.r + 2)) (b : ℕ) : ¬P.q₂ D.towerExp ∣ j * (ℓ ^ b * t) := by sorry

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

variable (O c) in

structure IsInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m] (l : Fin 2) (A : ClosurePlace)
    (t : ℕ) (s : Gal(Ω/D.E)) (μ : Multiset (PadicAlgCl ℓ)) : Prop where

  card_eq : Multiset.card μ = card r + t

  pow_factorial_eq_one : ∀ y ∈ μ, y ^ (D.levelPrime l ^ (card r).factorial - 1) = 1

  exists_pow_eq_one : ∀ y ∈ μ, ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime l ^ d - 1) = 1

  polyKillsAt {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
    (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R A s (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod

  polyKillsAt_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    {S : Set (FinPlace D.E)} (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R (conjPlace A) (conjGal s⁻¹) (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod

lemma IsInertiaSpectrum.of_conjPlace {m : Type} [Fintype m] [DecidableEq m] {l : Fin 2}
    {A : ClosurePlace} {t : ℕ} {s : Gal(Ω/D.E)} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : IsInertiaSpectrum O c m l (conjPlace A) t (conjGal s⁻¹) μ) :
    IsInertiaSpectrum O c m l A t s μ := by sorry

lemma exists_isInertiaSpectrum_chosenPlace (m : Type) [Fintype m] [DecidableEq m]
    (hc : IsLiftSetting O c ϑ) {l : Fin 2} {i : O.ChosenIndex}
    (hv : (D.levelPrime l : 𝓞 D.E) ∈ (O.chosenPlace i).asIdeal) {A : ClosurePlace}
    (hA : IsPlaceOver A (O.chosenPlace i)) (t : ℕ) {s : Gal(Ω/D.E)}
    (hs : s ∈ inertiaGroup Gal(Ω/D.E) A) :
    ∃ μ : Multiset (PadicAlgCl ℓ),
      IsInertiaSpectrum O c m l A t s μ ∧ (t = 0 → s = hA.tameGenerator.val → 1 ∉ μ) := by sorry

lemma exists_inertiaGroup_isInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m]
    (hc : IsLiftSetting O c ϑ)
    {l : Fin 2} {v : FinPlace D.E} (hv : (D.levelPrime l : 𝓞 D.E) ∈ v.asIdeal)
    {A : ClosurePlace} (hA : IsPlaceOver A v) (t : ℕ) :
    ∃ γ : inertiaGroup Gal(Ω/D.E) A,
      (D.IsChosen v → γ = hA.tameGenerator) ∧
      ∀ s ∈ inertiaGroup Gal(Ω/D.E) A, ∃ μ : Multiset (PadicAlgCl ℓ),
        IsInertiaSpectrum O c m l A t s μ ∧ (t = 0 → s = γ.val → 1 ∉ μ) := by sorry

lemma IsRepOfType.exists_map_pow_eq_one_and_ellVal_det_le (hc : IsLiftSetting O c ϑ)
    {R : GalRep ℓ D.E r} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R) {v : FinPlace D.E}
    (hvM : v ∈ placesAboveM D) (hℓ : v ∉ placesDividing D.E ℓ) {A : ClosurePlace}
    (hA : IsPlaceOver A v) :
    ∃ (γ : inertiaGroup (AbsGal D) A) (N : ℕ),
      (D.IsChosen v → γ = hA.tameGenerator) ∧
      A.valuation (N : Ω) = 1 ∧
      (∀ s ∈ inertiaGroup (AbsGal D) A, R (s ^ N) = 1) ∧
      ellVal ((R γ).val - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder ∧
      ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder := by sorry

variable (ℓ O c) in

structure IsCommonRootPower (i : O.ChosenIndex) (j e : ℕ)
    (y : AlgebraicClosure (ResField (O.chosenPlace i))) : Prop where

  pow_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ξ ^ e = y

  pow_q_pow_card_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots
    (AlgebraicClosure (ResField (O.chosenPlace i))), ξ ^ (O.chosenPlace i).q ^ card r = ξ

  injOn_pow : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ∀ u : ℕ, (Set.Iio (card r)).InjOn fun a : ℕ ↦ (ξ ^ (O.chosenPlace i).q ^ a) ^ ℓ ^ u

  dvd_of_pow_eq_one (x : ℕ) (hx : y ^ x = 1) : P.q₂ D.towerExp ∣ j * x

omit [PadicIso ℓ] in

lemma IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : card r = D.r)
    (h_primitive : IsPrimitivePolynomial (card r) (c i)) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by sorry

omit hp [PadicIso ℓ] in

lemma IsLiftSetting.exists_isCommonRootPower_of_eq_X_sub_one (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : card r = 1) (h_eq : c i = X - 1) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by sorry

omit [PadicIso ℓ] in

lemma IsLiftSetting.exists_isCommonRootPower (hc : IsLiftSetting O c ϑ) {i : O.ChosenIndex}
    (h_primitive_or_one :
      (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i)) ∨ (card r = 1 ∧ c i = X - 1))
    {j : ℕ} (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by sorry

lemma IsRepOfType.exists_inertia_isRoot_charpoly (hc : IsLiftSetting O c ϑ) {R : GalRep ℓ D.E r}
    {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R) {i : O.ChosenIndex}
    {A : ClosurePlace} (hA : IsPlaceOver A (O.chosenPlace i)) (h_val : A.valuation ℓ = 1) :
    ∃ (s : inertiaGroup (AbsGal D) A)
      (τ : AlgebraicClosure (ResField (O.chosenPlace i)) →* PadicAlgCl ℓ),
      Function.Injective τ ∧
      (∀ p : (PadicAlgCl ℓ)[X],
        (∀ η ∈ (Selmer.scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
          p.IsRoot (τ η)) → aeval (R s).val p = 0) ∧
      ∃ ξ ∈ (Selmer.scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
        (R s).val.charpoly.IsRoot (τ ξ) ∧ IsOfFinOrder (τ ξ) := by sorry

omit [PadicIso ℓ] in

lemma eventually_span_eq_top_and_exists_scalar_of_tame_pair {R : GalRep ℓ D.E r} {l : Fin 2}
    {w : FinPlace D.E} (hlw : ↑(D.levelPrime l) ∈ w.asIdeal) {A : ClosurePlace}
    (hA : IsPlaceOver A w) (h_val : A.valuation ℓ = 1) (h_fin : IsFiniteTypeAt R A) {N : ℕ}
    (hN : A.valuation (N : Ω) = 1) (hRN : ∀ s ∈ inertiaGroup (AbsGal D) A, R (s ^ N) = 1)
    {s : inertiaGroup (AbsGal D) A} {ζ : PadicAlgCl ℓ} (h_ord : IsOfFinOrder ζ)
    (h_eigen : (R s).val.charpoly.IsRoot ζ) (h_fix : R (s ^ w.q ^ card r) = R s)
    (h_dist : ∀ a < card r, ∀ b < card r, a ≠ b → ‖ζ ^ w.q ^ a - ζ ^ w.q ^ b‖ = 1) :
    ∀ᶠ 𝒪 : CoeffRing ℓ in Filter.atTop, ∀ u : AbsGal D →* Matrix r r 𝒪,
      IsLatticeIn R u →
      Submodule.span 𝒪 (Set.range u) = ⊤ ∧
      ∃ (g : AbsGal D) (m : Fin 2) (α : ↑𝒪),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime m ^ card r ∧ u g = α • 1 := by sorry

lemma IsRepOfType.isMainSummandLike (hc : IsLiftSetting O c ϑ) {R : GalRep ℓ D.E r} {k : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R)
    (hJ : IsMainSummandWeights D (card r) k J) : IsMainSummandLike D k J R := by sorry

lemma invAvatar_eq_of_isTameExponent {w : FinPlace D.E} (hw : w ∈ ϑ.Q) (h_split : star w ≠ w)
    {A : ClosurePlace} (h_val : A.valuation ℓ = 1) {s : AbsGal D} {f a : ℕ}
    (ha : IsTameExponent w A (faithfulChar (ResField w)) f s a) :
    ϑ.invAvatar (ℓ := ℓ) s = ιℓ ((faithfulChar (ResField w) ^ a)
      (algebraMap (ResField w) (AlgebraicClosure (ResField w))
        (charName (faithfulChar (ResField w)) (ϑ.tamePart w)).val)⁻¹) := by sorry

lemma isSplit_twistPlace (O : DescentPair D.E r n) (i : O.TwistIndex) : (O.twistPlace i).IsSplit := by sorry

variable (O) in

def HasTwistParahoricType [DecidableEq n] (f : Gf D.E n → WeylIndex n O.columnCount → ℂ)
    (i : O.TwistIndex) : Prop :=
  HasParahoricType f (isSplit_twistPlace O i) (ρ := Empty) Function.Embedding.ofIsEmpty
    (fun a : n ↦ if a ∈ Set.range O.incl then 2 else 1) 1 ![1, (O.tamePart (O.twistPlace i))⁻¹]
    fun _ : GL Empty (ResField (O.twistPlace i)) ↦ f

omit [PadicIso ℓ] in

lemma natCast_notMem_of_mem_conjClosure (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) : (ℓ : 𝓞 D.E) ∉ w.asIdeal := by sorry

lemma isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure [DecidableEq n] [Nonempty n]
    (hc : IsLiftSetting O c ϑ) (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
    {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H) (hR : Attached H R)
    (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) {A : ClosurePlace} (hA : IsPlaceOver A w) :
    IsFiniteTypeAt R A ∧
      ∀ s ∈ inertiaGroup (AbsGal D) A, PolyKillsAt R A s ((X - C (ϑ.invAvatar s)) * (X - 1)) := by sorry

lemma normalisedRep_quadratic_on_inertia [DecidableEq n] [Nonempty n] (hc : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)}
    {H : FinPlace D.E → ℂ[X]} {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H)
    (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
    ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O R g).val - ϑ.invAvatar g • 1) * ((normalisedRep O R g).val - 1) = 0 := by sorry

end New.Selmer
