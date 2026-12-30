import Lib.General.NumberTheory.CoefficientInclusion
import New.Congruences.Selmer.Descent
import New.Congruences.Selmer.StickelbergerLine
import New.Congruences.Selmer.Untied

noncomputable section

namespace New.Selmer

section Levels

open Module Submodule Ideal IsDiscreteValuationRing

variable {O : Type} [CommRing O] [DVR O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]

lemma exists_smul_eq_zero_of_mem_selmerModule (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (z : selmerModule ρ S L (DivisibleQuot O)) :
    ∃ a : O, a ≠ 0 ∧ a • z = 0 := by sorry

lemma length_selmerModule_divisibleQuot_le (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) {a : O} (ha : a ≠ 0)
    (h_lt : length O (selmerModule ρ S L (QuotSpan a)) < addVal O a) :
    length O (selmerModule ρ S L (DivisibleQuot O)) ≤
      length O (selmerModule ρ S L (QuotSpan a)) := by sorry

end Levels

open Finset Filter Module MvPolynomial Subalgebra

open scoped NNReal ENNReal NNRat

section Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

namespace SelmerDatum

def twistedSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [Fintype n]
    [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E)) (e : O →+* O')
    (ψ : Gal(Ω/E) →* O') (a : O') : Submodule O' (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (QuotSpan a)

def divisibleSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : Submodule O' (Gal(Ω/E) → n → DivisibleQuot O') :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (DivisibleQuot O')

def divisibleLength {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : ℕ∞ :=
  length O' (T.divisibleSelmer Q e ψ)

def TwistedLengthLe {O : CoeffRing ℓ} {n : Type} [Fintype n] [DecidableEq n]
    (T : SelmerDatum ℓ S₀ g₀ O.val n) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (b : ℝ≥0∞) : Prop :=
  ∀ᶠ O' : CoeffRing ℓ in atTop, ∃ hO : O ≤ O', ∃ ψ' : Gal(Ω/E) →* O'.val,
    (∀ g : Gal(Ω/E), (ψ' g : PadicAlgCl ℓ) = ψ g) ∧
    O'.normLength (T.divisibleLength Q (inclusion hO).toRingHom ψ') ≤ b

lemma TwistedLengthLe.mono {O : CoeffRing ℓ} {n : Type} [Fintype n] [DecidableEq n]
    {T : SelmerDatum ℓ S₀ g₀ O.val n} {Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl ℓ}
    {b b' : ℝ≥0∞} (h : T.TwistedLengthLe Q ψ b) (hb : b ≤ b') : T.TwistedLengthLe Q ψ b' := by sorry

end SelmerDatum

open IsDiscreteValuationRing Polynomial

open scoped Classical in

lemma tieRelations_union {O n ι : Type} [CommRing O] [Fintype n] [DecidableEq n] {q : ℕ}
    (I I' : Finset (FinPlace E)) (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) :
    tieRelations (n := n) (I ∪ I') d i = tieRelations I d i ∪ tieRelations I' d i := by sorry

def BoundsSelmer (ℓ : ℕ) {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {O n σ : Type} [CommRing O] [Fintype n] [DecidableEq n] [Fintype σ] {q : ℕ} (M : ℕ)
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (P : MvPolynomial σ O) : Prop :=
  ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
    length O' (selmerAtPoint ℓ M h ρ S L e x) ≤ addVal O' (P.eval₂ e x)

def restrictToLine {O σ : Type} [CommRing O] (a : σ → O) (P : MvPolynomial σ O) : O[X] :=
  MvPolynomial.aeval (fun j : σ ↦ Polynomial.C (a j) * Polynomial.X) P

lemma eval₂_restrictToLine {O O' σ : Type} [CommRing O] [CommRing O'] (a : σ → O)
    (P : MvPolynomial σ O) (e : O →+* O') (y : O') :
    (restrictToLine a P).eval₂ e y = P.eval₂ e fun j : σ ↦ e (a j) * y := by sorry

lemma gaussVal_tiePolynomial_le {O n ι : Type} [CommRing O] [Fintype n] [DecidableEq n] {q : ℕ}
    (ρ : Gal(Ω/E) →* Matrix n n O) (I : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (f : O →+* intQpBar ℓ) (r : ℚ≥0) {s₀ : ℕ}
    (hs₀ : 2 * Fintype.card n * #I ≤ s₀) :
    gaussVal r ((tiePolynomial ρ I d).map f) ≤ s₀ * (r : ℝ≥0) := by sorry

omit [NumberField.IsCMField E] in

lemma coe_twistRep_pointChar {O O' n σ : Type} [CommRing O] [CommRing O'] [Fintype n]
    [DecidableEq n] [Fintype σ] {q : ℕ} [NeZero q] (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    {ζ : σ → O'} (hζ : ∀ j : σ, ζ j ^ q = 1) (e : O →+* O') (ρ : Gal(Ω/E) →* Matrix n n O) :
    ⇑(twistRep e (pointChar lam ζ hζ) ρ) = pointTwist lam (fun j : σ ↦ ζ j - 1) e ρ := by sorry

namespace SelmerDatum

variable {ι n : Type} [Fintype n] [DecidableEq n] {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {J : Finset (FinPlace E)} {M N s₀ : ℕ} {P₀ : FinPlace E} {r : ℚ≥0}

lemma reduceModPow_eq_one {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove S₀ᶜ) :
    reduceModPow ℓ M T.ρ g = 1 := by sorry

open scoped Classical in

lemma length_tiedSelmer_erase_le {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hMN : M < N) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_first : ∀ b : Bool, reduceModPow ℓ M T.ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M T.ρ (idOrConjInv b g₀))
    (h_tied : length O (T.tiedSelmer J J d i (ℓ ^ M)) ≤ T.globalTerm + T.placesTerm) :
    length O (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β := by sorry

open scoped Classical in

lemma exists_boundsSelmer_and_eval_dvd {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN₀ : N ≠ 0) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_tied : length O (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β) (hr : r ≤ 1)
    (hN : M ≤ N * r) :
    ∃ lineBound : O[X], addVal O (lineBound.coeff 0) ≤ T.β ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (f : O' →+* intQpBar ℓ)
        (y : O') (_hf_reflects : ∀ z z' : O', f z ∣ f z' → z ∣ z')
        (_hy_val : (r : ℝ≥0) ≤ ellVal (f y).val),
        ∃ P : MvPolynomial J O,
          BoundsSelmer ℓ M (fun v : J ↦ (d v).1.character) T.ρ (unionWithConj T.places J)
            T.classRelations P ∧
          MvPolynomial.eval (fun v : J ↦ f.comp e (lineDirection P₀ J d i v) * f y)
              (P.map (f.comp e)) ∣
            (lineBound.map (f.comp e)).eval (f y) *
              ((tiePolynomial T.ρ (J.erase P₀) d).map (f.comp e)).eval (f y) := by sorry

lemma divisibleLength_pointChar_le {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {σ O' : Type} [Fintype σ] [CommRing O'] [DVR O'] [CharZero O']
    {q : ℕ} [NeZero q] {lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {P : MvPolynomial σ O}
    (hP : BoundsSelmer ℓ M lam T.ρ (unionWithConj T.places J) T.classRelations P) (e : O →+* O')
    {ζ : σ → O'} (hζ : ∀ v : σ, ζ v ^ q = 1)
    (h_lt : addVal O' (P.eval₂ e fun v : σ ↦ ζ v - 1) < addVal O' (ℓ ^ M)) :
    T.divisibleLength J e (pointChar lam ζ hζ) ≤
      addVal O' (P.eval₂ e fun v : σ ↦ ζ v - 1) := by sorry

open scoped Classical in

theorem exists_boundsSelmer_ellVal_eval_le {O : CoeffRing ℓ} (T : SelmerDatum ℓ S₀ g₀ O.val n)
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O.val)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN₀ : N ≠ 0) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_tied : length O.val (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β)
    (hs₀ : 2 * Fintype.card n * #J ≤ s₀) (hr : r ≤ 1) (hN : M ≤ N * r) :
    ∃ (P : MvPolynomial J O.val) (x₀ : J → intQpBar ℓ),
      (∀ v : J, (r : ℝ≥0) ≤ ellVal (x₀ v).val) ∧
      ellVal (MvPolynomial.eval x₀ (P.map O.toIntQpBar)).val ≤
        O.normLength T.β + s₀ * (r : ℝ≥0) ∧
      BoundsSelmer ℓ M (fun v : J ↦ (d v).1.character) T.ρ (unionWithConj T.places J)
        T.classRelations P := by sorry

lemma twistedLengthLe_pointChar {O : CoeffRing ℓ} (T : SelmerDatum ℓ S₀ g₀ O.val n)
    {σ : Type} [Fintype σ] {q : ℕ} [NeZero q]
    {lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {P : MvPolynomial σ O.val}
    (hP : BoundsSelmer ℓ M lam T.ρ (unionWithConj T.places J) T.classRelations P)
    (ζ : σ → intQpBar ℓ) (hζ : ∀ v : σ, (ζ v : PadicAlgCl ℓ) ^ q = 1)
    (h_lt : ellVal (MvPolynomial.eval (fun v : σ ↦ ζ v - 1) (P.map O.toIntQpBar)).val < M) :
    T.TwistedLengthLe J (pointChar lam (fun v : σ ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      (ellVal (MvPolynomial.eval (fun v : σ ↦ ζ v - 1) (P.map O.toIntQpBar)).val) := by sorry

end SelmerDatum

end Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

lemma SelmerDatum.eventually_reduceModPow_idOrConjInv_eq {O n : Type} [CommRing O]
    [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (M : ℕ)
    (b : Bool) :
    ∀ᶠ g : Gal(Ω/E) in nhds g₀,
      reduceModPow ℓ M T.ρ (idOrConjInv b g) = reduceModPow ℓ M T.ρ (idOrConjInv b g₀) := by sorry

variable {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ}

structure IsTorsionLevel (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)) (M : ℕ) : Prop where

  β_lt (i : ι) : O.normLength (T i).β + 1 < M

  lt_card_residueField (i : ι) :
    2 * Fintype.card (n i) * IsDiscreteValuationRing.addVal O.val (ℓ ^ M) + 1 <
      Nat.card (IsLocalRing.ResidueField O.val)

structure TwistPolynomials (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) (s₀ : ℕ) (r : ℚ≥0) (N : ℕ) where

  auxPrimes : Finset (FinPlace E)

  auxiliary : IsAuxiliary S₀ auxPrimes

  two_mul_card_le : 2 * #auxPrimes ≤ s₀

  primeChar : auxPrimes → Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N))

  isFromU1_primeChar (v : auxPrimes) : IsFromU1 (placesDividing E ℓ) {v.val} (primeChar v)

  exists_eq_ofAdd_one (v : auxPrimes) : ∃ g ∈ inertiaAbove {v.val},
    primeChar v g = Multiplicative.ofAdd 1

  datumPoly : ι → MvPolynomial auxPrimes (intQpBar ℓ)

  systemPoly : κ → MvPolynomial auxPrimes (intQpBar ℓ)

  datumPoint : ι → auxPrimes → intQpBar ℓ

  systemPoint : κ → auxPrimes → intQpBar ℓ

  le_ellVal_datumPoint (i : ι) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (datumPoint i v).val

  le_ellVal_systemPoint (k : κ) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (systemPoint k v).val

  ellVal_datumPoly_le (i : ι) :
    ellVal (eval (datumPoint i) (datumPoly i)).val ≤ O.normLength (T i).β + s₀ * (r : ℝ≥0)

  ellVal_systemPoly_le (k : κ) :
    ellVal (eval (systemPoint k) (systemPoly k)).val ≤ (Y k).β + s₀ * (r : ℝ≥0)

  groupRingEval_eq_eval (ζ : auxPrimes → intQpBar ℓ)
    (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (k : κ) :
    groupRingEval (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      ((Y k).element auxPrimes) =
      (eval (fun v : auxPrimes ↦ ζ v - 1) (systemPoly k) : intQpBar ℓ)

  length_le (ζ : auxPrimes → intQpBar ℓ) (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (i : ι)
    (h_lt : ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val <
      O.normLength (T i).β + 1) :
    (T i).TwistedLengthLe auxPrimes
      (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      (ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val)

lemma nonempty_twistPolynomials_of_isTiedPrimes (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) {M M' N c s₀ : ℕ} {r : ℚ≥0} {W : Set Gal(Ω/E)}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O.val)}
    (h_primes : IsTiedPrimes ℓ S₀
      (fun (i : ι) (g : Gal(Ω/E)) ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J d)
    (h_tied : ∀ i : ι,
      length O.val ((T i).tiedSelmer J J d i (ℓ ^ M)) ≤ (T i).globalTerm + (T i).placesTerm)
    (h_frob_datum : ∀ (i : ι) (b : Bool), reduceModPow ℓ M (T i).ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M (T i).ρ (idOrConjInv b g₀))
    (h_frob_system : ∀ k : κ,
      (M' : ℝ≥0∞) ≤ ellVal ((Y k).twistChar (d P₀).1.frob - (Y k).twistChar g₀ : PadicAlgCl ℓ))
    (hM : ∀ i : ι, O.normLength (T i).β + 1 < M) (hM' : ∀ k : κ, (Y k).β + 1 < M')
    (hc : 1 ≤ c) (h_rank : ∀ i : ι, Fintype.card (n i) ≤ c)
    (h_exps : ∀ k : κ, (Y k).exponents.length ≤ c) (hs₀ : 1 ≤ s₀) (h_card_le : 2 * c * #J ≤ s₀)
    (hr : s₀ * r < 1) (hMN : M < N) (hN : M ≤ N * r) (hN' : M' ≤ N * r) :
    Nonempty (TwistPolynomials T Y s₀ r N) := by sorry

theorem exists_twistPolynomials (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) [Finite ι] [Finite κ]
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) {M : ℕ} (hM : IsTorsionLevel T M) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ r : ℚ≥0, 0 < r → s₀ * r < 1 →
      ∀ᶠ N : ℕ in atTop, Nonempty (TwistPolynomials T Y s₀ r N) := by sorry

end New.Selmer

end
