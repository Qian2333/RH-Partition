import Lib.GaloisRep.BaseChange.ShintaniLift
import Lib.GaloisRep.LocalGlobal.IwahoriCompatibility

namespace New.GaloisRep

open NumberField Polynomial Cohomology Ideal Quotient IsAlgClosed IsLocalRing
  RingHom algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [EmbeddedNumberField E]
  (w : FinPlace E) (A : ClosurePlace)
  {K : Type} [Field K] [Algebra (ResField w) K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] (f : ℕ) (s : Gal(Ω/E)) (a : ℕ)

lemma exists_resField_hom {R : Type*} [Field R] (g : 𝓞 E →+* R) (h_le_ker : w.asIdeal ≤ ker g) :
    ∃ j : ResField w →+* R, ∀ x : 𝓞 E, j (algebraMap (𝓞 E) (ResField w) x) = g x := by sorry

def IsTameExponent : Prop :=
  IsPlaceOver A w ∧ f ≠ 0 ∧
  s ∈ inertiaGroup Gal(Ω/E) A ∧
  ∃ (φ : 𝓞 Ω →+* K) (π : E) (z : Ω) (t : 𝓞 Ω),
    centrePrime Ω A ≤ ker φ ∧
    (∀ x : 𝓞 E,
      φ (algebraMap (𝓞 E) (𝓞 Ω) x) = algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x)) ∧
    IsUniformiser A π ∧
    z ^ (w.q ^ f - 1) = algebraMap E Ω π ∧
    (t : Ω) = s z / z ∧
    T (φ t) = Complex.exp (2 * Real.pi * Complex.I / (w.q ^ f - 1 : ℕ)) ^ a

variable {w A f s a}

open Nat

attribute [-instance] New.Variety.IsAbsIntegrallyClosedLocal.toIsDomain in

def IsLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (A : ClosurePlace) (T : MulChar K ℂ) (f : ℕ)
    (P : Gal(Ω/E) → (PadicAlgCl ℓ)[X] → Prop) (c : (ResField w)[X]) :
    Prop :=
  ∀ ⦃s : Gal(Ω/E)⦄ ⦃a : ℕ⦄,
    IsTameExponent w A T f s a → P s ((c.aroots K).map fun x : K ↦ X - C (ιℓ ((T ^ a) x))).prod

omit [IsFaithfulMulChar K T] in
lemma IsTameExponent.mem_inertiaGroup (h_exp : IsTameExponent w A T f s a) :
    s ∈ inertiaGroup Gal(Ω/E) A := by sorry

lemma IsTameExponent.pow_apply_charName {hs_dec : s ∈ decompGroup Gal(Ω/E) A}
    (h_exp : IsTameExponent w A T f s a)
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ}
    (hu : Valued.v u.val = 1) (h_artin : localArtin Gal(Ω/E) A w u = ⟦⟨s, hs_dec⟩⟧)
    (χ : MulChar (ResField w) ℂ) :
    (T ^ a) ((charName T χ).val : ResField w) = χ (residue (LocInt w) ⟨u, hu.le⟩) := by sorry

lemma _root_.New.IsLabel.root_pow_eq_one {c : (ResField w)[X]} {r : ℕ} (h_label : IsLabel r c)
    {x : K} (hx : aeval x c = 0) :
    x ^ (w.q ^ (r)! - 1) = 1 ∧ ∃ d ∈ Set.Icc (1 : ℕ) r, x ^ (w.q ^ d - 1) = 1 := by sorry

lemma exists_ringHom_centrePrime_le_ker [IsAlgClosed K] (hA : IsPlaceOver A w) :
    ∃ ρ : 𝓞 Ω →+* K, centrePrime Ω A ≤ ker ρ ∧ ∀ x : 𝓞 E,
      ρ (algebraMap (𝓞 E) (𝓞 Ω) x) =
        algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x) := by sorry

lemma exists_isTameExponent (hA : IsPlaceOver A w) (f : ℕ) :

    (∃ s : inertiaGroup Gal(Ω/E) A, IsTameExponent w A T (f)! s.val 1) ∧

    ∀ s ∈ inertiaGroup Gal(Ω/E) A, ∃ a : ℕ,
      IsTameExponent w A T (f)! s a ∧ (s = hA.tameGenerator → a.Coprime (w.q ^ (f)! - 1)) := by sorry

omit [IsFaithfulMulChar K T] in

lemma IsTameExponent.exists_tower_of_unramified {L : Type} [Field L] [EmbeddedNumberField L]
    [Algebra E L] [IsScalarTower E L Ω] {u : FinPlace L} {p g : ℕ} {σ : Gal(Ω/L)}
    (h_exp : IsTameExponent w A T (p * g) (σ.restrictScalars E) a) (h_below : u.below E = w)
    (hAu : IsPlaceOver A u) (h_ram : u.asIdeal.ramificationIdx (𝓞 E) = 1) (hq : w.q ^ p = u.q) :
    ∃ (_ : Algebra (ResField w) (ResField u)) (_ : Algebra (ResField u) K),
      IsScalarTower (ResField w) (ResField u) K ∧
      Module.finrank (ResField w) (ResField u) = p ∧
      (∀ x : 𝓞 E, algebraMap (ResField w) (ResField u) (algebraMap (𝓞 E) (ResField w) x) =
        algebraMap (𝓞 L) (ResField u) (algebraMap (𝓞 E) (𝓞 L) x)) ∧
      IsTameExponent u A T g σ a := by sorry

end New.GaloisRep

section LabelCompatibility

open NumberField Polynomial Ideal Finset Function Module Fin New QZChar

attribute [local instance low] Fintype.ofFinite

lemma New.GaloisRep.Attached.isLabelledAt_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
    [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
    {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
    [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (hA : IsPlaceOver A w) (h_prod_label : HasProductLabel f hw T d c χ t)
    (h_roots : ∀ x : K, aeval x c = 0 → x ^ (w.q ^ 1 - 1) = 1) :
    IsLabelledAt A T 1
      (fun (σ : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) ↦
        IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧ PolyKillsAt r A σ Q)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by sorry

lemma New.GaloisRep.exists_isStepOfLocalChar_inert {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [WeilData E] {w : FinPlace E} {A : ClosurePlace} {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) :
    ∃ (η : (LocField w)ˣ →* Multiplicative QZ) (μ : QZChar Gal(Ω/E)) (u : FinPlace (stepField μ)),
      IsStepOfLocalChar A η p μ u ∧
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise μ) ∧
      u.asIdeal.ramificationIdx (𝓞 E) = 1 ∧
      w.q ^ p = u.q := by sorry

lemma New.Lift.mul_prod_rankPart_detChar {k k' K : Type*} [Field k] [Field k'] [Algebra k k']
    [Finite k] [Finite k'] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    (T : MulChar K ℂ) [IsFaithfulMulChar K T] {F : Hall k} {F' : Hall k'} (h_lift : Lift ℕ F F')
    {s : ℕ} {χ : Fin s → MulChar k ℂ} {χ' : Fin s → MulChar k' ℂ} (t : Fin s → ℕ)
    (h_name : ∀ l : Fin s, (charName T (χ' l) : k') = algebraMap k k' (charName T (χ l))) :
    Lift ℕ (F * ∏ l : Fin s, (detChar (χ l)).rankPart (t l))
      (F' * ∏ l : Fin s, (detChar (χ' l)).rankPart (t l)) := by sorry

lemma New.GaloisRep.Attached.isLabelledAt_of_root_pow_eq_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E n : Type} [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n]
    [DecidableEq n] {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]}
    {r : GalRep ℓ E n} {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type}
    [Field K] [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d g : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (hA : IsPlaceOver A w) (h_prod_label : HasProductLabel f hw T d c χ t)
    (h_roots : ∀ x : K, aeval x c = 0 → x ^ (w.q ^ g - 1) = 1) :
    IsLabelledAt A T g
      (fun (σ : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) ↦
        IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧ PolyKillsAt r A σ Q)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by sorry

lemma New.GaloisRep.Attached.isLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
    [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
    {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
    [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (h_prod_label : HasProductLabel f hw T d c χ t) (hA : IsPlaceOver A w) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (Fintype.card n)) ∧
    IsLabelledAt A T d.factorial (PolyKillsAt r A)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by sorry

end LabelCompatibility
