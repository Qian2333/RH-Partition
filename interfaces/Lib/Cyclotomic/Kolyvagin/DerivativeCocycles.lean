import Lib.ClassField.GreenbergWiles.SelmerLevels
import Lib.Cyclotomic.Stickelberger

namespace New.OddPart

open QZ Finset MulAut Function ZMod NeZero DiscreteUnits Cohomology Representation Multiplicative
  Selmer

section

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u : DiscreteUnits Ω}
  {m a M N l n e : ℕ} [NeZero m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod (l ^ n)} {G G' : QZ → ZMod (l ^ n)}
  {γ : Gal(Ω/ℚ)} {q : Nat.Primes} {τ φ : Gal(Ω/ℚ)} {Y : ZMod q → DiscreteUnits Ω}
  {y : DiscreteUnits Ω} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

private lemma mem_principalUnits_iff {x : DiscreteUnits Ω} :
    x ∈ principalUnits B ↔ B.valuation ((x.toMul : Ω) - 1) < 1 := by sorry

private lemma val_toMul_galUnitsRep : ((galUnitsRep g u).toMul : Ω) = g • (u.toMul : Ω) := by sorry

lemma _root_.New.IsFrob.sub_nsmul_mem_principalUnits (hg : IsFrob B a g)
    (hu : B.valuation ((m • u).toMul : Ω) = 1) :
    galUnitsRep g u - a • u ∈ principalUnits B := by sorry

lemma eq_of_mem_principalUnits {a b : ZMod m} (hm : B m = 1)
    (h_mem : (rootPowHom Ω m).val (a - b) ∈ principalUnits B) :
    a = b := by sorry

lemma mem_cycloGalGroup_of_mem_inertiaGroup [NeZero M] (hg : g ∈ inertiaGroup Gal(Ω/ℚ) B)
    (ha : B a = 1) (hM : m * a = M) (hgm : g ∈ cycloGalGroup m) :
    g ∈ cycloGalGroup M := by sorry

lemma exists_inertia_cyclotomicChar_eq (hB : B l < 1) (ha : l.Coprime a) :
    ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicChar Ω l γ).val = a := by sorry

lemma cyclotomicPowDirichlet_smul (hg : (cyclotomicCharMod Ω (N * m) g).val = a) {V : Type*}
    [AddCommGroup V] [Module O V] {x : V} (hx : m • x = 0) :
    (cyclotomicPowDirichlet l e ψ g).val • x = (a ^ e * ψ a) • x := by sorry

lemma exists_monoidHom_units_zmod_eq_ofAdd_one {q : Nat.Primes} {k : ℕ} (hq : q ≡ 1 [MOD k]) :
    ∃ L : (ZMod q)ˣ →* Multiplicative (ZMod k), ∃ g : (ZMod q)ˣ, L g = ofAdd 1 := by sorry

lemma galUnitsRep_conj_of_nsmul_eq_zero (γ g : Gal(Ω/ℚ)) {u : DiscreteUnits Ω} (hu : m • u = 0) :
    galUnitsRep γ u = galUnitsRep (g * γ * g⁻¹) u := by sorry

lemma shift_indep_of_distribution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {Λ : Finset Nat.Primes → (Nat.Primes → R) → (QZ → R) →ₗ[R] V}
    {L : ∀ q : Nat.Primes, (ZMod q)ˣ → R} {I : Finset Nat.Primes} {F : QZ → R}
    (Λ_insert : ∀ {q : Nat.Primes} {S : Finset Nat.Primes}, q ∉ S →
      ∀ (d : Nat.Primes → R) (G : QZ → R),
      Λ (insert q S) d G = Λ S d fun x : QZ ↦ ∑ u : (ZMod q)ˣ, (L q u - d q) * G (x + ofZMod q u))
    (Λ_congr : ∀ {S : Finset Nat.Primes} {d f : Nat.Primes → R}, S ⊆ I → (∀ q ∈ S, f q = d q) →
      ∀ {G G' : QZ → R}, (∀ x : QZ, G x = G' x) → Λ S d G = Λ S f G')
    (distr : ∀ r ∈ I, ∀ S ⊆ I, r ∉ S → ∀ d : Nat.Primes → R, ∃ f : Nat.Primes → R,
      Λ S d (fun x : QZ ↦ ∑ b : ZMod r, F (x + ofZMod r b)) = Λ S f F)
    {S : Finset Nat.Primes} (hS : S ⊆ I) {d f : Nat.Primes → R} :
    Λ S d F = Λ S f F := by sorry

section Derivative

variable (ψ e L S d) in

noncomputable def derivativeSum : (QZ → ZMod (l ^ n)) →ₗ[ZMod (l ^ n)] QuotSpan (l ^ n : O) :=
  (∑ a : (ZMod (N * l ^ n))ˣ,
      LinearMap.smulRight
        ((a : ZMod (N * l ^ n)).val ^ e • LinearMap.proj (ofZMod (N * l ^ n) a))
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O))) ∘ₗ
    asAlgebraHom (ofDistribMulAction (ZMod (l ^ n)) (Multiplicative QZ)ᵈᵐᵃ (QZ → ZMod (l ^ n)))
      (∏ q ∈ S, ∑ u : (ZMod q)ˣ,
        MonoidAlgebra.single (DomMulAct.mk (ofAdd (ofZMod q u))) ((L q u).toAdd - d q))

omit [Algebra ℤ_[l] O] in

lemma derivativeSum_empty :
    derivativeSum e ψ L ∅ d G = ∑ a : (ZMod (N * l ^ n))ˣ,
      (((a : ZMod (N * l ^ n)).val ^ e : ℕ) * G (ofZMod (N * l ^ n) a)) •
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O)) := by sorry

omit [Algebra ℤ_[l] O] in

lemma derivativeSum_insert {q : Nat.Primes} (hq : q ∉ S) :
    derivativeSum e ψ L (insert q S) d G =
      derivativeSum e ψ L S d fun x : QZ ↦
        ∑ u : (ZMod q)ˣ, ((L q u).toAdd - d q) * G (x + ofZMod q u) := by sorry

lemma cyclotomicPowDirichlet_smul_derivativeSum (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M)
    (hg : (cyclotomicCharMod Ω (N * l ^ n) g : ZMod (N * l ^ n)) = a)
    (hf : ∀ q ∈ S, ∃ v : (ZMod q)ˣ, f q = (L q v).toAdd + d q ∧ (v : ZMod q) = a)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' (a • x)) :
    (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L S d G =
      derivativeSum e ψ L S f G' := by sorry

lemma derivativeSum_eq_of_prime (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M) {r : Nat.Primes}
    (hr : r ≡ 1 [MOD N * l ^ n]) (hrS : r ∉ S)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' ((r : ℕ) • x)) :
    derivativeSum e ψ L S d G =
      derivativeSum e ψ L S
        (fun q : Nat.Primes ↦ (L q (invFun Units.val ((r : ℕ) : ZMod q))).toAdd + d q) G' := by sorry

lemma derivativeSum_congr (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M)
    (hf : ∀ q ∈ S, f q = d q) (hG : ∀ {x : QZ}, M • x = 0 → G x = G' x) :
    derivativeSum e ψ L S d G = derivativeSum e ψ L S f G' := by sorry

lemma exists_cyclotomicPowDirichlet_smul_derivativeSum [NeZero M] (hM : N * l ^ n ∣ M)
    (hS : ∀ q ∈ S, (q : ℕ) ∣ M) (hg : (cyclotomicCharMod Ω M g : ZMod M) = a)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' (a • x)) :
    ∃ f : Nat.Primes → ZMod (l ^ n),
      (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L S d G =
        derivativeSum e ψ L S f G' := by sorry

lemma sub_one_smul_sum_eq_zero (hM : N * l ^ n ∣ M)
    (hg : (cyclotomicCharMod Ω (N * l ^ n) g : ZMod (N * l ^ n)) = a) {s : QZ → ℤ}
    (hG : ∀ {x : QZ}, M • x = 0 → a • (s x : ZMod (l ^ n)) - G x = s (a • x))
    (h_zero : derivativeSum e ψ L ∅ d G = 0) :
    (cyclotomicPowDirichlet l (e + 1) ψ g - 1 : O) •
        ((∑ u : (ZMod (N * l ^ n))ˣ, s (ofZMod (N * l ^ n) u) *
            ((u : ZMod (N * l ^ n)).val ^ e * ψ (u : ZMod (N * l ^ n)).val) : O) :
          QuotSpan (l ^ n : O)) =
      (0 : QuotSpan (l ^ n : O)) := by sorry

end Derivative

section CommutatorLog

noncomputable def commutatorLog (m : ℕ) [NeZero m] (γ : Gal(Ω/ℚ)) (y : DiscreteUnits Ω)
    (g : Gal(Ω/ℚ)) : ZMod m :=
  invFun (rootPowHom Ω m).1 (galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y)

lemma rootPowHom_commutatorLog (hy : m • (galUnitsRep (γ⁻¹ * conj g γ) y - y) = 0) :
    (rootPowHom Ω m).val (commutatorLog m γ y g) =
      galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y := by sorry

lemma isLocallyConstant_commutatorLog : IsLocallyConstant (commutatorLog m γ y) := by sorry

lemma nsmul_exponent_eq_sub {g' : Gal(Ω/ℚ)} {y' : DiscreteUnits Ω} {t s s' : ZMod m}
    (hg : (cyclotomicCharMod Ω m g : ZMod m) = a) (hgy : m • (galUnitsRep g y - y') = 0)
    (ht : (rootPowHom Ω m).val t = galUnitsRep γ y - galUnitsRep (g' * γ * g'⁻¹) y)
    (hs : (rootPowHom Ω m).val s = galUnitsRep γ y' - galUnitsRep (g * g' * γ * (g * g')⁻¹) y')
    (hs' : (rootPowHom Ω m).val s' = galUnitsRep γ y' - galUnitsRep (g * γ * g⁻¹) y') :
    a • t = s - s' := by sorry

lemma exists_inertia_smul_add_ofZMod [NeZero M] {q : Nat.Primes} (hq : B.valuation (q : Ω) < 1)
    (hM : B.valuation M = 1) (v : (ZMod q)ˣ) :
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) B, ∀ x : QZ, M • x = 0 → ∀ u : ZMod q,
      (cyclotomicCharMod Ω (q * M) τ : ZMod (q * M)).val • (x + ofZMod q (v * u)) =
        x + ofZMod q u := by sorry

lemma exponent_eq_of_inertia {γ : Gal(Ω/ℚ)} {y y' r : DiscreteUnits Ω} {b t : ZMod m} {s s' : ℤ}
    (hg : IsFrob B 1 g) (hm : B.valuation m = 1) (hγ : (cyclotomicCharMod Ω m γ : ZMod m) = a)
    (hr : galUnitsRep g r - r = (rootPowHom Ω m).val b)
    (hgy : m • (galUnitsRep g y - y) = 0) (hγy : m • (galUnitsRep γ y - y') = 0)
    (hy : B.valuation ((m • (y - s • r)).toMul : Ω) = 1)
    (hy' : B.valuation ((m • (y' - s' • r)).toMul : Ω) = 1)
    (ht : (rootPowHom Ω m).val t = galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y) :
    a • (s * b) - t = s' * b := by sorry

end CommutatorLog

section Telescoping

lemma telescoping_mem_principalUnits (hτ : IsFrob B 1 τ) (hφ : IsFrob B q φ)
    (h_unit : ∀ b : ZMod q, B.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ b : ZMod q, m • (Y b - Y 0) ∈ principalUnits B)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) :
    ∑ b : ZMod q, Y b - galUnitsRep φ (Y 0) +
        ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep τ (Y (v * u)) - Y u) ∈
      principalUnits B := by sorry

open Pointwise in

lemma derivative_sub_frob_mem_principalUnits (γ : Gal(Ω/ℚ)) (hq : B.valuation (q : Ω) < 1)
    (hτ : IsFrob B 1 τ) (hφ : IsFrob B q φ)
    (h_unit : ∀ A : ClosurePlace, A.valuation (q : Ω) < 1 →
      ∀ b : ZMod q, A.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A : ClosurePlace, A.valuation (q : Ω) < 1 →
      ∀ b : ZMod q, m • (Y b - Y 0) ∈ principalUnits A)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1)
    (hφY : m • (galUnitsRep φ (Y 0) - y) = 0)
    (hτY : ∀ u : ZMod q, m • (galUnitsRep τ (Y (v * u)) - Y u) = 0)
    (h_dist : IsOfFinAddOrder (m • (∑ b : ZMod q, Y b - y))) :
    ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep γ (Y u) - galUnitsRep (τ * γ * τ⁻¹) (Y u)) -
      (galUnitsRep γ y - galUnitsRep (φ * γ * φ⁻¹) y) ∈ principalUnits B := by sorry

end Telescoping

end

section Cocycles

variable {O : Type} [CommRing O] {B : ClosurePlace} {M N l n e : ℕ} [NeZero N] [Fact l.Prime]
  [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {p : Nat.Primes} {c : ℕ} {γ : Gal(Ω/ℚ)} {y : QZ → DiscreteUnits Ω} [NeZero M]

structure IsKolyvaginSystem {V : Type} [AddCommGroup V] [Module O V] (χ : Gal(Ω/ℚ) →* Oˣ)
    (γ : Gal(Ω/ℚ)) (N l : ℕ) [NeZero N] (p : Nat.Primes) (P : Finset Nat.Primes)
    (κ : Finset Nat.Primes → Gal(Ω/ℚ) → V) : Prop where

  mem_vanishingCocycles : ∀ S ⊆ P, κ S ∈ vanishingCocycles χ V (inertiaOff N l (insert p S))

  apply_eq_zero : ∀ S ⊆ P, κ S γ = 0

  exists_mem_inertiaGroup_eq : ∀ S ⊆ P, ∀ q ∈ P, q ∉ S →
    ∀ (A : ClosurePlace) (φ : Gal(Ω/ℚ)), IsFrob A q φ → A.valuation (q : Ω) < 1 →
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) A, κ (insert q S) τ = κ S φ

omit [Fact l.Prime] in

private lemma nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {x : QZ} (hx : M • x = 0) (σ : Gal(Ω/ℚ)) (a : ℕ)
    (ha : (cyclotomicCharMod Ω M σ).val = a) :
    l ^ n • (galUnitsRep σ (y x) - y (a • x)) = 0 := by sorry

private lemma rootPowHom_commutatorLog_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {x : QZ} (hx : M • x = 0) (g : Gal(Ω/ℚ)) :
    (rootPowHom Ω (l ^ n)).val (commutatorLog (l ^ n) γ (y x) g) =
      galUnitsRep γ (y x) - galUnitsRep (g * γ * g⁻¹) (y x) := by sorry

private lemma sum_commutatorLog_add_ofZMod_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {r : Nat.Primes} (hrM : (r : ℕ) ∣ M)
    (hr_one : (r : ℕ) ≡ 1 [MOD c]) (g : Gal(Ω/ℚ)) {x : QZ} (hx : M • x = 0) :
    ∑ b : ZMod r, commutatorLog (l ^ n) γ (y (x + ofZMod r b)) g =
      commutatorLog (l ^ n) γ (y ((r : ℕ) • x)) g := by sorry

private lemma derivativeSum_commutatorLog_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    (g : Gal(Ω/ℚ)) {S : Finset Nat.Primes} (hS : S ⊆ I) (d f : Nat.Primes → ZMod (l ^ n)) :
    derivativeSum e ψ L S d (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) =
      derivativeSum e ψ L S f (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) := by sorry

private lemma nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : l ^ n ∣ M) {a : ℕ}
    (ha : (cyclotomicCharMod Ω M γ).val = a) {g : Gal(Ω/ℚ)} {A : ClosurePlace}
    (hg_cyc : cyclotomicCharMod Ω M g = 1) (hg_inertia : IsFrob A 1 g)
    (hl : A.valuation (l ^ n : ℕ) = 1) {b : ZMod (l ^ n)} {r : DiscreteUnits Ω}
    (hr : galUnitsRep g r - r = (rootPowHom Ω (l ^ n)).val b)
    (h_unit : ∀ {x : QZ}, M • x = 0 → A.valuation (l ^ n • (y x - floorDiff c x • r)).toMul.val = 1)
    {x : QZ} (hx : M • x = 0) :
    a • (floorDiff c x * b) - commutatorLog (l ^ n) γ (y x) g = floorDiff c (a • x) * b := by sorry

private lemma cyclotomicPowDirichlet_sub_one_smul_sum_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c (N * l ^ n) (l ^ n • y)) (hpB : B.valuation p < 1)
    (hp_one : (p : ℕ) ≡ 1 [MOD N * l ^ n])
    (h_vanish : ∀ τ ∈ inertiaGroup Gal(Ω/ℚ) B,
      derivativeSum e ψ L ∅ 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) τ) = 0) :
    (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) •
        ((∑ a : (ZMod (N * l ^ n))ˣ, floorDiff c (ofZMod (N * l ^ n) a) *
            ((a : ZMod (N * l ^ n)).val ^ e * ψ (a : ZMod (N * l ^ n)).val) : O) :
          QuotSpan (l ^ n : O)) =
      (0 : QuotSpan (l ^ n : O)) := by sorry

private lemma derivativeSum_commutatorLog_mul_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    (g g' : Gal(Ω/ℚ)) :
    derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) (g * g')) =
      derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) +
        (cyclotomicPowDirichlet l (e + 1) ψ g).val •
          derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g') := by sorry

private lemma derivativeSum_commutatorLog_self_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) :
    derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) γ) = 0 := by sorry

private lemma derivativeSum_commutatorLog_mem_vanishingCocycles_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {I : Finset Nat.Primes}
    (hM_eq : N * l ^ n * ∏ q ∈ I, (q : ℕ) = M) (hM : N * l ^ n ∣ M)
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) :
    (fun g : Gal(Ω/ℚ) ↦ derivativeSum e ψ L I 0 fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) ∈
      vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ n : O))
        (inertiaOff N l (insert p I)) := by sorry

private lemma sum_mul_commutatorLog_eq_of_isJacobiFamily {q : Nat.Primes}
    (hJ : IsJacobiFamily p B c M (l ^ n • y))
    (hJ_q : IsJacobiFamily p B c ((q : ℕ) * M) (l ^ n • y)) (hM : l ^ n ∣ M)
    (hq_cop : (q : ℕ).Coprime M) (hq_one : (q : ℕ) ≡ 1 [MOD c]) (hpq : (p : ℕ) ≡ 1 [MOD q])
    {v : (ZMod q)ˣ} (hv : L q v = ofAdd 1) {A : ClosurePlace} (hqA : A.valuation (q : Ω) < 1)
    {τ φ : Gal(Ω/ℚ)} (hτ : τ ∈ inertiaGroup Gal(Ω/ℚ) A)
    (hτ_cyc : ∀ x : QZ, M • x = 0 → ∀ u : ZMod q,
      (cyclotomicCharMod Ω ((q : ℕ) * M) τ : ZMod ((q : ℕ) * M)).val • (x + ofZMod q (v * u)) =
        x + ofZMod q u)
    (hφ : IsFrob A q φ) {x : QZ} (hx : M • x = 0) :
    ∑ u : (ZMod q)ˣ, (L q u).toAdd * commutatorLog (l ^ n) γ (y (x + ofZMod q u)) τ =
      commutatorLog (l ^ n) γ (y ((q : ℕ) • x)) φ := by sorry

private lemma exists_mem_inertiaGroup_derivativeSum_insert_eq_of_isJacobiFamily
    (hJ : ∀ (M' : ℕ) [NeZero M'], (p : ℕ) ≡ 1 [MOD M'] → IsJacobiFamily p B c M' (l ^ n • y))
    {I : Finset Nat.Primes} (hM_eq : N * l ^ n * ∏ r ∈ I, (r : ℕ) = M) (hM : N * l ^ n ∣ M)
    (hI_dvd : ∀ r ∈ I, (r : ℕ) ∣ M) (hpM : (p : ℕ) ≡ 1 [MOD M])
    (hI_one : ∀ r ∈ I, (r : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    {q : Nat.Primes} (hq_one : (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) (hqI : q ∉ I)
    (hpq : (p : ℕ) ≡ 1 [MOD q]) (hL : ∃ v : (ZMod q)ˣ, L q v = ofAdd 1) {A : ClosurePlace}
    {φ : Gal(Ω/ℚ)} (hφ : IsFrob A q φ) (hqA : A.valuation (q : Ω) < 1) :
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) A,
      derivativeSum e ψ L (insert q I) 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) τ) =
        derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) φ) := by sorry

end Cocycles

lemma exists_isKolyvaginSystem {O : Type} [CommRing O] {B : ClosurePlace} {N l n : ℕ} [NeZero N]
    [Fact l.Prime] [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N} (e c : ℕ) (γ : Gal(Ω/ℚ))
    {P : Finset Nat.Primes} (hP_one : ∀ q ∈ P, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    {p : Nat.Primes} (hp_one : (p : ℕ) ≡ 1 [MOD N * l ^ n * ∏ q ∈ P, (q : ℕ)])
    (hpB : B.valuation (p : Ω) < 1) :
    ∃ κ : Finset Nat.Primes → Gal(Ω/ℚ) → QuotSpan (l ^ n : O),
      IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p P κ ∧
      ((∀ τ ∈ inertiaGroup Gal(Ω/ℚ) B, κ ∅ τ = 0) →
        (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) •
            ((∑ a : (ZMod (N * l ^ n))ˣ, floorDiff c (ofZMod (N * l ^ n) a) *
                ((a : ZMod (N * l ^ n)).val ^ e * ψ (a : ZMod (N * l ^ n)).val) : O) :
              QuotSpan (l ^ n : O)) =
          (0 : QuotSpan (l ^ n : O))) := by sorry

end New.OddPart
