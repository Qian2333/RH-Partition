import Lib.Base

noncomputable section

namespace New

open Ideal Padic

class ThePrime (p : outParam ℕ) : Prop extends Fact p.Prime

class PadicField (F : Type*) (p : outParam ℕ) [Fact p.Prime] [NormedField F] extends
  NormedAlgebra ℚ_[p] F

class PadicIso (ℓ : outParam ℕ) [Fact ℓ.Prime] where

  ιℓ : ℂ ≃+* PadicAlgCl ℓ

export PadicIso (ιℓ)

class PadicPlace (p : outParam ℕ) [Fact p.Prime] where

  ιₚ : ℂ →+* ℂ_[p]

export PadicPlace (ιₚ)

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

noncomputable instance : PadicField ℂ_[p] p where

noncomputable instance : PadicField (PadicAlgCl p) p where

lemma norm_p_eq_inv : ‖(p : F)‖ = (↑p)⁻¹ := by sorry

lemma norm_p_lt_one : ‖(p : F)‖ < 1 := by sorry

noncomputable def valRingCp (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).integer

@[simp]
lemma mem_valRingCp {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := by sorry

@[simp]
lemma valRingCp.algebraMap_apply (x : valRingCp p) : algebraMap (valRingCp p) ℂ_[p] x = x := by sorry

lemma valRingCp.dvd_iff_norm_le (x y : valRingCp p) : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by sorry

lemma valRingCp.isClosed : IsClosed (valRingCp p : Set ℂ_[p]) := by sorry

instance : ValuationRing (valRingCp p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.General.Algebra.AdicCompletion.3228674071._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsFractionRing (valRingCp p) ℂ_[p] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.General.Algebra.AdicCompletion.2678298282._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsLocalRing (valRingCp p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.General.Algebra.AdicCompletion.559285346._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : IsIntegrallyClosed (valRingCp p) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.General.Algebra.AdicCompletion.299475105._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Module.Flat (valRingCp p) ℂ_[p] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.General.Algebra.AdicCompletion.1344078850._hygCtx._hyg.23"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma _root_.Nat.Coprime.norm_natCast_eq_one (h_coprime : p.Coprime n) (F : Type*)
    [NormedField F] [PadicField F p] : ‖(n : F)‖ = 1 := by sorry

lemma pow_dvd_of_map {ϖ : S} {T : R → S} (hT : ∀ a : R, T (π * a) = ϖ * T a)
    (hϖ : ϖ ∈ nonZeroDivisors S) (h_one : ∀ a : R, ϖ ∣ T a → π ∣ a) (h_pow : ϖ ^ n ∣ T x) :
    π ^ n ∣ x := by sorry

lemma smodEq_span_pow_iff_dvd :
    x ≡ y [SMOD ((span {π} : Ideal R) ^ n • ⊤ : Ideal R)] ↔ π ^ n ∣ x - y := by sorry

lemma eq_of_forall_pow_dvd_sub (π : R) [IsHausdorff (span {π}) R]
    (h_dvd : ∀ n : ℕ, π ^ n ∣ x - y) : x = y := by sorry

lemma isUnit_of_dvd_sub [IsAdicComplete (span {π}) R] (hy : IsUnit y) (h_dvd : π ∣ x - y) :
    IsUnit x := by sorry

omit [Fact p.Prime] in

lemma isAdicComplete_over_base [Algebra S R] (h_complete : IsAdicComplete (span {(p : R)}) R) :
    IsAdicComplete (span {(p : S)}) R := by sorry

def shiftDiff (π : R) (x : ℕ → N) (j : ℕ) : N := x j - π • x (j + 1)

lemma shiftDiff_apply (π : R) (u : ℕ → N) (j : ℕ) : shiftDiff N π u j = u j - π • u (j + 1) := by sorry

lemma isPrecomplete_of_shiftDiff_surjective (hx : (shiftDiff R x).Surjective)
    (hy : (shiftDiff R y).Surjective) : IsPrecomplete (span {x, y}) R := by sorry

end New

lemma New.Adic.ringHom_ext_of_approx {p : ℕ} {A R : Type*} [CommRing A] [CommRing R]
    [IsHausdorff (.span {(p : R)}) R] {F G : A →+* R}
    (h_approx : ∀ (a : A) (n : ℕ), ∃ b : A, F b = G b ∧ (p : A) ^ n ∣ a - b) : F = G := by sorry

namespace New

section RingActions

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

@[irreducible]
def adicMap (h : I ≤ comap f J) : AdicCompletion I R →+* AdicCompletion J S :=

  liftRingHom J (fun n ↦ (quotientMap (J ^ n) f (by grw [← le_comap_pow, ← h])).comp (evalₐ I n))
    fun {m n} hmn ↦ by

      ext x
      obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
      have h_sub : a n - a m ∈ I ^ m := by simpa using SModEq.sub_mem.1 (a.2 hmn).symm
      simpa [Quotient.factorPow, Ideal.Quotient.eq] using
        le_comap_pow f m (pow_right_mono h m h_sub)

@[simp]
lemma evalₐ_adicMap (h : I ≤ comap f J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicMap f h x) = quotientMap (J ^ n) f (by grw [h, le_comap_pow]) (evalₐ I n x) := by sorry

@[simp]
lemma adicMap_algebraMap (h : I ≤ comap f J) (x : R) :
    adicMap f h (x : AdicCompletion I R) = (f x : AdicCompletion J S) := by sorry

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

abbrev actionOfHoms (h_one : f 1 = 1) (h_mul : ∀ a b : M, f (a * b) = f a * f b) :
    MulSemiringAction M B :=
  { MulSemiringAction.compHom B { toFun := f, map_one' := h_one, map_mul' := h_mul } with
    smul := fun m ↦ f m }

@[simp]
lemma smul_natCast' (n : ℕ) : m • (n : R) = n := by sorry

abbrev extendAction (hf : ∀ (m : M) (a : R), f m (i a) = i (m • a))
    (h_ext : ∀ {F G : B →+* B}, (∀ a : R, F (i a) = G (i a)) → F = G) :
    MulSemiringAction M B :=
  actionOfHoms M f (h_ext (by simp [hf])) fun a b ↦ h_ext (by simp [hf, mul_smul])

abbrev locAction (x : R) [Algebra R B] [Away x B]
    (h_unit : ∀ m : M, IsUnit ((algebraMap R B).comp (toRingHom M R m) x)) :
    MulSemiringAction M B :=
  extendAction M (algebraMap R B) (fun m ↦ Away.lift x (h_unit m)) (by simp) fun h_eq ↦
    ringHom_ext (Submonoid.powers x) (RingHom.ext h_eq)

instance (priority := 50) wittAction (p : ℕ) [Fact p.Prime] :
    MulSemiringAction M (WittVector p R) :=
  actionOfHoms M (WittVector.map <| toRingHom M R ·) (by aesop) (by aesop (add simp mul_smul))

variable {M} [SMul M A]

instance : SMulDistribClass M R R := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["M", "R", "inst._@.Lib.General.Algebra.AdicCompletion.3655229247._hygCtx._hyg.5", "inst._@.Lib.General.Algebra.AdicCompletion.3655229247._hygCtx._hyg.8", "inst._@.Lib.General.Algebra.AdicCompletion.3655229247._hygCtx._hyg.11"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) :
    m • (a : R) = ↑(m • a) := by sorry

lemma smulDistribClass_of_tower [Algebra A B] [Algebra B R] [IsScalarTower A B R]
    [MulSemiringAction M B] [SMulDistribClass M A B]
    (h_equiv : ∀ {m : M} (b : B), m • (b : R) = ↑(m • b)) :
    SMulDistribClass M A R := by sorry

abbrev PrincipalCompletion.{u} (R : Type u) [CommRing R] (π : R) : Type u :=
  AdicCompletion (span {π}) R

namespace Adic

variable (x : PrincipalCompletion R π)

@[local simp]
lemma pow_dvd_iff_evalₐ_eq_zero (n : ℕ) :
    (π : AdicCompletion (span {π}) R) ^ n ∣ x ↔ evalₐ (span {π}) n x = 0 := by sorry

lemma exists_approx (n : ℕ) : ∃ y : R, (π : AdicCompletion (span {π}) R) ^ n ∣ x - y := by sorry

variable {x} {X : Type*} [AddCommGroup X] [Module R X]

lemma pow_dvd_iff {n : ℕ} {y : R} :
    (π : PrincipalCompletion R π) ^ n ∣ (y : PrincipalCompletion R π) ↔ π ^ n ∣ y := by sorry

lemma eq_zero_of_forall_pow_dvd (h_dvd : ∀ n : ℕ, (π : AdicCompletion (span {π}) R) ^ n ∣ x) :
    x = 0 := by sorry

lemma isAdicComplete :
    IsAdicComplete (span {(π : PrincipalCompletion R π)}) (PrincipalCompletion R π) := by sorry

lemma isSMulRegular_completion {n : ℕ} (h_reg : IsSMulRegular X n) :
    IsSMulRegular (AdicCompletion (span {(n : R)}) X) n := by sorry

end Adic

end RingActions

section AdicExtension

open Quot Ideal Submodule Finsupp AdicCompletion SModEq Function Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
instance [IsPrecomplete I S] [Module.Finite S M] : IsPrecomplete I M := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["S", "M", "inst._@.Lib.General.Algebra.AdicCompletion.3695923592._hygCtx._hyg.5", "inst._@.Lib.General.Algebra.AdicCompletion.3695923592._hygCtx._hyg.15", "inst._@.Lib.General.Algebra.AdicCompletion.3695923592._hygCtx._hyg.18", "I", "inst._@.Lib.General.Algebra.AdicCompletion.3695923592._hygCtx._hyg.45", "inst._@.Lib.General.Algebra.AdicCompletion.3695923592._hygCtx._hyg.49"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma isHausdorff_of_injective_pi [IsHausdorff I F] {ι : Type*} (f : M →ₗ[S] ι → F)
    (hf : Function.Injective f) : IsHausdorff I M := by sorry

lemma isAdicComplete_of_free [IsAdicComplete I S] [Free S M] [Module.Finite S M] :
    IsAdicComplete I M := by sorry

lemma exists_adic_extension (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
    (g : F →ₗ[S] C) (h_dense : Surjective (mkQ (I • ⊤) ∘ₗ β))
    (h_cont : ∀ n : ℕ, Submodule.comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, ∀ f : F, G (β f) = g f := by sorry

lemma mem_span_pair_smul_top {a b : S} {x : M} :
    x ∈ (Ideal.span {a, b} : Ideal S) • (⊤ : Submodule S M) ↔ ∃ u v : M, a • u + b • v = x := by sorry

lemma comap_span_pow_smul_le (β : F →ₗ[S] M) {a : S} (t : S)
    (h_one : Submodule.comap β (Ideal.span {a, t} • ⊤) ≤ Ideal.span {a, t} • ⊤)
    (h_div : ∀ y w : M, a • w = t • y → t = 0 ∨ ∃ c : M, a • c = y) (n : ℕ) :
    Submodule.comap β (Ideal.span {t ^ n, a} • ⊤) ≤ Ideal.span {t ^ n, a} • ⊤ := by sorry

lemma eq_zero_or_exists_pow_smul_eq {p z : S}
    (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) (n : ℕ) (y w : M) (h_eq : z ^ n • w = p • y) :
    p = 0 ∨ ∃ c : M, z ^ n • c = y := by sorry

structure Lift.AdicBasis.{u} (M : Type u) [AddCommGroup M] [Module S M] where

  (Index : Type u)

  (b : Index → M)

  (coord : Index → M →ₗ[S] S)

  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)

  dual (i : Index) (f : Index →₀ S) : coord i (linearCombination S b f) = f i

lemma Lift.exists_adicBasis {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c) (t : Set M)
    (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) :
    ∃ c : AdicBasis I M, t ⊆ Set.range c.b := by sorry

end AdicExtension

end New

lemma New.free_finite_of_rank_le {S M : Type} [CommRing S] [Nontrivial S] [AddCommGroup M]
    [Module S M] {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (h_sep : IsHausdorff I M)
    (hz : ∀ x y : M, z • x = p • y → ∃ w : M, x = p • w) (d : ℕ) (h_rank : Module.rank S M ≤ d)
    (hp : ∀ x : M, p • x = 0 → p = 0 ∨ x = 0) :
    Module.Free S M ∧ Module.Finite S M := by sorry

namespace New.Period

open Ideal Submodule

abbrev nsmulRange (n : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) n).range

variable {X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [CommRing S] [Module S X] [Module S Y]
  {p : ℕ}

lemma nsmulRange.map_mem (f : X →ₗ[S] Y) {n : ℕ} {x : X} :
    x ∈ nsmulRange n X → f x ∈ nsmulRange n Y := by sorry

lemma nsmulRange.mem_span_pow_smul_top_iff {k : ℕ} {x : X} :
    x ∈ Ideal.span {(p : S)} ^ k • (⊤ : Submodule S X) ↔ x ∈ nsmulRange (p ^ k) X := by sorry

end New.Period

namespace New.Lift.AdicBasis

open Finsupp Submodule AdicCompletion

variable {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S} (c : AdicBasis I A)

lemma coord_sub_mem_pow {n : ℕ} {y : A} {f : c.Index →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : c.Index) :
    c.coord i y - f i ∈ I ^ n := by sorry

lemma eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset c.Index in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by sorry

lemma mem_of_coord {P : Submodule S A} {n : ℕ} {y : A} (hP : I ^ n • ⊤ ≤ P)
    (h : ∀ i : c.Index, c.coord i y • c.b i ∈ P) :
    y ∈ P := by sorry

lemma eq_zero_of_coord [H : IsHausdorff I A] {y : A} (h : ∀ i : c.Index, c.coord i y = 0) :
    y = 0 := by sorry

end New.Lift.AdicBasis

namespace New

open IsHausdorff AdicCompletion Submodule

variable {R R' N M : Type*} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R' M] {π : R} {π' : R'}

instance [IsHausdorff (Ideal.span {π}) N] : Fact (shiftDiff N π).Injective := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "N", "inst._@.Lib.General.Algebra.AdicCompletion.3039806777._hygCtx._hyg.6", "inst._@.Lib.General.Algebra.AdicCompletion.3039806777._hygCtx._hyg.12", "inst._@.Lib.General.Algebra.AdicCompletion.3039806777._hygCtx._hyg.15", "π", "inst._@.Lib.General.Algebra.AdicCompletion.3039806777._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance [IsAdicComplete (Ideal.span {π}) N] : Fact (shiftDiff N π).Surjective := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "N", "inst._@.Lib.General.Algebra.AdicCompletion.2928433905._hygCtx._hyg.6", "inst._@.Lib.General.Algebra.AdicCompletion.2928433905._hygCtx._hyg.12", "inst._@.Lib.General.Algebra.AdicCompletion.2928433905._hygCtx._hyg.15", "π", "inst._@.Lib.General.Algebra.AdicCompletion.2928433905._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma mem_range_of_approx [s : Fact (shiftDiff N π).Surjective]
    [i : Fact (shiftDiff M π').Injective] (f : N →+ M) (hf : ∀ n : N, f (π • n) = π' • f n)
    {X : Type*} (g : X → M) (h : ∀ x : X, ∃ (n : N) (y : X), g x = f n + π' • g y) (x : X) :
    ∃ n : N, f n = g x := by sorry

lemma exists_eq_pow_mul_of_not_forall_dvd (π x : R) (h : ¬∀ n : ℕ, π ^ n ∣ x) :
    ∃ (n : ℕ) (c : R), x = π ^ n * c ∧ ¬π ∣ c := by sorry

end New

end
