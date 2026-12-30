import Lib.PadicComparison.Completion
import Lib.PadicComparison.ToricTower

noncomputable section

section DividedPowerEnvelope

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct Perfection
  WittVector IsScalarTower nonZeroDivisors AlgHom DFunLike

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p :=

  Ideal.Quotient.lift (pdIdeal S) ((frobenius _ p).comp (mk _)) fun _ hx ↦
    (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' le_rfl).natCast.trans (hx p))

lemma IsCompleteTorsionFree.p_mem_pdIdeal (h : IsCompleteTorsionFree S) : ↑p ∈ pdIdeal S := by sorry

lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk (h : IsCompleteTorsionFree S) :
    IsLocalHom (pdQuotientMk S) := by sorry

lemma IsCompleteTorsionFree.monoidHom_lift_bijective (h : IsCompleteTorsionFree S) :
    Bijective ((pdQuotientMk S).toMonoidHom.comp : (M →* S) → (M →* S ⧸ pdIdeal S)) := by sorry

lemma IsCompleteTorsionFree.existsUnique_witt_lift (h : IsCompleteTorsionFree S) {b : Type*}
    [CommRing b] [PerfectRing b p] (hp_zero : (p : b) = 0) (f : b →+* S ⧸ pdIdeal S) :
    ∃! g : WittVector p b →+* S, ∀ x : WittVector p b, pdQuotientMk S (g x) = f (x.coeff 0) := by sorry

omit [ThePrime p] in

lemma IsCompletionBijective.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W)
    (hκ : IsCompletionBijective p κ.hom.toLinearMap) (hX : IsAdicComplete (span {(p : X)}) X) :
    Bijective (fun g : W ⟶ X ↦ κ ≫ g : (W ⟶ X) → (C ⟶ X)) := by sorry

instance : CoeSort (CrysTest S) Type := ⟨(·.obj)⟩

instance : HasUniqueDiv E := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "hp", "S", "inst._@.Lib.PadicComparison.Crystalline.DividedPowerEnvelope.367365967._hygCtx._hyg.9", "E"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : E ⧸ pdIdeal E) = 0 := by sorry

variable (S) (J : Set T)

def preEnvelope : Subalgebra T (T ⊗[ℤ] ℚ) := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n : ℕ)}

abbrev Envelope : CrysTest S where
  obj := CommAlgCat.of S (PrincipalCompletion (preEnvelope J) p)
  property := isCompleteTorsionFree_completion fun x y hxy ↦ by

    have h_unit : IsUnit (includeRight (p : ℚ) : T ⊗[ℤ] ℚ) :=
      (isUnit_of_invertible _).map includeRight
    exact Subtype.ext (h_unit.mul_left_cancel (by simpa using congrArg Subtype.val hxy))

lemma Envelope.existsUnique_lift {B : CrysTest S} (h : T →ₐ[S] B.obj)
    (hJ : ∀ x ∈ J, h x ∈ pdIdeal B.obj) :
    ∃! g : Envelope S J ⟶ B, g.hom.hom.comp (toAlgHom S T (Envelope S J).obj) = h := by sorry

lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) :
    algebraMap T (Envelope S J) x ∈ pdIdeal (Envelope S J) := by sorry

end New.Variety

end DividedPowerEnvelope

section DividedPowerLine

open Module Submodule Nat Polynomial Function Set Algebra LinearMap TensorProduct algebraMap

namespace New.Variety

variable {p : ℕ} [ThePrime p] {A : Type} [CommRing A] (B : CrysTest A)
  {T I : Type*} [CommRing T] [Algebra B T]

lemma exists_preEnvelope_basis (z : T) (b : Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : t - v = z) :
    ∃ (y : ℕ → preEnvelope {z}) (c : Basis (I × ℕ) B (preEnvelope {z})),

      (∀ (a : I) (n : ℕ), c (a, n) = u a * y n) ∧

      ∀ n : ℕ, z ^ n = n ! * y n := by sorry

lemma exists_map_dividedPow_succ (E : CrysTest A) (γ : E →+* E) {x z : E} {y : ℕ → E}
    (hy : ∀ n : ℕ, x ^ n = n ! * y n) (hγ : γ x = x + p ^ 3 * z) (n : ℕ) :
    ∃ w : E, γ (y (n + 1)) = y (n + 1) + p ^ 3 * z * (y n + p * w) := by sorry

lemma IsCompleteTorsionFree.bijective_one_sub_smul {E : Type} [CommRing E] [Algebra B E]
    (hE : IsCompleteTorsionFree E) (W : End B E) :
    Bijective (1 - (p : B) • W : End B E) := by sorry

lemma koszulExact_of_bijective_sub {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {m : N →ₗ[K] M} {κ κ' : M →ₗ[K] N} {γ S G V : End K M}
    (hκ : κ ∘ₗ m = LinearMap.id) (hγ : γ ∘ₗ m = m) (hS : Bijective (γ ∘ₗ S - S : End K M))
    (hV : Bijective V) (hG : m ∘ₗ κ' - V = S ∘ₗ G) :
    KoszulExact m γ := by sorry

lemma koszulExact_baseChange_of_sub_comp_eq_smul {K : Type} [CommRing K] [Algebra A K]
    (E : CrysTest A) [Algebra B E] [IsScalarTower A B E] {v : E.obj} {t : B.obj} {q : A}
    (hv_unit : IsUnit v) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    {κ : E →ₗ[B] B} {S G W : End B E}
    (hκ_comp : κ ∘ₗ Algebra.linearMap B E = .id)
    (hγ_comp : γ.toLinearMap ∘ₗ Algebra.linearMap B E = Algebra.linearMap B E)
    (hS : γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W))
    (hG : Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by sorry

lemma koszulExact_pd_line {K : Type} [CommRing K] [Algebra A K] (E : CrysTest A) [Algebra B E]
    [IsScalarTower A B E] [Zero I] {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : IsCompletionBijective p j) {u : I → E} {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A}
    (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hv_unit : IsUnit v) (hu_zero : u 0 = 1)
    (hq_dvd : (p : A) ^ 3 ∣ q) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a : I, a ≠ 0 → ∃ η : A, γ (u a) = (η + 1) • u a ∧ p * η ∣ q) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by sorry

end New.Variety

end DividedPowerLine

end
