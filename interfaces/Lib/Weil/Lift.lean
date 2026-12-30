import Lib.Adelic.AutomorphicForms.Cuspidality
import Lib.DiscreteSeries.Theta.BlockRule
import Lib.DiscreteSeries.Theta.LocalCorrespondence
import Lib.Weil.DualPair.ThetaLiftConvergence

noncomputable section

section Staircase

open Finset Function Fin Equiv Fintype

def New.staircaseWeight (n : Type) [Fintype n] {r : Type} (s : r → ℤˣ) (o : r → ℕ)
    (k : ℤˣ → ℕ → ℕ) (γ : ℤ) (c : r) : ℤ :=
  (FockDualPair.std (R := n) 1 s 0 γ).swap.vacuumWeight (s c) -
    s c * ∑ j ∈ Ioo (o c) (Fintype.card n), k (s c) j

def New.staircaseBlock {r n : Type} [Fintype r] [Fintype n] (s : r → ℤˣ) (o : r → ℕ) (l' : n → ℤ)
    (η : ℤˣ) (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (n × r) ℂ) :=
  Matrix.of fun i j : Fin p ↦ ∑ a : n, ∑ c : r,
    if decreasingPosition (η.val • l') a = i ∧ s c = η ∧ o c = j.val then .X (a, c) else 0

theorem New.sum_sigma_filter_eq_sum_mul_sum_Ioo (N : ℕ) (k : ℤˣ → ℕ → ℕ) (m : ℤˣ → ℕ) (w : ℤˣ → ℤ) :
    ∑ t : (Σ η : ℤˣ, Σ p : Fin N, Fin (k η p)), ∑ i : Fin t.2.1 with m t.1 = i.val, w t.1 =
      ∑ η : ℤˣ, w η * ∑ j ∈ Ioo (m η) N, k η j := by sorry

theorem New.exists_equiv_fin_eq_card_filter_lt {r : Type} [Fintype r] [DecidableEq r] {s : r → ℤˣ}
    {l : r → ℤ} (hl : Injective l) {o : r → ℕ}
    (ho : ∀ c : r, o c = #{d : r | s d = s c ∧ s c * l c < s c * l d}) (η : ℤˣ) :
    ∃ f : {c : r // s c = η} ≃ Fin (card {c : r // s c = η}),
      ∀ c : {c : r // s c = η}, f c = o c := by sorry

theorem New.exists_equiv_decreasingPosition_smul {n : Type} [Fintype n] [DecidableEq n] {l : n → ℤ}
    (hl : Injective l) (η : ℤˣ) :
    ∃ u : n ≃ Fin (Fintype.card n), ∀ a : n,
      decreasingPosition (η.val • l) a = u a ∧ decreasingPosition ((-η).val • l) a = (u a).rev := by sorry

theorem New.sign_eq_of_ne_zero_of_lt {N : ℕ} {k : ℤˣ → ℕ → ℕ}
    (hk_fit : ∀ i j : ℕ, N < i + j → k 1 i = 0 ∨ k (-1) j = 0) {x : ℤˣ → Fin N}
    (hx : ∀ η : ℤˣ, x (-η) = (x η).rev) {η μ : ℤˣ} {p q : ℕ} (hp : k η p ≠ 0) (hq : k μ q ≠ 0)
    (hxp : x η < p) (hxq : x μ < q) : η = μ := by sorry

theorem New.isJointHighest_prod_det_pow_staircaseWeight {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {s : r → ℤˣ} {γ γ' : ℤ} {ν : n → ℤ} {l : r → ℤ} {l' : n → ℤ}
    (hl : Injective l) (hl' : Injective l') {o : r → ℕ}
    (ho : ∀ c : r, o c = #{d : r | s d = s c ∧ s c * l c < s c * l d}) (k : ℤˣ → ℕ → ℕ)
    (hk_cols : ∀ (η : ℤˣ) (i : ℕ), card {c : r // s c = η} < i → i < card n → k η i = 0)
    (hk_fit : ∀ i j : ℕ, card n < i + j → k 1 i = 0 ∨ k (-1) j = 0)
    (hν : ∀ a : n, ν a = (FockDualPair.std (R := n) 1 s γ γ').vacuumWeight 1 +
      ∑ η : ℤˣ, η.val * ∑ j ∈ Ioo (decreasingPosition (η.val • l') a) (card n), k η j) :
    (FockDualPair.std 1 s γ γ').IsJointHighest l' (-l)
      (∏ η : ℤˣ, ∏ p : Fin (card n), (staircaseBlock s o l' η p).det ^ k η p)
      ν (staircaseWeight n s o k γ') := by sorry

end Staircase

namespace New

section Edge

open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fock Fintype Norms.L2Operator
  Complex CompactlySupported Set Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

abbrev negIf {α : Type*} [Neg α] (d : Bool) (l : α) : α := match d with
  | true => -l
  | false => l

theorem negIf_true {α : Type*} [Neg α] (l : α) : negIf true l = -l := by sorry

theorem negIf_false {α : Type*} [Neg α] (l : α) : negIf false l = l := by sorry

def ParamsCorrespond (s : n → ℤˣ) (t : n' → ℤˣ) : Prop :=
  ∀ w : InfinitePlace E, IsBlockRule (γ w) (γ' w) (toHCParam s (l w)) (toHCParam t (l' w))

def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) : MvPolynomial (n' × n) ℂ :=
  Classical.epsilon (IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w))

def jointHarmonic {E : Type} [Field E] [NumberField E] (γ γ' : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (s : n → ℤˣ) (t : n' → ℤˣ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, rename (w, ·) (jointHarmonicAt γ γ' l l' s t w)

variable {γ γ' l l'}

section Correspond

omit [CMType E] [WeilData E]

section

omit [DecidableEq n] [DecidableEq n']

theorem ParamsCorrespond.isMatch (h_corr : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w) := by sorry

theorem ParamsCorrespond.symm (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := by sorry

theorem ParamsCorrespond.neg (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (card n - γ ·) (card n' - γ' ·) (-l) (-l') (-s) t := by sorry

end

theorem isJointHarmonic_jointHarmonicAt {w : InfinitePlace E}
    (h_match : IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w)) :
    IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (jointHarmonicAt γ γ' l l' s t w) := by sorry

end Correspond

variable {E : Type} [Field E] [NumberField E] {γ γ' : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ} in

theorem ParamsCorrespond.prod_eq_smul_jointHarmonic (h_corr : ParamsCorrespond γ γ' l l' s t)
    (P : InfinitePlace E → MvPolynomial (n' × n) ℂ)
    (hP : ∀ w : InfinitePlace E, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (P w)) :
    ∃ c : ℂ, ∏ w : InfinitePlace E, rename (Prod.mk w) (P w) = c • jointHarmonic γ γ' l l' s t := by sorry

def ThetaKernel.HasRealPart {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
    (Θ : ThetaKernel (𝒮 V) S T)
    (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η)) : Prop :=
  ∀ (x : GInf E s) (y : GInf E t) (v : fockSpace (realSigns E η)) (f : 𝒮 V),
    Θ.ω ((x, 1), (y, 1)) (V.integrated v f) = V.integrated (Ω (x, y) v) f

structure IsHalfEdge : Prop where

  isCuspKernel_source : IsCuspKernel 0 e

  zetaIntegral_ne_zero : ∫ x : GInf E s, fockInner Φ (Ω (x, 1) Φ) * (conj (e x) / e 1) ≠ 0

  isForm_lift {V : Space E ι η} {S : Space E n s} {T : Space E n' t} {y : G E s → ℂ} {f : 𝒮 V}
    (Θ : ThetaKernel (𝒮 V) S T) (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm e y)
    (K : OpenSubgroup (Gf E n')) (h_level : HasLevel (S.lift Θ (V.integrated Φ f) y) K) :
    T.IsForm e' (S.lift Θ (V.integrated Φ f) y)

  exists_lift_eq_realConv (v : fockSpace (realSigns E η))
    (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T), Θ.HasRealPart Ω → S.IsForm e y →
      S.lift Θ (V.integrated v f) y = realConv α (S.lift Θ (V.integrated Φ f) y)

variable {Ω e e' Φ} in

theorem IsHalfEdge.lift_isForm_and_eq_realConv (h_edge : IsHalfEdge Ω e e' Φ)
    (v : fockSpace (realSigns E η)) (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T),
      (∀ (x : GInf E s) (x' : GInf E t) (u : fockSpace (realSigns E η)) (f' : 𝒮 V),
        Θ.ω ((x, 1), (x', 1)) (V.integrated u f') = V.integrated (Ω (x, x') u) f') →
      S.IsForm e y →
      let F : G E t → ℂ := S.lift Θ (V.integrated Φ f) y
      (∀ K : OpenSubgroup (Gf E n'), HasLevel F K → T.IsForm e' F) ∧
        S.lift Θ (V.integrated v f) y = realConv α F := by sorry

structure IsEdge extends IsHalfEdge Ω e e' Φ where

  swapped : IsHalfEdge (Ω ·.swap) (Star.star e') (Star.star e) Φ

variable {Ω}

section Oscillator

variable {π : InfinitePlace E → USign s →* fockSpace η →L[ℂ] fockSpace η}
  {π' : InfinitePlace E → USign t →* fockSpace η →L[ℂ] fockSpace η}
  {Φ : InfinitePlace E → MvPolynomial ι ℂ} [Nonempty n]

section

omit [WeilData E]

theorem integral_piTensor_eq_integratedRep {A : ℕ}
    (hπ : ∀ w : InfinitePlace E, IsUnitaryRep A (π w) fockInner)
    (k : InfinitePlace E → USign s → ℂ) (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (hk : ∀ w : InfinitePlace E, Integrable fun g : USign s ↦ k w g * ‖(g : Matrix n n ℂ)‖ ^ A)
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : fockSpace (realSigns E η) →L[ℂ] X) :
    let F (x : GInf E s) : X := T (piTensor fun w : InfinitePlace E ↦ k w (x w) • π w (x w) (v w))
    Integrable F ∧ ∫ x : GInf E s, F x =
      T (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (k w) (v w)) := by sorry

theorem integral_typeKernel_smul_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (L : fockSpace (realSigns E η) →L[ℂ] X) :
    Integrable (fun x : GInf E s ↦ typeKernel l s x • L (Ω (x, 1) (piTensor v))) ∧
      ∫ x : GInf E s, typeKernel l s x • L (Ω (x, 1) (piTensor v)) =
        L (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) := by sorry

omit [DecidableEq ι] in

theorem isCuspKernel_typeKernel_neg_of_isJointHarmonic {T : InfinitePlace E → FockDualPair s t ι}
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w)) :
    IsCuspKernel 0 (typeKernel (-l) s) := by sorry

end

theorem lift_piTensor_integratedRep {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    (v : InfinitePlace E → fockSpace η) (f : 𝒮 V) (g : G E t) :
    S.lift Θ (V.integrated (piTensor
      fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) f) y g =
      S.lift Θ (V.integrated (piTensor v) f) y g := by sorry

variable [Nonempty n']

theorem integral_mul_lift_eq_lift_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ} {f : 𝒮 V}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    {k : InfinitePlace E → USign t → ℂ} {v : InfinitePlace E → fockSpace η}
    (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (k_int : ∀ w : InfinitePlace E,
      Integrable fun g : USign t ↦ k w g * ‖(g : Matrix n' n' ℂ)‖ ^ card ι)
    (hk_proj : ∀ w : InfinitePlace E, integratedRep (π' w) (k w)
      (integratedRep (π w) (dsKernel (l w)) (polyVector η (Φ w))) =
        integratedRep (π w) (dsKernel (l w)) (v w)) (g : G E t) :
    let F : G E t → ℂ :=
      S.lift Θ (V.integrated (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) f) y
    Integrable (fun x : GInf E t ↦ (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1))) ∧
      ∫ x : GInf E t, (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1)) =
        S.lift Θ (V.integrated (piTensor v) f) y g := by sorry

omit [WeilData E] in

theorem integral_fockInner_mul_typeKernel_ne_zero {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w)) :
    let Φ₀ : fockSpace (realSigns E η) := piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)
    ∫ x : GInf E s, fockInner Φ₀ (Ω (x, 1) Φ₀) *
      (conj (typeKernel (-l) s x) / typeKernel (-l) s 1) ≠ 0 := by sorry

theorem isHalfEdge_of_oscillatorPair {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w)) :
    IsHalfEdge Ω (typeKernel (-l) s) (typeKernel l' t)
      (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) := by sorry

end Oscillator

theorem isEdge_of_isJointHarmonic {Φ : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    [Nonempty n] [Nonempty n']
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t)
      ↑(∏ w : InfinitePlace E, rename (w, ·) (Φ w)) := by sorry

theorem ParamsCorrespond.isEdge_jointHarmonic [Nonempty n] [Nonempty n']
    (h_corr : ParamsCorrespond γ γ' l l' s t) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t) := by sorry

end Edge

section Arrow

open ComplexConjugate Space InnerProductSpace Submodule LinearMap

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

def formLift : X →ₗ[ℂ] S.Form e →ₗ[ℂ] T.Form e' :=
  (K.liftBilin.compl₂ (S.rapidFunctions.toSubmodule.subtype.leftInverse ∘ₗ
    (S.formSubmodule e).subtype)).compr₂ (T.formSubmodule e').subtype.leftInverse

def IsArrow (φ : X) : Prop :=
  ∀ y : S.Form e, y.val ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ y)

variable {K e e'}

def conjForm {e' : GInf E s → ℂ} (h : e' = star e) : S.Form e →ₗ⋆[ℂ] S.Form e' :=
  (starLinearEquiv ℂ).toLinearMap.restrict fun F hF ↦ by
    subst h
    exact hF.conj

@[simp]
lemma coe_conjForm {e' : GInf E s → ℂ} (he' : e' = star e) (y : S.Form e) :
    (conjForm he' y : S.Form e') = fun g : G E s ↦ conj (y g) := by sorry

lemma IsEdge.isArrow [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) :
    IsArrow (pairThetaKer S T a b) e e' (integrated (S.hom T) Φ f) ∧
      IsArrow (pairThetaKer S T a b).swap (star e') (star e) (integrated (S.hom T) Φ f) := by sorry

lemma IsEdge.isForm_star_lift_swap [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) (y' : T.Form e') :
    S.IsForm e
      (star (lift (pairThetaKer S T a b).swap (integrated (S.hom T) Φ f) (star y'.val))) := by sorry

open MvPolynomial NumberField CompactlySupported in

lemma IsEdge.exists_petersson_lift_eq_mul [WeilData E] {γ γ' : InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))} (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) :
    ∃ κ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ,
      ∀ {S : Space E n s} {T : Space E n' t} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
        (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ'] {f : 𝒮 (S.hom T)},
        f ∈ (S.hom T).finitePart →
        ∀ (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (y : S.Form e) (y' : T.Form e'),
        let K : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T a b
        let φ : 𝒮 (S.hom T) :=
          integrated (S.hom T) (Fock.polyVector (realSigns E (homSigns s t)) P) f
        let φ₀ : 𝒮 (S.hom T) := integrated (S.hom T) Φ f
        T.petersson y' (lift K φ y) = κ P * T.petersson y' (lift K φ₀ y) ∧
        S.petersson (star y.val) (lift K.swap φ (star y'.val)) =
          κ P * S.petersson (star y.val) (lift K.swap φ₀ (star y'.val)) := by sorry

namespace IsArrow

lemma eq_formLift_of_coe_eq (hφ : IsArrow K e e' φ) {y : S.Form e} (z : T.Form e')
    (hz : z.val = lift K φ' y.val) : z = formLift K e e' φ' y := by sorry

attribute [irreducible] formLift

lemma coe_formLift (hφ : IsArrow K e e' φ) (y : S.Form e) : formLift K e e' φ y = lift K φ y := by sorry

lemma formRep_formLift (hφ : IsArrow K e e' φ) (k : Gf E n) (k' : Gf E n') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) =
      formLift K e e' (K.ω ((1, k), 1, k') φ) (S.formRep e k y) := by sorry

lemma formRep_formLift_of_eq_smul (hφ : IsArrow K e e' φ) {k : Gf E n} {k' : Gf E n'} {c : ℂ}
    (hω : K.ω ((1, k), 1, k') φ = c • φ') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) = c • formLift K e e' φ' (S.formRep e k y) := by sorry

lemma integral_mul_formLift_swap (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (y : S.Form e) (z : T.Form ε') :
    ∫ g : G E t, z g * formLift K e e' φ y g ∂T.quotMeasure =
      ∫ g : G E s, y g * formLift K.swap ε' ε φ z g ∂S.quotMeasure := by sorry

lemma inner_formLift_adjoint (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (hε' : ε' = star e') (he : e = star ε) (x : T.Form e')
    (y : S.Form e) :
    ⟪formLift K e e' φ y, x⟫_ℂ = ⟪y, conjForm he (formLift K.swap ε' ε φ (conjForm hε' x))⟫_ℂ := by sorry

end IsArrow

end Arrow

end New

end
