import Lib.ClassField.HeckeCharacter.TameModulus

noncomputable section

namespace New.Rows

open NumberField Matrix Norms.L2Operator MeasureTheory Fock Finset Space Submodule Int FockDualPair

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ) [Fintype n'] [DecidableEq n']
  (s' : n' → ℤˣ) (o : n → ℤ) (u : InfinitePlace E → n → ℤ) (V : Space E n s)
  (γ e : InfinitePlace E → ℤ) (a : 𝓞 E) (F : G E s → ℂ)

def traceChar [WeilData E] {𝔪 : Modulus E} (u : Matrix n n' 𝔪.ResidueRing)
    (y : Matrix n' n 𝔪.ResidueRing) : ℂ :=
  𝔪.primAddChar (y * u).trace

section

variable {E : Type} [Field E] [NumberField E] (s : n → ℤˣ) (s' : n' → ℤˣ) (o : n → ℤ)
  (u : InfinitePlace E → n → ℤ) (γ e : InfinitePlace E → ℤ)

def polyMatrixCoeff (γ e : InfinitePlace E → ℤ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h : GInf E s) (h' : GInf E s') : ℂ :=
  fockInner (polyVector (realSigns E (homSigns s s')) P) (realPairWeil γ e (h, h') (polyVector _ P))

def holomorphicData : Set (PairFock E s s') :=
  {v : PairFock E s s' |
    ∀ ℓ : PairFock E s s' →L[ℂ] ℂ,
      IsHolOfWeight s o u fun x : InfinitePlace E → USign s ↦ ℓ (realPairWeil γ e (x, 1) v)}

end

variable {s}

def IsAdelicHol {E : Type} [Field E] [NumberField E] [IsCMField E] (o : n → ℤ)
    (u : InfinitePlace E → n → ℤ) (F : G E s → ℂ) : Prop :=
  ∀ g : (InfinitePlace E → USign s) × Gf E n,
    IsHolOfWeight s o u fun x : InfinitePlace E → USign s ↦ F (g * (x, 1))

def rapidOfLevel : Submodule ℂ (G E s → ℂ) :=
  V.rapidFunctions.toSubmodule ⊓
    Representation.invariants ((finRightRep E s).comp (principalLevel n a).subtype)

variable {s' o u V γ e a F}

lemma prod_mem_holomorphicData (ho : IsPosFirstOrder s o)
    {P : InfinitePlace E → MvPolynomial (n' × n) ℂ} {l' : InfinitePlace E → HCParam 1}
    {ν : InfinitePlace E → n' → ℤ} {l : InfinitePlace E → HCParam s}
    (hl_order : ∀ (w : InfinitePlace E) (a b : n), s a = s b → o a < o b → l w a < l w b)
    (hP : ∀ w : InfinitePlace E,
      (std (R := n') 1 s (γ w) (-e w)).IsJointHighest (l' w) (-l w) (P w) (ν w) (u w))
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hQ : Q = ∏ w : InfinitePlace E, (P w).rename fun x : n' × n ↦ (w, x)) :
    Q ≠ 0 ∧ polyVector (realSigns E (homSigns s 1)) Q ∈ holomorphicData s 1 o u γ e := by sorry

lemma mem_holomorphicData_of_highestVector {κ : InfinitePlace E → ℕ → ℕ} {e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n' → ℤ} {ξ : WeylIndex n' κ → ℂ}
    (f : (WeylIndex n' κ → ℂ) →ₗ[ℂ] PairFock E s 1)
    (h_inj : ∀ w : InfinitePlace E, (l w).Injective)
    (h_intertwine : ∀ (y : GInf E 1) (η : WeylIndex n' κ → ℂ),
      realPairWeil γ e (1, y) (f (star η)) = f (star (conjWeylRep (n := n') κ e' y η)))
    (h_top : f (highestVector κ l) ∈ holomorphicData s 1 o u γ e) :
    f ξ ∈ holomorphicData s 1 o u γ e := by sorry

lemma isAdelicHol_pairTheta [WeilData E] {S : Space E n s} {T : Space E n' s'} {a b : AutChar E}
    {φ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : PairFock E s s'} {f : 𝒮 (S.hom T)}
    {k : G E s'} [AutChar.HasWeight a γ φ] (hv : v ∈ holomorphicData s s' o u γ e)
    [AutChar.HasWeight b e ψ] :
    IsAdelicHol o u fun g : G E s ↦ pairTheta S T a b (integrated (S.hom T) v f) (g, k) := by sorry

abbrev maxOpNorm {E : Type} [Field E] [NumberField E] (u : GInf E s) : ℝ :=
  ‖fun w : InfinitePlace E ↦ ((u w).val : Matrix n n ℂ)‖

lemma mem_rapidOfLevel_iff : F ∈ rapidOfLevel V a ↔
    F ∈ V.rapidFunctions ∧ ∀ k ∈ principalLevel n a, ∀ g : G E s, F (g * (1, k)) = F g := by sorry

lemma apply_mul_of_mem_rapidOfLevel (hF : F ∈ rapidOfLevel V a) :
    ∀ k ∈ principalLevel n a, ∀ g : G E s, F (g * (1, k)) = F g := by sorry

lemma star_mem_rapidOfLevel (hF : F ∈ rapidOfLevel V a) : star F ∈ rapidOfLevel V a := by sorry

lemma mul_sum_mem_rapidOfLevel {ι : Type*} [Fintype ι] {f : ι → G E s → ℂ} {c : ι → ℂ}
    (h_mul : ∀ i : ι, F * f i ∈ rapidOfLevel V a) :
    (F * fun x : G E s ↦ ∑ i : ι, c i * f i x) ∈ rapidOfLevel V a := by sorry

lemma integral_mul_sum_const_mul {ι : Type*} [Fintype ι] {f : ι → G E s → ℂ} {c : ι → ℂ}
    (h_mul : ∀ i : ι, F * f i ∈ rapidOfLevel V a) :
    ∫ x : G E s, F x * ∑ i : ι, c i * f i x ∂V.quotMeasure =
      ∑ i : ι, c i * ∫ x : G E s, F x * f i x ∂V.quotMeasure := by sorry

end New.Rows

namespace New.Rows

open NumberField

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : Space E n s} {T : Space E n' s'}
  {a b : AutChar E} {𝔪 : Modulus E}

lemma modKernel_mul_of_reductionGL_eq_one {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : AutChar.HasWeight b e ψ)
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {k : stdLevel E n} (hk : 𝔪.reductionGL k = 1)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (g : G E s) (h : G E s') :
    modKernel S T a b 𝔪 Ψ Q (g * (1, k.val)) h = modKernel S T a b 𝔪 Ψ Q g h := by sorry

lemma mul_modKernel_mem_rapidFunctions {F : G E s → ℂ} {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : AutChar.HasWeight b e ψ)
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (hF : F ∈ S.rapidFunctions)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h : G E s') :
    (F * fun g : G E s ↦ modKernel S T a b 𝔪 Ψ Q g h) ∈ S.rapidFunctions := by sorry

lemma mul_modKernel_mem_rapidOfLevel {N : 𝓞 E} {F : G E s → ℂ} (h𝔪 : 𝔪.ideal = Ideal.span {N})
    {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [hb : AutChar.HasWeight b e ψ] (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1)
    (hF : F ∈ rapidOfLevel S N) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : G E s') :
    (F * fun g : G E s ↦ modKernel S T a b 𝔪 Ψ Q g h) ∈ rapidOfLevel S N := by sorry

end New.Rows
end
