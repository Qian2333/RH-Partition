import Lib.General.LinearAlgebra.Eigenvalues
import Lib.Weil.Unramified.HeckeGL

namespace New

section SplitHecke

open Matrix NumberField Gf Set RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable (n w) in

noncomputable abbrev maxCompactAt : Subgroup (Gf E n) := stdLevel E n ⊓ supportedOn n {w}

noncomputable def heckeSplit (hw : w.IsSplit) (j : ℕ) : Module.End A W :=
  heckeGL (π.comp (ofSplitPlace hw)) j

lemma heckeSplit_eq_heckeFun (hw : w.IsSplit) (j : ℕ) :
    heckeSplit π hw j =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w) ((basicDoubleCoset n w j).indicator 1) := by sorry

noncomputable abbrev sphericalAt (w : FinPlace E) : Submodule A W := levelSpace π (maxCompactAt n w)

variable {π} {σ : A →+* A}

lemma FinPlace.IsSplit.star (hw : w.IsSplit) : (Star.star w).IsSplit := by sorry

lemma Gf.supportedOn_star : supportedOn n {star w} = supportedOn n {w} := by sorry

lemma levelSpace_le_sphericalAt {S : Finset (FinPlace E)} (hw : w ∉ S) (hw' : star w ∉ S) :
    levelSpace π (stdLevel E n ⊓ trivialOn n S) ≤ sphericalAt π w := by sorry

lemma mem_sphericalAt_iff (hw : w.IsSplit) :
    v ∈ sphericalAt π w ↔ v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by sorry

lemma map_heckeSplit (hw : w.IsSplit) (j : ℕ) (L : W →ₛₗ[σ] W')
    (hL : ∀ g ∈ supportedOn n {w}, L (π g v) = π' g (L v) := by tauto) :
    L (heckeSplit π hw j v) = heckeSplit π' hw j (L v) := by sorry

lemma heckeSplit_comm_of_trivialOn (hw : w.IsSplit) (j : ℕ) {g : Gf E n}
    (hg : g ∈ trivialOn n {w}) :
    π g (heckeSplit π hw j v) = heckeSplit π hw j (π g v) := by sorry

lemma heckeSplit_star (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w) :
    heckeSplit π hw.star j v =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w)
        (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) v := by sorry

lemma heckeSplit_dual (hw : w.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w) {ϖ : (LocField w)ˣ}
    (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) (hn : Fintype.card n = i + j) :
    π (ofSplitPlace hw (GeneralLinearGroup.scalar n ϖ)) (heckeSplit π hw.star i v) =
      heckeSplit π hw j v := by sorry

lemma heckeSplit_comm_of_atPlace_mem (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w)
    {g : Gf E n} (hg : g.atPlace w ∈ localIntGL n w) :
    heckeSplit π hw j (π g v) = π g (heckeSplit π hw j v) := by sorry

lemma heckeSplit_adjoint (hw : w.IsSplit) (j : ℕ) {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'} (hv : v ∈ sphericalAt π w) (hv' : v' ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (heckeSplit π hw j v) v' = B v (heckeSplit π' hw.star j v') := by sorry

lemma heckeSplit_mem_levelSpace (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w)
    {K : Subgroup (Gf E n)} {χ : K →* A} (hK : K ≤ stdLevel E n) (hv_eigen : v ∈ levelSpace π K χ) :
    heckeSplit π hw j v ∈ levelSpace π K χ := by sorry

omit [IsCMField E] in

private lemma isHeckeFunction_basicDoubleCoset_inv (w : FinPlace E) (j : ℕ) :
    IsHeckeFunction (A := A) (localIntGL n w)
      (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) := by sorry

lemma heckeSplit_comm (hw : w.IsSplit) (hu : u.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w)
    (hv' : v ∈ sphericalAt π u) :
    heckeSplit π hw i (heckeSplit π hu j v) = heckeSplit π hu j (heckeSplit π hw i v) := by sorry

lemma eigenvector_of_pow_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {T T' : Module.End ℂ V} {c : ℂ} (hB : ∀ y : V, B y y = 0 → y = 0)
    (h_adj : ∀ y z : V, B (T y) z = B y (T' z)) (h_comm : ∀ y : V, T (T' y) = T' (T y)) (k : ℕ)
    (x : V) (hx : ((T' - c • 1) ^ k) x = 0) :
    T x = star c • x := by sorry

open ComplexOrder in

lemma IsUnitary.le_span_joint_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {S : Set (FinPlace E)}
    (h_split : ∀ w ∈ S, w.IsSplit) (h_star : ∀ w ∈ S, star w ∈ S)
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w ∈ S, U ≤ sphericalAt π w)
    (h_stable : ∀ w ∈ S, ∀ (hw : w.IsSplit) (j : ℕ), ∀ x ∈ U, heckeSplit π hw j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : FinPlace E → ℕ → ℂ,
      ∀ w ∈ S, ∀ (hw : w.IsSplit) (j : ℕ), heckeSplit π hw j x = c w j • x} := by sorry

lemma IsUnitary.le_span_hecke_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {p : FinPlace E → Prop}
    (hp : ∀ w : FinPlace E, p w → w.IsSplit ∧ p (star w))
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w : FinPlace E, p w → U ≤ sphericalAt π w)
    (h_stable : ∀ (w : FinPlace E) (hw : p w) (j : ℕ),
      ∀ x ∈ U, heckeSplit π (hp w hw).left j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : Subtype p × ℕ → ℂ,
      ∀ i : Subtype p × ℕ, heckeSplit π (hp i.fst i.fst.property).left i.snd x = c i • x} := by sorry

end SplitHecke

section HeckePolynomial

variable (n : Type*)
  {W E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] [Field E] [NumberField E]
  [NumberField.IsCMField E] (π : Representation ℂ (Gf E n) W) (w : FinPlace E)

noncomputable def heckePolyEval (t : ℕ → W) (X : ℂ) : W :=
  ∑ i ∈ Finset.range (Fintype.card n + 1), ((-X) ^ i * w.q ^ i.choose 2) • t i

variable {n w} (hw : star w ≠ w)

noncomputable def heckePolyOp : ℂ → Module.End ℂ W := heckePolyEval n w (heckeSplit π hw)

def HasHeckePolynomial (p : ℂ → ℂ) (y : W) : Prop :=
  y ∈ sphericalAt π w ∧ ∀ T : ℂ, heckePolyOp π hw T y = p T • y

end HeckePolynomial

section SphericalHecke

open Finset PowerSeries Polynomial NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (Gf E n) W} {w : FinPlace E} {p : ℂ → ℂ} {y : W}
  {π' : Representation ℂ (Gf E n) W'} {hw : star w ≠ w} {σ : ℂ →+* ℂ} (L : W →ₛₗ[σ] W')

theorem hasHeckePolynomial_of_heckeSplit (hy : y ∈ sphericalAt π w) {t : ℕ → ℂ}
    (h : ∀ i : ℕ, heckeSplit π hw i y = t i • y) :
    HasHeckePolynomial π hw (heckePolyEval n w t) y := by sorry

theorem HasHeckePolynomial.smul {a : ℂ} (h : HasHeckePolynomial π hw p y) :
    HasHeckePolynomial π hw p (a • y) := by sorry

theorem map_heckePolyOp (T : ℂ)
    (hL : ∀ g ∈ Gf.supportedOn n {w}, L (π g y) = π' g (L y)) :
    L (heckePolyOp π hw T y) = heckePolyOp π' hw (σ T) (L y) := by sorry

theorem heckePolyOp_adjoint (hw : w.IsSplit) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {z : W'}
    (B : W →ₛₗ[σ] W' →ₗ[ℂ] Z) (hy : y ∈ sphericalAt π w) (hz : z ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y' : W'), B (π g x) (π' g y') = B x y') (X : ℂ) :
    B (heckePolyOp π hw X y) z = B y (heckePolyOp π' hw.star (σ X) z) := by sorry

lemma sum_coeff_invOfUnit_smul_eq {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V]
    [Module ℂ V] {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ} {Q : R[X]} (hQ : Q.coeff 0 = 1) (hr : r ∈ s)
    (h_rel : ∀ U : ℂ, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) • b i = a r := by sorry

theorem heckeSplit_mem_of_heckePolyOp (N : Submodule ℂ (Module.End ℂ W))
    (hN_mem : ∀ X : ℂ, heckePolyOp π hw X ∈ N) (i : ℕ) :
    heckeSplit π hw i ∈ N := by sorry

theorem exists_heckeSplit_eq_smul (p : ℂ → ℂ) :
    ∃ t : ℕ → ℂ, ∀ y : W, HasHeckePolynomial π hw p y → ∀ i : ℕ, heckeSplit π hw i y = t i • y := by sorry

end SphericalHecke

end New
