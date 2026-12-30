import Lib.DiscreteSeries.Holomorphic.ModelFunction
import Lib.SiegelWeil.RallisInner.SharpData
import Lib.Weil.DualPair.HolomorphicData

namespace New.Rows

open MeasureTheory Set Matrix Fock SiegelWeil MvPolynomial Finset Submodule NumberField Sum
  Heisenberg.IsVacuum Fintype ComplexConjugate Space Function Exchange Complex

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {s : n → ℤˣ} {O : n → ℤ} {E : Type} [Field E] [CMType E]
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {s' : n' → ℤˣ}

lemma linSubst_variableMinor {i : p → n'} {c : p → n} {κ : ℤˣ} (hi : ∀ a : p, s' (i a) = κ)
    (hc : c.Injective) (h_range : ∀ k : n, s k = κ ↔ k ∈ Set.range c) (u : GInf E s)
    (τ : InfinitePlace E) :
    linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) (variableMinor τ i c) =
      principalMinor (u τ) (fun k : n ↦ s k = κ) • variableMinor τ i c := by sorry

lemma principalMinor_pairHomInf_neg (s : n → ℤˣ) (s' : n' → ℤˣ) (u : GInf E s) :
    principalMinor (pairHomInf (s' := s') (u, 1))
        (fun i : InfinitePlace E × n' × n ↦ realSigns E (homSigns s s') i = -1) =
      ∏ w : InfinitePlace E,
        (principalMinor (u w) (fun k : n ↦ s k = 1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = 1} *
        (principalMinor (u w) (fun k : n ↦ s k = -1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = -1} := by sorry

lemma polyMatrixCoeff_eq_holMinorsPi_mul_conj (s : n → ℤˣ) (s' : n' → ℤˣ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (hP : P ∈ supported ℂ {p : InfinitePlace E × n' × n | realSigns E (homSigns s s') p = 1})
    {ν c : InfinitePlace E → ℕ} (γ e : InfinitePlace E → ℤ)
    (hscale : ∀ u : GInf E s, linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) P =
      (∏ w : InfinitePlace E, principalMinor (u w) (fun k : n ↦ s k = 1) ^ ν w *
        principalMinor (u w) (fun k : n ↦ s k = -1) ^ c w) • P)
    (u : GInf E s) :
    polyMatrixCoeff s s' γ e P u 1 = polyMatrixCoeff s s' γ e P 1 1 *
      holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then -ν w + (negCount s' - e w)
        else (card n' - negCount s' : ℕ) + (negCount s' - e w)) u *
      conj (holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then 0 else c w + negCount s') u) := by sorry

lemma prod_variableMinor_mem_holomorphicData {O : p ⊕ q → ℤ}
    (ho : IsPosFirstOrder (n := p ⊕ q) (1 ⊕ᵥ -1) O) (i : p ↪ n') (d : ℕ) (γ : InfinitePlace E → ℤ) :
    let Q : MvPolynomial (InfinitePlace E × n' × (p ⊕ q)) ℂ :=
      ∏ w : InfinitePlace E, ∏ _ : Fin d, variableMinor w i inl
    Q ≠ 0 ∧
    polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1)) Q ∈ holomorphicData (E := E) (1 ⊕ᵥ -1) 1 O
      (fun _ : InfinitePlace E ↦ -d ⊕ᵥ Fintype.card n') γ 0 := by sorry

lemma realPairWeil_mem_span_pairedDetProd (i : p → n') {Y : Matrix n' n' E} (hY : IsUnit Y) (d : ℕ)
    (γ : InfinitePlace E → ℤ) (y : GInf E 1) :
    realPairWeil (s := 1 ⊕ᵥ -1) (s' := 1) γ 0 (1, y)
        (polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1))
          (∏ w : InfinitePlace E, ∏ _ : Fin d, variableMinor w i (inl : p → p ⊕ q))) ∈
      span ℂ (Set.range fun I : InfinitePlace E → Fin d → p → n' ↦
        polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1))
          (pairedDetProd (fun (w : InfinitePlace E) (k : n') (b : p) ↦ X (w, k, inl b))
            fun (w : InfinitePlace E) (k : Fin d) ↦ (Y.map (Φ w)).submatrix (I w k) id)) := by sorry

lemma letterPoly_highestVector_mem_holomorphicData (hO : IsPosFirstOrder s O) {E : Type} [Field E]
    [CMType E] {o : n → ℕ} {l : n → ℤ}
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b) (hl_inj : l.Injective)
    (ho_count : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b}) (c : ℤˣ)
    {κ : InfinitePlace E → ℕ → ℕ} {γ w : InfinitePlace E → ℤ}
    (hκ : ∀ (τ : InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = c} < i → κ τ i = 0) :
    let Q : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
      letterPoly s o c κ (highestVector κ fun (_ : InfinitePlace E) (i : n') ↦ equivFin n' i)
    Q ≠ 0 ∧
    polyVector (realSigns E (homSigns s 1)) Q ∈ holomorphicData (E := E) s 1 O
      (fun τ : InfinitePlace E ↦ staircaseWeight n' s o (Pi.single c (κ τ)) (-w τ)) γ w := by sorry

lemma realConv_holMinorsPi_eq_zero_of_lift_eq_zero (ho : IsPosFirstOrder s O) {E : Type} [Field E]
    [CMType E] [WeilData E] {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places) (S : Space E n s) {c b : AutChar E}
    {γ' γ : InfinitePlace E → ℤ} {u : InfinitePlace E → n → ℤ} (hb : b.HasWeight γ 1)
    (h_dom : ∀ w : InfinitePlace E, IsKDominant s O (u w)) (h_int : Integrable (holMinorsPi s u))
    (h_rank : 2 * Fintype.card n < Fintype.card n') (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 O u γ' γ)
    {ψ : G E s → ℂ} (hψ : ψ ∈ rapidOfLevel S N) (h_lift : lift (pairThetaKer S (stdSpace E n') c b)
      (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
        (polyVector (realSigns E (homSigns s 1)) Q₀)) ψ = 0) :
    realConv (holMinorsPi s u) ψ = 0 := by sorry

lemma lift_modDatum_eq_zero_of_mem_span {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)] (hN : 𝔪.ideal = Ideal.span {N}) (S : Space E n s)
    {c b : AutChar E} {γ' : InfinitePlace E → ℤ} (hc : c.HasWeight γ' 1) (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} {ι : Type*}
    (Q : StdClasses (principalLevel n' N) → ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        span ℂ (Set.range fun i : ι ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    {ψ : G E s → ℂ} (h_rapid : ψ ∈ S.rapidFunctions)
    (h_zero : ∀ (p : StdClasses (principalLevel n' N)) (i : ι),
      lift (pairThetaKer S (stdSpace E n') c b)
        (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
          (polyVector (realSigns E (homSigns s 1)) (Q p i))) ψ (1, p.out) = 0) :
    lift (pairThetaKer S (stdSpace E n') c b)
      (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
        (polyVector (realSigns E (homSigns s 1)) Q₀)) ψ = 0 := by sorry

lemma reproducing_formula_modKernel (ho : IsPosFirstOrder s O) {E : Type} [Field E] [CMType E]
    [WeilData E] {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places) (S : Space E n s) {c b : AutChar E}
    {γ' γ : InfinitePlace E → ℤ} {u : InfinitePlace E → n → ℤ} (hc : c.HasWeight γ' 1)
    (hb : b.HasWeight γ 1) (h_dom : ∀ w : InfinitePlace E, IsKDominant s O (u w))
    (h_int : Integrable (holMinorsPi s u)) (h_rank : 2 * Fintype.card n < Fintype.card n')
    (e : n ↪ n') {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 O u γ' γ)
    {ι : Type*} [Fintype ι]
    (Q : StdClasses (principalLevel n' N) → ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        span ℂ (Set.range fun i : ι ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    (x : (InfinitePlace E → USign s) × Gf E n) :
    ∃ a : StdClasses (principalLevel n' N) × ι → ℂ, ∀ ψ : G E s → ℂ, ψ ∈ rapidOfLevel S N →
      ∫ h : InfinitePlace E → USign s, ψ (x * (h, 1)) * holMinorsPi s u h =
        ∑ i : StdClasses (principalLevel n' N) × ι,
          a i * ∫ g : G E s, ψ g * modKernelStdSpace S c b 𝔪
            (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
            (Q i.1 i.2) g i.1.out ∂S.quotMeasure := by sorry

end New.Rows
