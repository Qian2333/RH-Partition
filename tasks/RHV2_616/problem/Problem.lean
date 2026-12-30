import Lib.Weil.Periods.DescentVanishing

section NonnegativeVanishing

open New Matrix MeasureTheory Measure Space Pointwise Pi Fintype MulAction ComplexConjugate
  ComplexOrder MatrixOrder Fock Heisenberg.IsVacuum Finset CStarAlgebra Exchange DiscreteSeries

section Rotation

open MvPolynomial hiding funext_iff

variable {E : Type} [Field E] [NumberField E] {a b n : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ}

lemma New.Exchange.exists_unitary_mulVec_eq_single {i : n} (hs_pos : s i = 1) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ (u : U (signMatrix s)) (v : b → ℂ), (u.val.val * x) *ᵥ v = Pi.single i 1 := by sorry

lemma New.Exchange.exists_unit_dotProduct_col_eq_zero {a b n : Type} [Fintype a] [Fintype b]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ} {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) (y : n → a → ℂ) :
    ∃ r : n → ℂ, (∀ j : b, (r ⬝ᵥ fun k : n ↦ x k j) = 0) ∧
      (∀ j : a, t j = -1 → (r ⬝ᵥ fun k : n ↦ y k j) = 0) ∧
      (∀ k : n, s k ≠ -1 → r k = 0) ∧ r ⬝ᵥ star r = 1 := by sorry

lemma New.Exchange.exists_mem_maxCompactU_eq_rotation {r : n → ℂ}
    (r_supp : ∀ k : n, s k ≠ -1 → r k = 0) (r_unit : r ⬝ᵥ star r = 1) {η : ℂ}
    (hη : η * conj η = 1) :
    ∃ c ∈ maxCompactU s, c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r := by sorry

open NumberField (InfinitePlace)

omit [NumberField E] in

lemma New.Exchange.mulSingle_mem_blockDiagAlg (τ : InfinitePlace E) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (w : InfinitePlace E) :
    ((mulSingle τ c : GInf E s) w).val.val ∈ blockDiagAlg s := by sorry

lemma New.Exchange.realPairWeil_rotation_polyVector {τ : InfinitePlace E} {N : ℕ}
    (hN : μ τ + N = negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {η : ℂ} (hη : η * conj η = 1) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (hc : c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
      η ^ N • polyVector (realSigns E (homSigns t s)) (aeval (fun (w, k, j) ↦ X (w, k, j) +
        if w ≠ τ then 0
        else if t j = -1 then ((conj η - 1) * r k) • ∑ i : n, conj (r i) • X (τ, i, j)
        else ((η - 1) * conj (r k)) • ∑ i : n, r i • X (τ, i, j)) P) := by sorry

lemma New.Exchange.eval_eq_zero_of_rotation_fixed {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, ∀ δ : ℂ, c.val.val = 1 + δ • vecMulVec (star r) r →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P)
    {z : InfinitePlace E × n × a → ℂ}
    (hz : ∀ j : a, t j = -1 → ∑ k : n, conj (r k) * z (τ, k, j) = 0) : eval z P = 0 := by sorry

lemma New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (ρ : G →* V →L[ℂ] V) {W : Submodule ℂ V}
    [FiniteDimensional ℂ W] (h_stable : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ g : G, ρ g w = w) → w = 0) {l : V →L[ℂ] ℂ}
    (l_inv : ∀ (g : G) (v : V), l (ρ g v) = l v) {v : V} (hv : v ∈ W)
    (h_cont : Continuous fun g : G ↦ ρ g v) : l v = 0 := by sorry

omit [DecidableEq b] in

lemma New.Exchange.eq_zero_of_stabilizer_fixes_polyVector {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, c.val.val * x = x →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P) : P = 0 := by sorry

lemma New.Exchange.realPairWeil_mulSingle_mem_map_homogeneousSubmodule (τ : InfinitePlace E)
    {c : U (signMatrix s)} (c_mem : c ∈ maxCompactU s) {d : ℕ}
    {P : MvPolynomial (InfinitePlace E × n × a) ℂ} (hP : P.IsHomogeneous d) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) ∈
      (homogeneousSubmodule (InfinitePlace E × n × a) ℂ d).map
        (polyVector (realSigns E (homSigns t s))) := by sorry

lemma New.Exchange.exists_isometry_fock_functional_eq_zero (τ : InfinitePlace E)
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ u : U (signMatrix s), ∀ l : PairFock E t s →L[ℂ] ℂ,
      (∀ c ∈ maxCompactU s, c.val.val * (u.val.val * x) = u.val.val * x →
        ∀ v : PairFock E t s, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0 := by sorry

end Rotation

open NumberField (InfinitePlace)

lemma New.Exchange.haar_map_mul_right_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {C : Subgroup H} (hC : IsCompact (C : Set H)) (k : C) :
    (haar : Measure H).map (· * (k : H)) = haar := by sorry

variable {E : Type} [Field E] [CMType E] [H : WeilData E] {a b m n : Type} [Fintype a]
  [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

omit [DecidableEq b] in

lemma New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero {s : n → ℤˣ} {t : a → ℤˣ}
    {Y : Space E n s} {Z : Space E a t} {μ : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ν δ : AutChar E) [AutChar.HasWeight ν μ ψ]
    {x' : Matrix n b (𝔸 E)} {τ : InfinitePlace E} {u : U (signMatrix s)}
    (h_no_invariant_functional : ∀ l : PairFock E t s →L[ℂ] ℂ, (∀ c ∈ maxCompactU s,
      c.val.val * (u.val.val * atRealPlace x' τ) = u.val.val * atRealPlace x' τ →
        ∀ v : PairFock E t s, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0)
    (κ : Measure ((ConjAct.toConjAct ((mulSingle τ u⁻¹, 1) : G E s) • maxCompact E s).subgroupOf
      (stabilizer (G E s) x')))
    [IsProbabilityMeasure κ] [κ.IsMulRightInvariant] (k : stabilizer (G E s) x') (φ : 𝒮 (Z.hom Y)) :
    ∫ c, θ (Z.hom Y) (pairWeil Z Y ν δ (1, (k : G E s) *
      (((c : stabilizer (G E s) x') : G E s) * ((mulSingle τ u⁻¹, 1) : G E s))) φ) ∂κ = 0 := by sorry

lemma New.Exchange.homSlice_pairWeil_stabilizer_mul {r : m → ℤˣ} {s : n → ℤˣ} {t : a → ℤˣ}
    {X : Space E m r} {Y : Space E n s} {Z : Space E a t} (D : X.Splitting Z b) {ν δ : AutChar E}
    (hδ : δ = ν * H.upsilonU1 ^ Fintype.card b) {x' : Matrix n b (𝔸 E)}
    (k : stabilizer (G E s) x') (g : G E r) (h : G E s) (f : 𝒮 (X.hom Y)) :
    D.homSlice Y x' (pairWeil X Y δ δ (g, k * h) f) =
      pairWeil Z Y ν δ (1, k) (D.homSlice Y x' (pairWeil X Y δ δ (g, h) f)) := by sorry

lemma New.Exchange.centreCoeff_eq_zero_of_not_representedBy {r : m → ℤˣ} {ν : AutChar E}
    {X : Space E m r} {s : n → ℤˣ} {Y : Space E n s} {t : a → ℤˣ} {Z : Space E a t}
    {D : X.Splitting Z b} {μ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {δ : AutChar E} {f : 𝒮 (X.hom Y)} {g : G E r} {T : Matrix b b E} [AutChar.HasWeight ν μ ψ]
    (i : n) (hμ : ∀ τ : InfinitePlace E, μ τ < negCount (-t)) (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s)
    (hδ : δ = ν * H.upsilonU1 ^ Fintype.card b) (hT_unit : IsUnit T)
    (hT_not_neg : ¬RepresentedBy (-1) (T.map toAdele)) (h_int : D.HasIntegrableTerms Y δ δ f g) :
    D.centreCoeff (H.j • T) (thetaIntegral X Y δ δ f) g = 0 := by sorry

end NonnegativeVanishing
