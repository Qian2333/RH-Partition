import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
import Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds

section DetectingPoints

open New NumberField IsCyclotomicExtension.Rat Selmer Ideal NeZero Nat Function
  IsDedekindDomain.HeightOneSpectrum

lemma New.ncard_placesDividing_le_finrank (K : Type) [Field K] [EmbeddedNumberField K] (l : ℕ)
    [ThePrime l] : (placesDividing K l).ncard ≤ Module.finrank ℚ K := by sorry

lemma New.OddPart.classNumber_mul_index_idelesPowAt_le (M l : ℕ) [NeZero M] [ThePrime l] :
    classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index ≤
      2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by sorry

private lemma totient_add_le_pow_twenty {N l y c : ℕ} (hNy : N ≤ y) (hly : l ≤ y ^ 2)
    (hM_gt : 2 < N * l ^ 2) (hc : c ≤ (N * l ^ 2) ^ 3 + 5 * (N * l ^ 2) ^ 2 + N * l ^ 2) :
    φ (N * l ^ 2) + c ≤ y ^ 20 := by sorry

private lemma card_le_of_prod_dvd_classNumber_mul_index {M l : ℕ} [NeZero M] [ThePrime l]
    {ι : Type} [Fintype ι] {m : ι → ℕ} (hm : ∀ i : ι, 2 ≤ m i)
    (h_dvd : ∏ i : ι, m i ∣
      classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index) :
    Fintype.card ι ≤ M ^ 3 + 5 * M ^ 2 + M := by sorry

open Matrix.Module in

private lemma tateTwist_smul_eq_self_of_nsmul_eq_zero {E : Type} [Field E]
    [EmbeddedNumberField E] {l M : ℕ} [NeZero M] [ThePrime l] {O : Type} [CommRing O]
    [PadicIntegerRing O l] {n e : ℕ} {h : Gal(Ω/E)} (x : cycloGalGroup M)
    (h_char : cyclotomicChar Ω l h = cyclotomicChar Ω l (x : Gal(Ω/ℚ)))
    {a : Unit → QuotSpan (l ^ n : O)} (ha : M • a = 0) :
    tateTwist l E O e h • a = a := by sorry

private lemma exists_notMem_placesDividing_isPlaceOver (E : Type) [Field E]
    [EmbeddedNumberField E] {l : ℕ} [ThePrime l] {K : IntermediateField ℚ Ω} [NumberField K]
    {v : FinPlace K} (hv : v ∉ placesDividing K l) :
    ∃ w : FinPlace E, w ∉ placesDividing E l ∧ IsPlaceOver (placeOver v) w := by sorry

lemma New.OddPart.exists_detecting_points_cocycles {N : ℕ} {E : Type} [NeZero N] [Field E]
    [EmbeddedNumberField E] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ)
    [ThePrime l] :
    ∃ s : Finset Gal(Ω/E),

      (∀ y : ℕ, N ≤ y → l ≤ y ^ 2 → s.card ≤ y ^ 20) ∧

      ∀ {O : Type} [CommRing O] [PadicIntegerRing O l] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist l E O e) (placesDividing E l) ∅ (QuotSpan (l ^ n : O)),
          (∀ g ∈ s, z g = 0) → z = 0 := by sorry

open Matrix.Module in

lemma New.OddPart.exists_detecting_points_mem_ker {N : ℕ} {E : Type} [NeZero N] [Field E]
    [EmbeddedNumberField E] (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ) [ThePrime l]
    {g₀ : Gal(Ω/E)} (hg₀ : (cyclotomicChar Ω l).IsGeneratorModKer g₀) :
    ∃ s : Finset Gal(Ω/E),
      (∀ g ∈ s, cyclotomicChar Ω l g = 1) ∧
      (∀ y : ℕ, N ≤ y → l ≤ y ^ 2 → s.card ≤ y ^ 20) ∧
      ∀ {O : Type} [CommRing O] [PadicIntegerRing O l] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist l E O e) (placesDividing E l) ∅ (QuotSpan (l ^ n : O)),
          z g₀ = 0 → (∀ g ∈ s, z g = 0) → z = 0 := by sorry

end DetectingPoints

section OddShaBound

open Module IsDiscreteValuationRing New OddPart Selmer Fintype Finset DirichletCharacter NeZero Nat
  MulAut NumberField Pointwise Function

lemma New.length_shaOdd_zero_le_addVal_classNumber (E : Type) [Field E] [NumberField E]
    [IsCMField E]
    [Algebra E Ω] (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (n : ℕ) :
    length O (shaOdd l E O 0 n) ≤ addVal O (classNumber E) := by sorry

private lemma four_mul_totient_smul_eq_zero_of_sum_eq {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] {N l n : ℕ} {O : Type} [CommRing O]
    {x : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)} (hx_odd : ∀ g : Gal(Ω/E), x (conjGal g) = -x g)
    {ι : Gal(Ω/E) → Gal(Ω/ℚ)} {Ψ : Type} [Fintype Ψ] {z : Ψ → Gal(Ω/ℚ) → QuotSpan (l ^ n : O)}
    (h_sum : ∀ h : Gal(Ω/E), ∑ ψ : Ψ, z ψ (ι h) =
      ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x (conjGal h) () -
        ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x h ())
    (h_even : ∀ (ψ : Ψ) (g : Gal(Ω/E)), z ψ (ι (conjGal g)) = z ψ (ι g))
    (h_conj_conj : ∀ g : Gal(Ω/E), conjGal (conjGal g) = g) :
    (4 * φ N) • x = 0 := by sorry

private lemma apply_eq_zero_of_toAlgAut_eq_conj {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l e : ℕ} [ThePrime l] (he : e ≠ 0) {V : Type} [Zero V] {x : Gal(Ω/E) → V}
    (h_above : ∀ g ∈ shaLocalSet l E e, x g = 0)
    (h_unram : ∀ g ∈ inertiaAbove (placesDividing E l)ᶜ, x g = 0) {g : Gal(Ω/ℚ)}
    (h_local : g ∈ inertiaAbove (placesDividing ℚ l)ᶜ ∪ shaLocalSet l ℚ 1) (u : Gal(Ω/ℚ))
    {w : Gal(Ω/E)} (hw : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w = conj u g) :
    x w = 0 := by sorry

attribute [local simp] mul_assoc tateTwist in

lemma New.exists_character_components {N : ℕ} [NeZero N] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
    [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)] {e : ℕ} (he : e ≠ 0) (n : ℕ) :
    ∃ (σ : (ZMod N)ˣ → Gal(Ω/ℚ)) (b : Gal(Ω/ℚ) → Gal(Ω/ℚ) → Gal(Ω/E)),
      ∀ x ∈ shaOdd l E O e n,
        let z (ψ : DirichletCharacter O N) : Gal(Ω/ℚ) → QuotSpan (l ^ n : O) :=
          ∑ t : (ZMod N)ˣ, fun g : Gal(Ω/ℚ) ↦
            (cyclotomicPowDirichlet l e ψ (σ t)).val • x (b (σ t) g) ()
        (∀ ψ : DirichletCharacter O N, z ψ ∈ component l e ψ n) ∧
        ((∀ ψ : DirichletCharacter O N, cyclotomicPowDirichlet l e ψ cmConj = -1 → z ψ = 0) →
          (4 * φ N) • x = 0) := by sorry

private lemma prod_Ioo_pow_le_two_pow_of_le_two_pow {N t y : ℕ} {X : ℕ → ℕ} (hy : N + t + 3 = y)
    (hX_le : ∀ e : ℕ, e ≠ 0 → X e ≤ 2 ^ (N + e + 3) ^ 6) :
    (∏ e ∈ Ioo 0 t, 4 * φ N * (4 * X e * X e)) ^ y ^ 20 ≤ 2 ^ (4 * y ^ 27) := by sorry

lemma New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound {N : ℕ} [NeZero N] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ) [ThePrime l] (O : Type)
    [CommRing O] [PadicIntegerRing O l] [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)]
    {e : ℕ} (he : e ≠ 0) (n : ℕ) {X : ℕ} (h_stick : IsStickelbergerBound N e X) :
    ∀ z ∈ shaOdd l E O e n, (4 * φ N * (4 * X * X)) • z = 0 := by sorry

lemma New.OddPart.length_shaOdd_le_addVal_pow {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l : ℕ} [ThePrime l] {O : Type} [CommRing O] [PadicIntegerRing O l]
    {e n m k : ℕ} (h_kill : ∀ z ∈ shaOdd l E O e n, m • z = 0) {ι : Type} [Fintype ι]
    (p : ι → Gal(Ω/E)) (h_card : Fintype.card ι ≤ k)
    (h_detect : ∀ z ∈ shaOdd l E O e n, (∀ i : ι, z (p i) = 0) → z = 0) :
    length O (shaOdd l E O e n) ≤ addVal O (m ^ k : ℕ) := by sorry

lemma New.OddPart.length_shaOdd_le_of_le_sq {N : ℕ} [NeZero N] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (e n : ℕ) {y : ℕ}
    (hN_le : N ≤ y) (hl_le : l ≤ y ^ 2) {m : ℕ}
    (h_kill : ∀ z ∈ shaOdd l E O e n, m • z = 0) :
    length O (shaOdd l E O e n) ≤ addVal O (m ^ y ^ 20 : ℕ) := by sorry

lemma New.OddPart.length_shaOdd_le_of_sq_lt {N : ℕ} [NeZero N] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [hl_prime : ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
    [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)] {e : ℕ} (he : e ≠ 0) (n : ℕ) {y : ℕ}
    (h_le_y : N + e + 3 ≤ y) (hl_gt : y ^ 2 < l) {X : ℕ} (hX_ne : X ≠ 0) (hX_le : X ≤ 2 ^ y ^ 6)
    (h_stick : IsStickelbergerBound N e X) :
    length O (shaOdd l E O e n) ≤ addVal O ((4 * φ N * (4 * X * X)) ^ y ^ 20 : ℕ) := by sorry

lemma New.exists_length_shaOdd_le (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) :
    ∃ X : ℕ, X ≠ 0 ∧
      X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber E ∧
      ∀ (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l],
        HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ) →
        ∀ e : ℕ, e < t → ∀ n : ℕ, length O (shaOdd l E O e n) ≤ addVal O X := by sorry

end OddShaBound
