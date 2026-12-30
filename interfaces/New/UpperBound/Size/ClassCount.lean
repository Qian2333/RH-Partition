import New.Spanning.RemainingTerms.Box
import New.UpperBound.Size.ShortColumns

noncomputable section

section ClassCountBound

open NumberField Matrix Fintype DoubleCoset Units

lemma New.Space.norm_map_mul_apply_le {E n : Type} [Field E] [Fintype n] (φ : E →+* ℂ)
    {M M' : Matrix n n E} {a b : ℝ}
    (hM : ∀ i j : n, ‖φ (M i j)‖ ≤ a) (hM' : ∀ i j : n, ‖φ (M' i j)‖ ≤ b) (i j : n) :
    ‖φ ((M * M') i j)‖ ≤ card n * (a * b) := by sorry

lemma New.Space.norm_gram_apply_le_cube {E n : Type} [Field E] [CMType E] [Fintype n] {N : ℕ}
    [NeZero N] {Y X : Matrix n n E} {w : InfinitePlace E}
    (hY : ∀ i j : n, ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N)
    (hX : ∀ i j : n, ‖Φ w (X i j)‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N) (i j : n) :
    ‖Φ w ((Yᴴ * Y) i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
      ‖Φ w ((Yᴴ * Y * X) i j)‖ ≤ shortBasisConst E n N ^ 3 := by sorry

lemma New.Space.isIntegral_conjTranspose_mul_apply {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] (g : Gf E n) {Y Z : Matrix n n E}
    (hY : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Y.map (algebraMap E (𝔸f E))))
    (hZ : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Z.map (algebraMap E (𝔸f E)))) (i j : n) :
    IsIntegral ℤ ((Yᴴ * Z) i j) := by sorry

lemma New.Space.stdClasses_eq_of_gram_eq {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {g g' : StdClasses (stdLevel E n)} {Y Y' : GL n E} {A A' : GL n (𝔸f E)}
    (hA : A = (g.out⁻¹ : Gf E n) * Y.map (algebraMap E (𝔸f E)))
    (hA' : A' = (g'.out⁻¹ : Gf E n) * Y'.map (algebraMap E (𝔸f E)))
    (h_gram : (Y' : Matrix n n E)ᴴ * Y' = (Y : Matrix n n E)ᴴ * Y)
    (h_int : IsIntMatrix (Ô E) (A' * A⁻¹).val) : g' = g := by sorry

lemma New.Space.card_stdClasses_le {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n] :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by sorry

end ClassCountBound

end
