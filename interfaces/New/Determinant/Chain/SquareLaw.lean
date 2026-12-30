import New.Determinant.Exchange.MatchingPartners

noncomputable section

section SquareLaw

open Matrix Finset Fintype Equiv Function MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

structure SquareLaw [CommRing R] (χ : MulChar R ℂ) (σ : b ⊕ a ≃ n) (c : ℂ) (L : Matrix a n R → ℂ)
    (L' : Matrix n b R → ℂ) where

  left_mul (k : GL a R) (x : Matrix a n R) : L (k.val * x) = χ k.val.det * L x

  right_mul (k : GL b R) (y : Matrix n b R) : L' (y * k.val) = χ k.val.det * L' y

  sum_eq_of_areMatched (Φ : Matrix a n R → ℂ) (Ψ : Matrix n b R → ℂ) :
      AreMatched ⊤ σ χ Φ Ψ → ∑ y : Matrix n b R, Ψ y * L' y = c * ∑ x : Matrix a n R, Φ x * L x

variable (R) in

abbrev pointDatum [CommRing R] [DecidableEq R] :
    Matrix (a ⊕ b) a R → ℂ := Pi.single (inclMatrix R Sum.inl) 1

def nextDatum [CommRing R] [DecidableEq R]
    (p : Matrix n a R → ℂ) (y : Matrix (n ⊕ b) (a ⊕ b) R) : ℂ :=
  if y.toBlocks₂₂ = 1 ∧ y.toBlocks₂₁ = 0 then p (-y.toBlocks₁₁) / Fintype.card (Matrix n b R) else 0

def swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b :=
  (sumAssoc a n b).symm.trans (((sumComm a n).sumCongr (Equiv.refl b)).trans (sumAssoc n a b))

lemma sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w : Matrix (N ⊕ n) a R, f w = ∑ y : Matrix N a R, ∑ z : Matrix n a R, f (fromRows y z) := by sorry

lemma sum_eq_sum_fromCols (f : Matrix a (N ⊕ n) R → ℂ) :
    ∑ w : Matrix a (N ⊕ n) R, f w = ∑ z : Matrix a n R, ∑ y : Matrix a N R, f (fromCols y z) := by sorry

lemma sum_eq_sum_fromBlocks (f : Matrix (N ⊕ n) (a ⊕ b) R → ℂ) :
    ∑ w : Matrix (N ⊕ n) (a ⊕ b) R, f w =
      ∑ B : Matrix N b R, ∑ A : Matrix N a R, ∑ D : Matrix n b R, ∑ C : Matrix n a R,
        f (fromBlocks A B C D) := by sorry

variable [CommRing R]

omit [Fintype R] [Fintype a] [Fintype b] in

lemma inclMatrix_inl : inclMatrix R Sum.inl = fromRows 1 (0 : Matrix b a R) := by sorry

lemma sum_nextDatum_mul [DecidableEq R] (p : Matrix n a R → ℂ) (F : Matrix (n ⊕ b) (a ⊕ b) R → ℂ) :
    ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * F x =
      ∑ s : Matrix n b R, ∑ η : Matrix n a R,
        p (-η) / Fintype.card (Matrix n b R) * F (fromBlocks η s 0 1) := by sorry

omit [DecidableEq a] in

lemma star_nextDatum [DecidableEq R] (p : Matrix n a R → ℂ) :
    star (nextDatum (b := b) p) = nextDatum (star p) := by sorry

lemma sum_inv_det_mul_eq_card_mul [DecidableEq R] (χ : MulChar R ℂ) {f : Matrix a a R → ℂ} {v : ℂ}
    (hf : ∀ g : GL a R, f g.val = χ g.val.det * v) :
    ∑ u : Matrix a a R, χ⁻¹ u.det * f u = Fintype.card (GL a R) * v := by sorry

lemma SquareLaw.card_mul_apply_fromRows_eq [DecidableEq R] {χ : MulChar R ℂ} {σ : b ⊕ a ≃ n} {c : ℂ}
    {L : Matrix a n R → ℂ} {L' : Matrix n b R → ℂ} (hL : SquareLaw χ σ c L L') (w : Matrix a b R) :
    Fintype.card (GL b R) * L' ((fromRows 1 (-w)).submatrix σ.symm id) =
      c * (Fintype.card (GL a R) * L ((fromCols w 1).submatrix id σ.symm)) := by sorry

lemma SquareLaw.sum_eq_nextDatum [DecidableEq R] {χ : MulChar R ℂ} {c : ℂ}
    {L : Matrix (n ⊕ b) (n ⊕ a ⊕ b) R → ℂ} {L' : Matrix (n ⊕ a ⊕ b) a R → ℂ}
    (hL : SquareLaw χ (swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b) c L L') (p : Matrix n a R → ℂ) :
    Fintype.card (GL a R) * ∑ y : Matrix n a R, p y * L' (fromRows y (inclMatrix R Sum.inl)) =
      c * Fintype.card (GL (n ⊕ b) R) *
        ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * L (fromCols (inclMatrix R Sum.inl) x) := by sorry

abbrev blockInlGL (e : b ⊕ a ≃ n) : GL b R →* GL n R :=
  (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (MonoidHom.inl (GL b R) (GL a R)))

omit [Fintype R] in
lemma blockInlGL_sumEmpty (g : GL b R) : blockInlGL (sumEmpty b Empty) g = g := by sorry

def matchOf (χ : MulChar R ℂ) (e : b ⊕ a ≃ n) (Ψ : Matrix n b R → ℂ) : Matrix a n R → ℂ :=
  extend (invLastRows e) (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ)) 0

variable {χ : MulChar R ℂ} {e : b ⊕ a ≃ n} {Φ Φ' : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ}

omit [Fintype R] in

lemma exists_firstCols_eq_mul_of_invLastRows_eq {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    ∃ h : GL b R, firstCols e γ' = firstCols e γ * h.val ∧ γ'.val.det = γ.val.det * h.val.det := by sorry

omit [Fintype R] in

lemma areMatched_matchOf
    (h_supp : ∀ y : Matrix n b R, Ψ y ≠ 0 → ∃ γ : GL n R, y = firstCols e γ)
    (h_right_mul : ∀ (y : Matrix n b R) (h : GL b R), χ h.val.det * Ψ (y * h.val) = Ψ y) :
    AreMatched ⊤ e χ (matchOf χ e Ψ) Ψ := by sorry

omit [DecidableEq a] [Fintype b] [DecidableEq b] in

lemma _root_.New.AreMatched.unique [DecidableEq R]
    (hΦ : AreMatched ⊤ e χ Φ Ψ) (hΦ' : AreMatched ⊤ e χ Φ' Ψ) :
    Φ = Φ' := by sorry

omit [Fintype R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in

lemma _root_.New.AreMatched.translate
    (h_matched : AreMatched (⊤ : Subring R) e χ Φ Ψ) (c : ℂ) (g : GL n R) :
    AreMatched (⊤ : Subring R) e χ (fun x : Matrix a n R ↦ c * χ g.val.det * Φ (x * g.val))
      fun y : Matrix n b R ↦ c * Ψ (g⁻¹.val * y) := by sorry

omit [Fintype N] in

lemma hasLeftInv_submatrix_invLastRows (k : GL n R) {s : Matrix b n R}
    (hs : s * firstCols e k = 1) {f : N → n} (hf : Injective f) (h_zero : s.submatrix id f = 0) :
    HasLeftInv ((invLastRows e k).submatrix id f) := by sorry

lemma hasLeftInv_toCols_of_hasLeftInv_toRows (e : b ⊕ a ≃ N ⊕ n) (k : GL (N ⊕ n) R) :
    (HasLeftInv (firstCols e k).toRows₁ → HasLeftInv (invLastRows e k).toCols₂) ∧
    (HasLeftInv (firstCols e k).toRows₂ → HasLeftInv (invLastRows e k).toCols₁) := by sorry

omit [Fintype R] in

lemma exists_eq_firstCols (hR : IsValuationPair (⊤ : Subring R)) (e : b ⊕ a ≃ N ⊕ n)
    {y : Matrix (N ⊕ n) b R} (h_leftInv : HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂) :
    ∃ γ : GL (N ⊕ n) R, y = firstCols e γ := by sorry

end New.Exchange

end SquareLaw

section SquareLawFourier

open Matrix Finset Fintype

namespace New.Exchange

lemma matrixFourier_nextDatum_fromBlocks {R a b n : Type} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (p : Matrix n a R → ℂ) (A : Matrix a n R)
    (B : Matrix a b R) (C : Matrix b n R) (D : Matrix b b R) :
    matrixFourier ψ (nextDatum p) (fromBlocks A B C D) =
      if C = 0 then matrixFourier ψ p (-A) * ψ D.trace else 0 := by sorry

lemma exists_sum_matrixFourier_nextDatum_eq {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (N M T : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype T]
    [DecidableEq T] {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = card R ^ (card T * (card T + card N * 2)) ∧
      ∀ {L : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R → ℂ} (p : Matrix M N R → ℂ),
        (∀ (k : GL (N ⊕ T) R) (x : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R),
          L (k.val * x) = χ k.val.det * L x) →
        ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) =
          γ * ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            nextDatum (matrixFourier ψ (star p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by sorry

lemma SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum {R : Type} [CommRing R] [Fintype R]
    [DecidableEq R]
    (N T : Type) [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] {χ : MulChar R ℂ}
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ,

      ‖γ‖ ^ 2 * card R ^ (card T * (card T + card N * 2)) = 1 ∧

      ∀ {c : ℂ} {L : Matrix (N ⊕ T) (N ⊕ (N ⊕ T) ⊕ T) R → ℂ}
        {L' : Matrix (N ⊕ (N ⊕ T) ⊕ T) (N ⊕ T) R → ℂ} (p : Matrix (N ⊕ T) N R → ℂ),
        SquareLaw χ (swapFirstTwo (a := N ⊕ T) (b := T) (n := N)) c L L' →
        ∑ y : Matrix N (N ⊕ T) R,
            matrixFourier ψ (star p) y * L' (fromRows y (inclMatrix R Sum.inl)) =
          γ * c * ∑ x : Matrix (N ⊕ T) ((N ⊕ T) ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by sorry

end New.Exchange

end SquareLawFourier

end
