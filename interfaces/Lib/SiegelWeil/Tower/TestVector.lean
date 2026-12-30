import Lib.SiegelWeil.Tower.RealConeIntegral

noncomputable section

namespace New.Exchange

open Matrix MeasureTheory Complex WeilData Fock Space Splitting MvPolynomial Finset Fintype
  Heisenberg IsVacuum MixedModel Prod

open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {W : Space E n s} {W' : Space E n' s'} {D : W.Splitting W' r}

section Frame

variable {b : GL r (𝔸 E)}

omit [WeilData E] in

lemma frameAt_real_mul_conjTranspose (h : D.IsAdapted 1 b) (w : InfinitePlace E) :
    atRealPlace (D.frameAt 1 b) w * (atRealPlace (D.frameAt 1 b) w)ᴴ = 1 := by sorry

omit [WeilData E] in

lemma signMatrix_mul_frameAt_real (h : D.IsAdapted 1 b) (w : InfinitePlace E) :
    signMatrix s * atRealPlace (D.frameAt 1 b) w = atRealPlace (D.frameAt 1 b) w *
      fromBlocks (n := r ⊕ r) (fromBlocks 0 1 1 0) 0 0 (signMatrix s') := by sorry

omit [Fintype n] in

lemma posProj_eq : posProj s = (2⁻¹ : ℂ) • (1 + signMatrix s) := by sorry

def framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ) (z : InfinitePlace E × n' → ℂ)
    (c : InfinitePlace E × r → ℂ) : InfinitePlace E × n → ℂ :=
  h.mixedModel.L *ᵥ a + h.mixedModel.I *ᵥ z + h.mixedModel.K *ᵥ c

lemma framePoint_eq_mulVec (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) :
    framePoint h a z c = realMatrix (D.frameAt 1 b) *ᵥ
      fun ((w, i) : InfinitePlace E × ((r ⊕ r) ⊕ n')) ↦
        (vecToMatrix a w ⊕ᵥ vecToMatrix c w ⊕ᵥ vecToMatrix z w) i := by sorry

lemma framePoint_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) (w : InfinitePlace E) (l : n) :
    framePoint h a z c (w, l) =
      (atRealPlace (D.frameAt 1 b) w *ᵥ (vecToMatrix a w ⊕ᵥ vecToMatrix c w ⊕ᵥ vecToMatrix z w))
        l := by sorry

lemma posProj_mulVec_framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) :
    posProj (realSigns E s) *ᵥ framePoint h a z c =
      framePoint h (midpoint ℂ a c) (posProj (realSigns E s') *ᵥ z) (midpoint ℂ a c) := by sorry

lemma signMatrix_mulVec_framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) :
    signMatrix (realSigns E s) *ᵥ framePoint h a z a =
      framePoint h a (signMatrix (realSigns E s') *ᵥ z) a := by sorry

lemma framePoint_sub (h : D.IsAdapted 1 b) (a a' c c' : InfinitePlace E × r → ℂ)
    (z z' : InfinitePlace E × n' → ℂ) :
    framePoint h a z c - framePoint h a' z' c' = framePoint h (a - a') (z - z') (c - c') := by sorry

lemma star_framePoint_dotProduct (h : D.IsAdapted 1 b) (a c : InfinitePlace E × r → ℂ)
    (u z : InfinitePlace E × n' → ℂ) :
    star (framePoint h a u a) ⬝ᵥ framePoint h c z c = 2 * star a ⬝ᵥ c + star u ⬝ᵥ z := by sorry

lemma exists_framePoint_eq_of_posProj_eq (h : D.IsAdapted 1 b) {y : InfinitePlace E × n → ℂ}
    (hy : posProj (realSigns E s) *ᵥ y = y) :
    ∃ (c : InfinitePlace E × r → ℂ) (z : InfinitePlace E × n' → ℂ),
      framePoint h c (posProj (realSigns E s') *ᵥ z) c = y := by sorry

lemma slice_realHeisenbergOp_vacElem_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (u : InfinitePlace E × n' → ℂ) {y : InfinitePlace E × n → ℂ}
    (hy : posProj (realSigns E s) *ᵥ y = y) :
    h.mixedModel.slice a (realHeisenbergOp y vacElem) u =
      (realHeisenbergOp y vacElem : fockSpace (realSigns E s)) (framePoint h (-a) u (-a)) := by sorry

lemma realBoxProd_realHeisenbergOp_vacVector {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ}
    {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (y : ι₁ → ℂ) :
    realBoxProd he (realHeisenbergOp y vacVector) vacVector =
      realHeisenbergOp ((realCoordSum he).equiv (y, 0)) vacVector := by sorry

lemma slice_polyVector_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (u : InfinitePlace E × n' → ℂ)
    (P : MvPolynomial {i : InfinitePlace E × n // realSigns E s i = 1} ℂ) :
    h.mixedModel.slice a (polyVector (realSigns E s) (rename Subtype.val P)) u =
      polyVector (realSigns E s) (rename Subtype.val P) (framePoint h (-a) u (-a)) := by sorry

end Frame

def tateVector (s : n → ℤˣ) (m : InfinitePlace E → ℕ) : PairFock E s s :=
  polyVector (realSigns E (homSigns s s)) (∏ w : InfinitePlace E, ∏ i : n, X (w, i, i) ^ m w)

omit [WeilData E] in

lemma isSchwartzVector_tateVector (s : n → ℤˣ) (m : InfinitePlace E → ℕ) :
    IsSchwartzVector (tateVector s m) := by sorry

omit [WeilData E] in

lemma realPairWeil_tateVector (hs : Function.Bijective s) (m : InfinitePlace E → ℕ) {g : GInf E s}
    (hg : ∀ w : InfinitePlace E, (g w : Matrix n n ℂ) ∈ blockDiagAlg s) :
    realPairWeil (targetWeight n fun w : InfinitePlace E ↦ m w) 0 (1, g) (tateVector s m) =
      tateVector s m := by sorry

variable [IsEmpty n] (A : W'.Splitting W Unit) [IsBaseAdapted A]

lemma framePoint_lineTermSplitting_diag (β : Bool) (a : InfinitePlace E → ℂ)
    (u : InfinitePlace E × n × n → ℂ) (w : InfinitePlace E) (i : n') :
    let x : InfinitePlace E × LineIndex n n → ℂ :=
      fun p : InfinitePlace E × LineIndex n n ↦ a p.1 * p.2.isRight.toNat
    framePoint (isAdapted_lineTermSplitting A A β) (-x) u (-x) (w, i, i) = -a w := by sorry

lemma lineTermReal_tateVector (hn : Fintype.card n' = 2) (m : InfinitePlace E → ℕ) (β : Bool)
    (a : InfinitePlace E → ℂ) :
    lineTermReal A A β a (tateVector s' m) =
      (Real.exp (-∑ w : InfinitePlace E, ‖a w‖ ^ 2) *
        ∏ w : InfinitePlace E, star (a w) ^ (2 * m w) : ℂ) • vacVector := by sorry

theorem coneIntegrand_tateVector (hs : Function.Bijective s') (m : InfinitePlace E → ℕ) (β : Bool)
    (z : ℝ) (p : maxCompact E s' × (InfinitePlace E → ℂ)ˣ) :
    coneIntegrand A A (fun w : InfinitePlace E ↦ m w) β z (tateVector s' m) p =
      (Real.exp (-∑ w : InfinitePlace E, ‖p.2.val w‖ ^ 2) * ideleAbs (realIdele p.2) ^ z *
        ∏ w : InfinitePlace E, normSq (p.2.val w) ^ m w) • vacVector := by sorry

end New.Exchange

end
