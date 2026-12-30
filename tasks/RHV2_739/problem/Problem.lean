import New.UpperBound.Seesaw.NeighbourLattice

namespace New.Seesaw

noncomputable section

open Matrix Space WeilData Exchange Finset Weil Valued Splitting stdLattice DoubleLiftData
  TensorProduct
  PairIndex

section Translations

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} {P : Finset (FinPlace E)}
  {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

variable (E X X' X'') in

abbrev stdPairSpace : Space E (PairIndex X X'' × X') (homSigns 1 (-1 ⊕ᵥ 1)) :=
  (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))

def gluedTranslate (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E)) :
    ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart :=
  doubleLiftGluing X X' P N X''
    (((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).heisenbergFinPart t.1
        ⟨((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).vacElem, vacElem_mem_finitePart⟩ ⊗ₜ
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).heisenbergFinPart t.2
        ⟨((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).vacElem, vacElem_mem_finitePart⟩)

def IsAdmissibleEval {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (β : Ô E) (L : 𝒮 (V'.hom (flipSum V V'')) →
      ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
        ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart)
    (d : ι ⊕ ι'' → 𝔸f E) : Prop :=
  ∃ C : ℂ, ∀ (n : ℕ) (p : Prop), N.Coprime n →
    ∀ y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ d i.1,
      IsAdmissibleCombination
        (fun t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E) ↦
          C • gluedTranslate N P t)
        (translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) ×ˢ
          translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E))) n
        (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β})) p 1
        (L ((V'.hom (flipSum V V'')).finHeisenbergOp y (V'.hom (flipSum V V'')).vacElem))

lemma semichar_eq_one_of_smul_eq (hπ : IsSplitSquarefree P (N : E) π) {ι : Type} [Fintype ι]
    {x : ι → 𝔸f E} (hx : star (idem P : 𝔸f E) • x = x) : semichar x = 1 := by sorry

section Commute

variable [Fact N.Prime] {s : PairIndex X X'' × X' → ℤˣ} (Z : Space E (PairIndex X X'' × X') s)
  {x : PairIndex X X'' × X' → 𝔸f E}

omit [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in

lemma star_neighbourTranslation_dotProduct_eq_zero (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    star (neighbourTranslation X X'' y) ⬝ᵥ x = 0 := by sorry

lemma finHeisenbergOp_neighbourTranslation_add (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp (neighbourTranslation X X'' y + x) f =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by sorry

lemma finHeisenbergOp_comm_neighbourTranslation (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp x (Z.finHeisenbergOp (neighbourTranslation X X'' y) f) =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by sorry

end Commute

omit [WeilData E] [Fintype X] [DecidableEq X] [Fintype X''] [DecidableEq X''] in

lemma v_selfOrConj_eq_one (hκ : IsScalingAtM N β δ κ) {ι ι' : Type} (b : ι ⊕ ι') {w : FinPlace E}
    (hw : ↑N ∈ w.asIdeal) : v (selfOrConj β b w) = 1 := by sorry

omit [Fintype X] [DecidableEq X] [Fintype X''] [DecidableEq X''] in

lemma exists_finHeisenbergOp_vacElem_eq_of_coprime (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ)
    {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    [DecidableEq ι''] {s : (ι ⊕ ι'') × ι' → ℤˣ} (W : Space E ((ι ⊕ ι'') × ι') s) {n : ℕ}
    (hn : N.Coprime n) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ y' ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        y' ∈ vanishingAbove ((ι ⊕ ι'') × ι') P ∧
          W.finHeisenbergOp y W.vacElem = ζ • W.finHeisenbergOp y' W.vacElem := by sorry

end Translations

section Edges

variable {E : Type} [Field E] [CMType E] [WeilData E] {ι ι' ι'' : Type} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}

lemma arrowTensor_tmul (Φ : (V.hom V').finitePart) (Ψ : (V'.hom V'').finitePart) :
    arrowTensor (Φ ⊗ₜ[ℂ] Ψ) = arrowProduct (Φ : 𝒮 (V.hom V')) (Ψ : 𝒮 (V'.hom V'')) := by sorry

lemma finHeisenbergOp_vacElem_eq_smul_arrowTensor (z : (ι ⊕ ι'') × ι' → 𝔸f E) :
    (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      semichar (fun i : ι' × ι ↦ z (Sum.inl i.2, i.1)) ^ 2 • arrowTensor
        ((V.hom V').heisenbergFinPart
            (fun i : ι' × ι ↦ (normNegOne (E := E) : 𝔸f E) * star (z (Sum.inl i.2, i.1)))
            ⟨(V.hom V').vacElem, vacElem_mem_finitePart⟩ ⊗ₜ[ℂ]
          (V'.hom V'').heisenbergFinPart (fun i : ι'' × ι' ↦ z (Sum.inr i.1, i.2))
            ⟨(V'.hom V'').vacElem, vacElem_mem_finitePart⟩) := by sorry

end Edges

section Sum

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} [Fact N.Prime]
  {P : Finset (FinPlace E)} {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

open scoped Classical in

lemma arrowTensor_doubleLiftGluing (hπ : IsSplitSquarefree P (N : E) π)
    (t : ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart) :
    arrowTensor (doubleLiftGluing X X' P N X'' t) =
      ∑ y : X' → P → ZMod N,
        (stdPairSpace E X X' X'').finHeisenbergOp (neighbourTranslation X X'' y)
          (arrowTensor t) := by sorry

open scoped Classical in

lemma exists_sum_finHeisenbergOp_neighbourTranslation_eq (hπ : IsSplitSquarefree P (N : E) π)
    {n : ℕ} {z : PairIndex X X'' × X' → 𝔸f E}
    (hz : z ∈ weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ t₁ ∈ translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)),
        ∃ t₂ ∈ translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E)),
          ∑ y : X' → P → ZMod N, (stdPairSpace E X X' X'').finHeisenbergOp
            (neighbourTranslation X X'' y)
              ((stdPairSpace E X X' X'').finHeisenbergOp z (stdPairSpace E X X' X'').vacElem) =
            ζ • arrowTensor (gluedTranslate N P (t₁, t₂)) := by sorry

open scoped Classical in

theorem isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {n : ℕ} (boundHyp : Prop)
    {x : PairIndex X X'' × X' → 𝔸f E}
    (hx : x ∈ weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1)
    (hx_zero : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    IsAdmissibleCombination
      (fun t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E) ↦
        (Fintype.card (AwayLatticeQuotient X' hπ hκ) : ℂ) • gluedTranslate N P t)
      (translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) ×ˢ
        translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E))) n
      (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β})) boundHyp 1
      (arrowTensor.leftInverse ((stdPairSpace E X X' X'').finHeisenbergOp x
        (∑ a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
          (stdPairSpace E X X' X'').finHeisenbergOp (neighbourCosetRep a)
            (stdPairSpace E X X' X'').vacElem))) := by sorry

end Sum

end

end New.Seesaw
