import New.UpperBound.Seesaw.NeighbourVacuum

noncomputable section

namespace New.Seesaw

section GluedLattice

open NumberField Matrix Valued

variable {n n₀ : Type} [Fintype n]

lemma inv_xFin_mulVec_mem_of_spansLattice {E : Type} [Field E] [CMType E]
    [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    {s : n → ℤˣ} {N : E} {m : ℕ} {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {V : Space E n s}
    {Y : Grading V N (n₀ ⊕ Unit) m} (hL : Y.SpansLattice a π u) (hm : Odd m) {x : n₀ ⊕ Unit → 𝔸f E}
    {c : 𝔸f E} (hx_int : ∀ i : n₀, x (Sum.inl i) ∈ Ô E)
    (hx_last : star (π : 𝔸f E) * x (Sum.inr ()) ∈ Ô E)
    (hc : c ∈ Ô E) {vec : n → 𝔸f E}
    (h_gradeZero : ∀ i : n₀ ⊕ Unit, vec (Y.indexEquiv (Sum.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv (Sum.inr b)) =
      if 2 * b.val + 1 = m then u * (↑π⁻¹ * x (Sum.inr ()) + c) else 0) :
    V.xFin⁻¹.val *ᵥ vec ∈ stdLattice E n := by sorry

end GluedLattice

section AdmissibleEvaluation

open Matrix Space WeilData Kronecker Exchange Finset Weil Valued Prod Grading Splitting stdLattice
  DoubleLiftData TensorProduct PairIndex

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

section Lift

variable {ι ι' ι'' μ q : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype μ] [DecidableEq μ] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ Unit) m'}

variable (E) in

def flipScale : (𝔸f E)ˣ :=
  Units.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).toMonoidHom
    (star (flipIdele normNegOne 1))

lemma coe_flipScale :
    (flipScale E : 𝔸f E) = star (normNegOne (E := E) : 𝔸f E) * ↑(star α * α⁻¹ : (𝔸f E)ˣ) := by sorry

variable (V V'') in

lemma inv_xFin_flipSum :
    (flipSum V V'').xFin⁻¹.val =
      fromBlocks ((flipScale E)⁻¹.val • V.xFin⁻¹.val) 0 0 V''.xFin⁻¹.val := by sorry

variable (V V'') in

lemma inv_xFin_flipSum_mulVec_mem_iff (y : ι ⊕ ι'' → 𝔸f E) :
    (flipSum V V'').xFin⁻¹.val *ᵥ y ∈ stdLattice E (ι ⊕ ι'') ↔
      V.xFin⁻¹.val *ᵥ ((flipScale E)⁻¹.val • y ∘ Sum.inl) ∈ stdLattice E ι ∧
        V''.xFin⁻¹.val *ᵥ (y ∘ Sum.inr) ∈ stdLattice E ι'' := by sorry

def _root_.New.Grading.gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Matrix (X' ⊕ Unit) ι' (𝔸f E) :=
  (inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl))ᵀ * V'.xFin.val

omit [WeilData E] in

lemma _root_.New.Grading.isIntMatrix_gradeZeroRows {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u) (h_even : ¬Odd m') : IsIntMatrix (Ô E) Y'.gradeZeroRows := by sorry

omit [WeilData E] in

lemma _root_.New.Grading.conjTranspose_gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Y'.gradeZeroRowsᴴ = V'.xFin⁻¹.val * inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl) := by sorry

namespace DoubleLiftData

variable {Y'' : Grading V'' N μ m''} (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'')
  (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (κ : PairIndex X X'' → 𝔸f E)

def liftVector (c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : ι ⊕ ι'' → 𝔸f E :=
  D.zeroPart.incl.map (algebraMap E (𝔸f E)) *ᵥ
    ((0 ⊕ᵥ fun _ ↦ flipScale E * u * c) ⊕ᵥ
      ((fun _ : X ⊕ Unit ↦ (flipScale E : 𝔸f E)) ⊕ᵥ (1 : X'' ⊕ Unit → 𝔸f E)) * κ * x)

def LiftsNeighbours (δ : 𝔸f E) : Prop :=
  ∀ (c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E), IsNeighbourVector π δ c x →
    (flipSum V V'').xFin⁻¹.val *ᵥ D.liftVector u κ c x ∈ stdLattice E (ι ⊕ ι'')

def MatchesDenominators (β : Ô E) : Prop :=
  ∀ (i : ι ⊕ ι'') (b : PairIndex X X''), D.zeroPart.incl i (Sum.inr b) ≠ 0 →
    ∀ w : FinPlace E, v (selfOrConj β i w) = v ((selfOrConj β b * κ b) w)

def neighbourLift : Matrix (ι ⊕ ι'') (PairIndex X X'') (𝔸f E) :=
  (of fun j ↦ (flipSum V V'').xFin⁻¹.val *ᵥ
    D.liftVector u κ (neighbourCoeff X X'' P π j) ((neighbourMatrix X X'' P π).col j))ᵀ

variable (q) in

def planeCoeff : Matrix q (PairIndex X X'') (𝔸f E) :=
  of fun _ j ↦ flipScale E * u * neighbourCoeff X X'' P π j

variable (q Y Y' Y'') in

def isotropicCoeff :
    Matrix ({r : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2} ⊕
      q × (X' ⊕ Unit)) (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
  fromRows 0 (planeCoeff q P π u ⊗ₖ 1)

def latticeLift : Matrix ((ι ⊕ ι'') × ι') (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
  D.neighbourLift P π u κ ⊗ₖ Y'.gradeZeroRowsᵀ

variable {P π u κ} {a : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}

lemma conjTranspose_latticeLift_mulVec_stackedStringMapFin :
    (D.latticeLift P π u κ)ᴴ *ᵥ stackedStringMapFin Y Y' Y'' = 0 := by sorry

variable [Fact N.Prime]

lemma latticeLift_eq_latticeUnitary_add_isotropic (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    D.latticeLift P π u κ =
      D.splitting.iFin * (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val +
        D.splitting.isotropicBasisFin * isotropicCoeff q Y Y' Y'' P π u := by sorry

lemma isIntMatrix_latticeLift (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)} (hL : Y'.SpansLattice a π u')
    (h_lift : D.LiftsNeighbours π u κ δ) : IsIntMatrix (Ô E) (D.latticeLift P π u κ) := by sorry

lemma zeroTermLattice_splitting_eq (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    zeroTermLattice D.splitting = neighbourLattice (X' ⊕ Unit) hπ hκ := by sorry

section

omit [Fintype X']

omit [Fact N.Prime] in

lemma evalAt_liftVector_eq_zero {j : PairIndex X X''} {w : FinPlace E} (hw_star : star w ∉ P)
    (hw_star_star : star (star w) ∉ P) {l : ι ⊕ ι''}
    (hl : D.zeroPart.incl l (Sum.inr j) = 0) :
    evalAt (star w) (D.liftVector u κ (neighbourCoeff X X'' P π j)
      ((neighbourMatrix X X'' P π).col j) l) = 0 := by sorry

omit [Fact N.Prime] in

lemma evalAt_neighbourLift_eq_zero (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) {i : ι ⊕ ι''} {j : PairIndex X X''} {w : FinPlace E}
    (h_ne : v (selfOrConj β i w) ≠ v ((selfOrConj β j * κ j) w)) :
    evalAt (star w) (D.neighbourLift P π u κ i j) = 0 := by sorry

omit [Fact N.Prime] in

lemma conjTranspose_latticeLift_mulVec_mem (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ))
    {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) :
    (D.latticeLift P π u κ)ᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 * κ j.1 := by sorry

end

lemma latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val *ᵥ (D.latticeLift P π u κ)ᴴ *ᵥ y =
      D.splitting.iFinᴴ *ᵥ y := by sorry

lemma conjTranspose_iFin_mulVec_mem (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) (h_match : D.MatchesDenominators κ β)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1)
    (hy_vanish : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    D.splitting.iFinᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 := by sorry

lemma exists_finEval_finHeisenbergOp_vacElem (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      D.finEval (finHeisenbergOp (V'.hom (flipSum V V'')) y (vacElem (V'.hom (flipSum V V'')))) =
        ζ • arrowTensor.leftInverse
          ((stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y)
            (zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))))) := by sorry

open scoped Classical in

lemma exists_zeroTermFin_splitting_vacElem_eq_sum (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    ∃ c ≠ (0 : ℂ), zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))) =
      c • ∑ r : (X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ,
        (stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (neighbourCosetRep r)
          (stdPairSpace E X (X' ⊕ Unit) X'').vacElem := by sorry

end DoubleLiftData

theorem isAdmissibleEval_finEval {Y'' : Grading V'' N μ m''} [Fact N.Prime]
    {P : Finset (FinPlace E)} {a π : (𝔸f E)ˣ} {u u' : unitary (𝔸f E)} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E}
    (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'') (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ)
    (h_match : D.MatchesDenominators κ β) :
    IsAdmissibleEval N P β D.finEval (selfOrConj β) := by sorry

end Lift

section Pairs

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}

lemma liftsNeighbours_middleDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N (X'' ⊕ Unit) m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) (hm : m ≠ 1)
    {a π : (𝔸f E)ˣ} {u u'' : unitary (𝔸f E)} {δ : 𝔸f E}
    (hL : Y.SpansLattice a π u) (hL'' : Y''.SpansLattice a π u'')
    (h_scale : (flipScale E : 𝔸f E) * u = star (normNegOne (E := E) : 𝔸f E) * δ * u'') :
    (middleDoubleLift Y Y' Y'' h_string h_card hm).LiftsNeighbours π u 1 δ := by sorry

lemma matchesDenominators_middleDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N (X'' ⊕ Unit) m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) (hm : m ≠ 1) {β : Ô E} :
    (middleDoubleLift Y Y' Y'' h_string h_card hm).MatchesDenominators 1 β := by sorry

variable (X X'') in

def lastScaling (δ : 𝔸f E) : PairIndex X X'' → 𝔸f E := 1 ⊕ᵥ (1 ⊕ᵥ fun _ ↦ δ)

lemma liftsNeighbours_lastDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} [V''.IsStd] {Y'' : Grading V'' N X'' m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N) (hm : m = 1)
    {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {δ : 𝔸f E}
    (hπ : (↑π⁻¹ : 𝔸f E) = algebraMap E (𝔸f E) p⁻¹) (hL : Y.SpansLattice a π u)
    (h_scale : (flipScale E : 𝔸f E) * u = star (normNegOne (E := E) : 𝔸f E) * δ) :
    (lastDoubleLift Y Y' Y'' h_string h_card hp hm).LiftsNeighbours π u (lastScaling X X'' δ)
      δ := by sorry

lemma matchesDenominators_lastDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N X'' m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N) (hm : m = 1)
    {β : Ô E} {δ : 𝔸f E} (hδ : ∀ w : FinPlace E, v ((star (β : 𝔸f E) * δ) w) = v ((β : 𝔸f E) w)) :
    (lastDoubleLift Y Y' Y'' h_string h_card hp hm).MatchesDenominators (lastScaling X X'' δ)
      β := by sorry

end Pairs

end AdmissibleEvaluation

end New.Seesaw

end
