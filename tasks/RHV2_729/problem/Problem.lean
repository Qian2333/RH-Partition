import New.UpperBound.Seesaw.EdgePairEvaluation

namespace New.Seesaw

noncomputable section

open Matrix Space WeilData Kronecker Exchange Finset Weil Valued stdLattice

section Denominators

open NumberField

variable {E n n₀ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {q : ℕ}

def selfOrConj {ι κ : Type*} (β : Ô E) (j : ι ⊕ κ) : 𝔸f E :=
  if j.isLeft then (β : 𝔸f E) else star (β : 𝔸f E)

omit [IsCMField E] in

lemma mem_weightedTranslations {ι : Type*} {d x : ι → 𝔸f E} :
    x ∈ weightedTranslations q d ↔
      ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v (d i w) * v (x i w) ≤ 1 := by sorry

lemma conjTranspose_mulVec_mem_weightedTranslations {M : Matrix n n₀ (𝔸f E)}
    (hM_int : IsIntMatrix (Ô E) M) {d y : n → 𝔸f E} {d' : n₀ → 𝔸f E}
    (hy : y ∈ weightedTranslations q d) (hM_zero : ∀ (i : n) (j : n₀) (w : FinPlace E),
      v (d i w) ≠ v (d' j w) → M i j (star w) = 0) :
    Mᴴ *ᵥ y ∈ weightedTranslations q d' := by sorry

lemma star_mem_weightedTranslations {ι X : Type*} {c : 𝔸f E} (hc : c ∈ Ô E) {d x : ι → 𝔸f E}
    (hx : x ∈ weightedTranslations q d) (f : X → ι) :
    (fun i : X ↦ c * star (x (f i))) ∈ weightedTranslations q fun i : X ↦ star (d (f i)) := by sorry

end Denominators

abbrev PairIndex (X X'' : Type) : Type := (X ⊕ Unit) ⊕ X'' ⊕ Unit

abbrev PairIndex.lastSource {X X'' : Type} : PairIndex X X'' := Sum.inl (Sum.inr ())

abbrev PairIndex.lastTarget {X X'' : Type} : PairIndex X X'' := Sum.inr (Sum.inr ())

open PairIndex

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

structure IsNeighbourVector (π : (𝔸f E)ˣ) (δ c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : Prop where

  mul_coeff : δ * c = c

  mem_of_ne (i : PairIndex X X'') (h_source : i ≠ lastSource) (h_target : i ≠ lastTarget) :
    x i ∈ Ô E

  star_mul_mem (i : PairIndex X X'') : star (π : 𝔸f E) * x i ∈ Ô E

  sub_source_mem : c - ↑π⁻¹ * x lastSource ∈ Ô E

  sub_target_mem : star (normNegOne (E := E) : 𝔸f E) * c - ↑π⁻¹ * x lastTarget ∈ Ô E

structure IsScalingAtM (N : ℕ) (β : Ô E) (δ : 𝔸f E) (κ : PairIndex X X'' → 𝔸f E) : Prop where

  mul_star_self_eq_one : δ * star δ = 1

  apply_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : δ w = 1

  v_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : v ((β : 𝔸f E) w) = 1

  eq_one_or_eq (b : PairIndex X X'') : κ b = 1 ∨ κ b = δ

  star_mul_mem (b : PairIndex X X'') : star (β : 𝔸f E) * κ b ∈ Ô E

  selfOrConj_mul_mem (b : PairIndex X X'') : selfOrConj β b * κ b ∈ Ô E

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

def neighbourAxis : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ 1) ⊕ᵥ (0 ⊕ᵥ fun _ ↦ star ((normNegOne (E := E) : 𝔸f E) * idem P))

def neighbourScale : 𝔸f E :=
  idem P * ((π : 𝔸f E) - 1) + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)

def neighbourMatrix : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
  1 + neighbourScale P π • vecMulVec (neighbourAxis X X'' P) (star (neighbourAxis X X'' P))

def neighbourCoeff : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * star (idem P)) ⊕ᵥ
    (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * ((normNegOne (E := E) : 𝔸f E) * idem P))

def neighbourTranslation {P : Finset (FinPlace E)} {N : ℕ} (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') : 𝔸f E :=
  Sum.elim (0 ⊕ᵥ fun _ ↦ (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2)))
    (0 ⊕ᵥ fun _ ↦ -star (residueOverN (y i.2))) i.1

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

section Relations

omit [WeilData E] [Fintype X] [Fintype X'] [Fintype X'']

lemma conjTranspose_mul_one_add_smul_vecMulVec {R n : Type*} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {ρ : n → R} {A : R} (hρ : star ρ ⬝ᵥ ρ = 1) (hA : star (1 + A) * (1 + A) = 1) :
    (1 + A • vecMulVec ρ (star ρ))ᴴ * (1 + A • vecMulVec ρ (star ρ)) = 1 := by sorry

lemma IsSplitSquarefree.isConjDisjoint (hπ : IsSplitSquarefree P (N : E) π) :
    Set.IsConjDisjoint (P : Set (FinPlace E)) := by sorry

lemma IsSplitSquarefree.natCast_eq_mul_star (hπ : IsSplitSquarefree P (N : E) π) :
    (N : 𝔸f E) = π * star (π : 𝔸f E) := by sorry

lemma IsSplitSquarefree.mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    (π : 𝔸f E) ∈ Ô E := by sorry

lemma IsSplitSquarefree.star_mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) ∈ Ô E := by sorry

lemma IsSplitSquarefree.one_sub_idem_mul_inv_mem (hπ : IsSplitSquarefree P (N : E) π) :
    (1 - idem P) * (↑π⁻¹ : 𝔸f E) ∈ Ô E := by sorry

lemma star_idem_mul_self (S : Set (FinPlace E)) :
    star (idem S) * star (idem S) = (star (idem S) : 𝔸f E) := by sorry

lemma star_mul_star_inv (π : (𝔸f E)ˣ) : star (π : 𝔸f E) * star (↑π⁻¹ : 𝔸f E) = 1 := by sorry

lemma IsScalingAtM.apply_mul_star_eq_one (hκ : IsScalingAtM N β δ κ) (i : PairIndex X X'') :
    κ i * star (κ i) = 1 := by sorry

lemma IsScalingAtM.idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : idem P * δ = idem P := by sorry

lemma IsScalingAtM.star_idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : star (idem P) * δ = star (idem P) := by sorry

lemma star_mul_neighbourScale_mem (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) * neighbourScale P π ∈ Ô E := by sorry

lemma neighbourScale_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) :
    evalAt w (neighbourScale P π) = 0 := by sorry

end Relations

section Entries

omit [Fintype X] [Fintype X'] [Fintype X'']

omit [WeilData E] in

lemma star_one_add_neighbourScale_mul (hπ : IsSplitSquarefree P (N : E) π) :
    star (1 + neighbourScale P π) * (1 + neighbourScale P π) = 1 := by sorry

lemma normNegOne_mem : (normNegOne (E := E) : 𝔸f E) ∈ Ô E := by sorry

lemma neighbourAxis_mem (i : PairIndex X X'') : neighbourAxis X X'' P i ∈ Ô E := by sorry

lemma neighbourMatrix_apply [DecidableEq X] [DecidableEq X''] (i m : PairIndex X X'') :
    neighbourMatrix X X'' P π i m = (if i = m then 1 else 0) +
      neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) := by sorry

lemma neighbourMatrix_apply_of_notMem [DecidableEq X] [DecidableEq X'']
    {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) (i m : PairIndex X X'') :
    evalAt w (neighbourMatrix X X'' P π i m) = if i = m then 1 else 0 := by sorry

lemma neighbourCoeff_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P)
    (m : PairIndex X X'') : evalAt w (neighbourCoeff X X'' P π m) = 0 := by sorry

lemma mul_neighbourCoeff [Fact N.Prime] (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (m : PairIndex X X'') :
    δ * neighbourCoeff X X'' P π m = neighbourCoeff X X'' P π m := by sorry

lemma neighbourCoeff_sub_lastSource [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    neighbourCoeff X X'' P π m - (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastSource m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastSource = m then 1 else 0 := by sorry

lemma star_normNegOne_mul_neighbourCoeff_sub_lastTarget [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    star (normNegOne (E := E) : 𝔸f E) * neighbourCoeff X X'' P π m -
        (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastTarget m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastTarget = m then 1 else 0 := by sorry

lemma idem_conjClosure_mul_neighbourCoeff (hπ : IsSplitSquarefree P (N : E) π)
    (m : PairIndex X X'') :
    idem (P : Set (FinPlace E)).conjClosure * neighbourCoeff X X'' P π m =
      neighbourCoeff X X'' P π m := by sorry

lemma isNeighbourVector_col_neighbourMatrix [DecidableEq X] [DecidableEq X'']
    [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (m : PairIndex X X'') :
    IsNeighbourVector π δ (neighbourCoeff X X'' P π m) ((neighbourMatrix X X'' P π).col m) := by sorry

end Entries

lemma star_neighbourAxis_dotProduct (x : PairIndex X X'' → 𝔸f E) :
    star (neighbourAxis X X'' P) ⬝ᵥ x =
      x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget := by sorry

lemma star_neighbourAxis_dotProduct_self (hπ : IsSplitSquarefree P (N : E) π) :
    star (neighbourAxis X X'' P) ⬝ᵥ neighbourAxis X X'' P = 1 := by sorry

lemma neighbourMatrix_mulVec [DecidableEq X] [DecidableEq X'']
    (x : PairIndex X X'' → 𝔸f E) (i : PairIndex X X'') :
    (neighbourMatrix X X'' P π *ᵥ x) i = x i + neighbourScale P π *
      (x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget) *
        neighbourAxis X X'' P i := by sorry

variable (X X'') in

def neighbourUnitary [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (neighbourMatrix X X'' P π) <| by
    rw [mul_one]
    exact conjTranspose_mul_one_add_smul_vecMulVec (star_neighbourAxis_dotProduct_self hπ)
      (star_one_add_neighbourScale_mul hπ)

lemma coe_neighbourUnitary [DecidableEq X] [DecidableEq X''] (hπ : IsSplitSquarefree P (N : E) π) :
    (neighbourUnitary X X'' hπ : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E)) =
      neighbourMatrix X X'' P π := by sorry

omit [Fintype X] [Fintype X''] [WeilData E] in

lemma IsScalingAtM.idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : idem P * κ i = idem P := by sorry

omit [Fintype X] [Fintype X''] [WeilData E] in

lemma IsScalingAtM.star_idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : star (idem P) * κ i = star (idem P) := by sorry

variable [DecidableEq X] [DecidableEq X'']

lemma commute_neighbourMatrix_diagonal [Fact N.Prime] (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ) : Commute (neighbourMatrix X X'' P π) (diagonal κ) := by sorry

def scalingUnitary (hκ : IsScalingAtM N β δ κ) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (diagonal κ) <| by simp [mul_comm (star _), hκ.apply_mul_star_eq_one]

section Vanishing

omit [WeilData E]

def vanishingAbove (ι : Type) (P : Finset (FinPlace E)) : AddSubgroup (ι → 𝔸f E) :=
  ((idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • AddMonoidHom.id (ι → 𝔸f E)).ker

lemma mem_vanishingAbove {ι : Type} {x : ι → 𝔸f E} :
    x ∈ vanishingAbove ι P ↔ (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x = 0 := by sorry

lemma mulVec_mem_vanishingAbove {ι ι' : Type} {x : ι → 𝔸f E} [Fintype ι] (M : Matrix ι' ι (𝔸f E))
    (hx : x ∈ vanishingAbove ι P) : M *ᵥ x ∈ vanishingAbove ι' P := by sorry

lemma sub_idem_smul_mem_vanishingAbove {ι : Type} (x : ι → 𝔸f E) :
    x - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x ∈ vanishingAbove ι P := by sorry

end Vanishing

section Lattices

variable (X')

def kroneckerOne (ι : Type) [Fintype ι] [DecidableEq ι] : Gf E ι →* Gf E (ι × X') :=
  (U.kroneckerHom (S := (1 : Matrix X' X' (𝔸f E))) (one_mul 1) (by simp)).comp
    (MonoidHom.inr (U (1 : Matrix X' X' (𝔸f E))) (Gf E ι))

def latticeUnitary (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Gf E (PairIndex X X'' × X') :=
  kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ * scalingUnitary hκ)

def neighbourLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  (stdLattice E (PairIndex X X'' × X')).map
    (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸f E) (latticeUnitary X' hπ hκ))

def awayLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  neighbourLattice X' hπ hκ ⊓ vanishingAbove (PairIndex X X'' × X') P

abbrev AwayLatticeQuotient (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Type :=
  awayLattice X' hπ hκ ⧸ (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ)

end Lattices

omit [WeilData E] in

lemma coe_kroneckerOne {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) :
    (kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) =
      (g : Matrix ι ι (𝔸f E)) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by sorry

omit [WeilData E] in

lemma kroneckerOne_smul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) (x : ι × X' → 𝔸f E)
    (i : ι × X') :
    (kroneckerOne X' ι g • x) i = ((g : Matrix ι ι (𝔸f E)) *ᵥ fun l : ι ↦ x (l, i.2)) i.1 := by sorry

omit [WeilData E] in

lemma star_idem_mul_star_residueOverN [Fact N.Prime] (y : P → ZMod N) :
    star (idem P) * star (residueOverN y) = star (residueOverN y) := by sorry

omit [Fintype X'] [DecidableEq X'] in

lemma star_idem_mul_neighbour_add_translation (hπ : IsSplitSquarefree P (N : E) π)
    (x : PairIndex X X'' × X' → 𝔸f E) (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    star (idem P) * ((neighbourMatrix X X'' P π *ᵥ fun l : PairIndex X X'' ↦ x (l, i.2)) i.1 +
        neighbourTranslation X X'' y i) =
      star (idem P) * x i + neighbourAxis X X'' P i.1 *
        (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * x (lastSource, i.2) +
          (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2))) -
            star (idem P) * x (lastSource, i.2)) := by sorry

lemma exists_class_star_idem_mul_mem_iff [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (t : 𝔸f E) :
    ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN y)) ∈ Ô E ↔
      star (idem P) * t ∈ Ô E ∧ y₀ = y := by sorry

lemma exists_add_neighbourTranslation_mem_iff [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (x : PairIndex X X'' × X' → 𝔸f E) :
    ∃ y₀ : X' → P → ZMod N, ∀ y : X' → P → ZMod N,
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • x +
          neighbourTranslation X X'' y ∈ integralBox (PairIndex X X'' × X')
          (star ⁻¹' (P : Set (FinPlace E))) ↔
        x ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) ∧ y₀ = y := by sorry

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in

lemma star_idem_smul_neighbourTranslation [Fact N.Prime] (y : X' → P → ZMod N) :
    star (idem P : 𝔸f E) • neighbourTranslation X X'' y = neighbourTranslation X X'' y := by sorry

omit [WeilData E] in

lemma kroneckerOne_scalingUnitary_smul (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) (i : PairIndex X X'' × X') :
    (kroneckerOne X' (PairIndex X X'') (scalingUnitary hκ) • x) i = κ i.1 * x i := by sorry

lemma coe_latticeUnitary [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    (latticeUnitary X' hπ hκ : Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') (𝔸f E)) =
      (diagonal κ * neighbourMatrix X X'' P π) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by sorry

lemma latticeUnitary_smul (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) :
    latticeUnitary X' hπ hκ • x =
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) •
        fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by sorry

instance (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype (AwayLatticeQuotient X' hπ hκ) := by

  refine AddSubgroup.fintypeOfIndexNeZero fun h_zero ↦ ?_
  exact relIndex_map_stdLattice_ne_zero (latticeUnitary X' hπ hκ)
    (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left h_zero)

end Unitary

section AwayFromN

lemma latticeUnitary_smul_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    latticeUnitary X' hπ hκ • x = fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by sorry

lemma mem_neighbourLattice_iff_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    x ∈ neighbourLattice X' hπ hκ ↔ ∀ i : PairIndex X X'' × X', star (κ i.1) * x i ∈ Ô E := by sorry

lemma awayLattice_le_weightedTranslations {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (n : ℕ) :
    awayLattice X' hπ hκ ≤
      weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1 := by sorry

lemma card_awayLatticeQuotient_dvd {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype.card (AwayLatticeQuotient X' hπ hκ) ∣
      Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β}) := by sorry

end AwayFromN

lemma neighbourTranslation_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (y : X' → P → ZMod N) : neighbourTranslation X X'' y ∈ neighbourLattice X' hπ hκ := by sorry

lemma idem_mul_neighbour_add_translation_mem {π : (𝔸f E)ˣ} [DecidableEq X] [DecidableEq X'']
    [Fact N.Prime] (hπ : IsSplitSquarefree P (N : E) π)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : ∀ i : PairIndex X X'' × X', idem P * z i ∈ Ô E)
    (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    idem P * (kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • z +
      neighbourTranslation X X'' y) i ∈ Ô E := by sorry

lemma existsUnique_add_neighbourTranslation_mem {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ neighbourLattice X' hπ hκ) :
    ∃! y : X' → P → ZMod N, x + neighbourTranslation X X'' y ∈
      integralBox (PairIndex X X'' × X') (P : Set (FinPlace E)).conjClosure := by sorry

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X'] in

lemma idem_conjClosure_smul_neighbourTranslation {π : (𝔸f E)ˣ} [Fact N.Prime]
    (hπ : IsSplitSquarefree P (N : E) π) (y : X' → P → ZMod N) :
    (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • neighbourTranslation X X'' y =
      neighbourTranslation X X'' y := by sorry

def neighbourCosetRep {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}
    [DecidableEq X] [DecidableEq X'']
    {hπ : IsSplitSquarefree P (N : E) π} {hκ : IsScalingAtM N β δ κ}
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) : PairIndex X X'' × X' → 𝔸f E :=
  neighbourTranslation X X'' a.1 + a.2.out.val

lemma neighbourCosetRep_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) :
      neighbourCosetRep a ∈ neighbourLattice X' hπ hκ := by sorry

lemma existsUnique_sub_neighbourCosetRep_mem {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : z ∈ neighbourLattice X' hπ hκ) :
    ∃! a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
      z - neighbourCosetRep a ∈ stdLattice E (PairIndex X X'' × X') := by sorry

end

end New.Seesaw
