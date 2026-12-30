import New.UpperBound.Seesaw.AdmissibleEvaluation
import New.UpperBound.Seesaw.LevelIdeles
import New.UpperBound.Size.ShortColumns

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : Data P)

noncomputable def chosenRatio : 𝔸f D.E := star (↑D.chosenIdele⁻¹ : 𝔸f D.E) * D.chosenIdele

lemma chosenRatio_mul_star : D.chosenRatio * star D.chosenRatio = 1 := by sorry

lemma chosenRatio_apply_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    D.chosenRatio w = 1 := by sorry

lemma v_piM_eq_one_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) = 1 := by sorry

lemma v_star_piM_mul_chosenRatio (w : FinPlace D.E) :
    Valued.v ((star (algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) * D.chosenRatio) w) =
      Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) := by sorry

lemma flipScale_mul_divStar_ideleA :
    (flipScale D.E : 𝔸f D.E) * divStar D.ideleA =
      star (normNegOne (E := D.E) : 𝔸f D.E) * D.chosenRatio := by sorry

variable {X X'' : Type}

lemma isScalingAtM_of_eq_one_or_eq {κ : PairIndex X X'' → 𝔸f D.E}
    (hκ : ∀ b : PairIndex X X'', κ b = 1 ∨ κ b = D.chosenRatio)
    (hκ_inl : ∀ a : X ⊕ Unit, κ (.inl a) = 1) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio κ := by sorry

lemma isScalingAtM_one :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (1 : PairIndex X X'' → 𝔸f D.E) := by sorry

lemma isScalingAtM_lastScaling :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (lastScaling X X'' D.chosenRatio) := by sorry

lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar D.ideleA * D.latticeScale (2 * i + 2) := by sorry

lemma isAdmissibleEval_doubleLiftEvalY (i : ℕ) (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piNPlaces (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (D.doubleLiftEvalY i)
      (selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) := by sorry

end New.Data

namespace New.Seesaw

open Matrix Space Weil Valued

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

lemma mulVec_mem_translations (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal})
    (hx : x ∈ translations n q d) : (g : Matrix n n (𝔸f E)) *ᵥ x ∈ translations n q d := by sorry

omit [Fintype n] [DecidableEq n] in

lemma mem_translations_of_mem_stdLattice (hd : d ∈ Ô E) (hx : x ∈ stdLattice E n) :
    x ∈ translations n q d := by sorry

variable [WeilData E]

lemma isAdmissibleCombination_weil_of_mem_localLevel {s : n → ℤˣ} (V : Space E n s) {p : Prop}
    (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal}) (hd : d ∈ Ô E)
    (hx : x ∈ translations n q d) (hp : p → q = 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y V.vacElem) (translations n q d)
      q 1 p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by sorry

lemma exists_arrowProduct_eq_smul_finHeisenbergOp {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    (V : Space E ι ε) (V' : Space E ι' ε') (V'' : Space E ι'' ε'') {β : Ô E} {t₁ : ι' × ι → 𝔸f E}
    {t₂ : ι'' × ι' → 𝔸f E} (ht₁ : t₁ ∈ translations (ι' × ι) q (star (β : 𝔸f E)))
    (ht₂ : t₂ ∈ translations (ι'' × ι') q (star (β : 𝔸f E))) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) =
          ζ • (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem := by sorry

end New.Seesaw

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain

variable {P : Parameters} (D : Data P)

lemma piM_mul_normQ_mem_ideal (ϑ : D.TameChar) :
    D.piM * (ϑ.normQ : 𝓞 D.E) ∈ (D.twistModulus ϑ 1).ideal := by sorry

lemma isAdmissibleCombination_pointDatumY (ϑ : D.TameChar) (k : ℕ) (p : Prop) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) p 1
      (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by sorry

lemma isAdmissibleCombination_translatedPointDatumY (ϑ : D.TameChar) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by sorry

lemma absNorm_pow_mul_card_dvd_residueMatrixCount_pow {i : ℕ} (hi : i ≤ D.ϱ) :
    absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)) *
        Nat.card (PairIndex (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2)) × D.X (2 * i + 1) →
          Ô D.E ⧸ span {algebraMap (𝓞 D.E) (Ô D.E) D.piM}) ∣
      D.residueMatrixCount ^ 4 := by sorry

lemma isAdmissibleCombination_arrowProduct_translatedPointDatumY (ϑ : D.TameChar)
    {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun z : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) → 𝔸f D.E ↦
        ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2)))).finHeisenbergOp z
          (vacElem ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2))))))
      (weightedTranslations ϑ.normQ fun r : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) ↦
        selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM) r.1)
      ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 2) × D.Y (k + 1)))
      (ϑ.Q = ∅) 1
      (arrowProduct (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1))))
        (translatedPointDatumY ϑ y (k + 1) : 𝒮 ((D.spaceY (k + 1)).hom (D.spaceY (k + 2))))) := by sorry

lemma exists_isAdmissibleCombination_evaluatedDatum {i : ℕ} (hi : i ≤ D.ϱ) :
    ∃ C : ℂ, ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            C • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ (D.residueMatrixCount ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by sorry

lemma exists_isAdmissibleCombination_gluedVacuum :
    ∃ C : ℂ, ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination (fun t : D.Translations ↦ C • D.gluedVacuum t)
          (admissibleTranslations ϑ.normQ)
          ϑ.normQ (D.residueMatrixCount ^ (2 * D.m)) (ϑ.Q = ∅) 1
          (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) := by sorry

end New.Data
