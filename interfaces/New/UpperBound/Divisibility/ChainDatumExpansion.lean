import New.UpperBound.Divisibility.ChainValuation

namespace New.Data

open TensorProduct Seesaw Space TensorChain

variable {P : Parameters} (D : Data P)

variable {D} in

lemma TameChar.normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑ϑ.normQ ∉ w.asIdeal := by sorry

lemma vacuumProjFinPart_translateDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (j : ℕ) :
    vacuumProjFinPart (D.homX j) D.piNPlaces (D.translateDatum t j) = D.translateDatum t j := by sorry

lemma eq_zero_of_poleColumn_mem_integralBox {j : ℕ} {y : D.X (j + 1) → D.piNPlaces → ZMod D.N}
    (hy : poleColumn (D.InitIndex j) y ∈
      integralBox (D.X (j + 1) × D.X j) (D.piNPlaces : Set (FinPlace D.E)).conjClosure) :
    y = 0 := by sorry

lemma vacuumProjFinPart_gluedDoubleLiftDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (i : ℕ) :
    map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)
        (D.gluedDoubleLiftDatum (D.translateDatum t) i) =
      D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1) := by sorry

lemma heisenbergFinPart_translateDatum_of_disjoint {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (j : ℕ) (z : D.X (j + 1) × D.X j → 𝔸f D.E)
    (hz : ∀ (k : D.X (j + 1) × D.X j) (w : FinPlace D.E),
      w ∉ D.piNPlaces → star w ∉ D.piNPlaces → z k w = 0) :
    (D.homX j).heisenbergFinPart z (D.translateDatum t j) =
      (D.homX j).heisenbergFinPart (z + t j) (D.translateDatum 0 j) := by sorry

open scoped Classical in

lemma gluedDoubleLiftDatum_translateDatum {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (i : ℕ) :
    D.gluedDoubleLiftDatum (D.translateDatum t) i = ∑ y : D.X (2 * i + 1) → D.piNPlaces → ZMod D.N,
      (D.homX (2 * i)).heisenbergFinPart (poleColumn (D.InitIndex (2 * i)) y + t (2 * i))
          (D.translateDatum 0 (2 * i)) ⊗ₜ
        (D.homX (2 * i + 1)).heisenbergFinPart
          (poleRow (D.InitIndex (2 * i + 1 + 1)) y + t (2 * i + 1))
          (D.translateDatum 0 (2 * i + 1)) := by sorry

abbrev GluingClasses : Type :=
  ∀ i : Fin (D.ϱ + 1), D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N

variable {D} in

noncomputable def gluingTuple (y : D.GluingClasses) : D.Translations :=
  ∑ i : Fin (D.ϱ + 1), (Pi.single (2 * (i : ℕ)) (poleColumn (D.InitIndex (2 * i)) (y i)) +
    Pi.single (2 * (i : ℕ) + 1) (poleRow (D.InitIndex (2 * i + 1 + 1)) (y i)))

variable {D} in
lemma gluingTuple_two_mul (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i) = poleColumn (D.InitIndex (2 * i)) (y i) := by sorry

variable {D} in
lemma gluingTuple_two_mul_add_one (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i + 1) = poleRow (D.InitIndex (2 * i + 1 + 1)) (y i) := by sorry

variable {D} in

lemma gluingTuple_mem_supportedTranslations (y : D.GluingClasses) :
    gluingTuple y ∈ D.supportedTranslations D.N := by sorry

open scoped Classical in

lemma card_gluingClasses_le : Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) := by sorry

noncomputable def ungluedVacuum (t : D.Translations) : D.ChainTensor :=
  pure (fun i : ℕ ↦ D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1)) (D.ϱ + 1)

variable {D} in

lemma plainTensor_eq_sum_ungluedVacuum (Ψ : D.Translations →₀ ℂ) :
    plainTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.ungluedVacuum x := by sorry

open scoped Classical in

lemma gluedVacuum_eq_sum_translates {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0) :
    D.gluedVacuum t = ∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y) := by sorry

variable {D} in

lemma add_mem_admissibleTranslations_mul_N {q : ℕ} {t z : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (hz : z ∈ D.supportedTranslations D.N) :
    t + z ∈ D.admissibleTranslations (q * D.N) := by sorry

open scoped Classical in
variable {D} in

lemma isAdmissibleCombination_sum_ungluedVacuum {q : ℕ} {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (boundRequired : Prop) :
    IsAdmissibleCombination D.ungluedVacuum (D.admissibleTranslations (q * D.N)) q 1 boundRequired
      (D.N ^ (D.f * D.m * D.n D.m))
      (∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y)) := by sorry

variable {D}

lemma isJointlyInvariant_of_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (h_plain : (plainTensor Ψ).IsInvariant ϑ) :
    IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) D.translateDatum := by sorry

lemma TameChar.M_mul_normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑(D.M * ϑ.normQ) ∉ w.asIdeal := by sorry

open scoped Classical in

lemma IsChainDatum.gluedTensor_eq_sum_translates {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    (gluedTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦
      c • ∑ y : D.GluingClasses, D.ungluedVacuum (x + gluingTuple y)) ∧
    Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) ∧
    ∀ y : D.GluingClasses, gluingTuple y ∈ D.supportedTranslations D.N := by sorry

lemma IsChainDatum.exists_isWeakChainDatum_compositeLift_eq {ϑ : D.Twist}
    {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ) :
    ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ := by sorry

lemma IsChainDatum.isInvariant_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) : (plainTensor Ψ).IsInvariant ϑ := by sorry

lemma IsChainDatum.isWeakChainDatum {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    IsWeakChainDatum ϑ Ψ := by sorry

end New.Data
