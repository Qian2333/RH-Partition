import New.Congruences.Selmer.ClassSums
import New.Congruences.Selmer.StickelbergerSystems

open New Finset WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary
open scoped NumberField

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

omit [PadicIso ℓ] in

lemma not_isChosen_of_notMem_badPlaces {v : FinPlace D.E} (hv : v ∉ badPlaces D ℓ) :
    (ℓ : 𝓞 D.E) ∉ v.asIdeal ∧ ¬D.IsChosen v ∧ ¬D.IsChosen (star v) := by sorry

noncomputable def _root_.New.Data.CriticalPair.stickelbergerChar (p : D.CriticalPair) (δ : ℤˣ) :
    AbsGal D →* (PadicAlgCl ℓ)ˣ :=
  ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).avatar

omit [PadicIso ℓ] in

lemma charUnramifiedAt_zpow_neg_of_notMem_badPlaces (p : D.CriticalPair) (δ : ℤˣ) {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) :
    CharUnramifiedAt ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character v := by sorry

lemma stickelbergerChar_eq_one_of_mem_inertiaAbove (p : D.CriticalPair) (δ : ℤˣ) {g : AbsGal D}
    (hg : g ∈ inertiaAbove (badPlaces D ℓ : Set (FinPlace D.E))ᶜ) :
    p.stickelbergerChar (ℓ := ℓ) δ g = 1 := by sorry

lemma stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ≠ 1 ∧
      p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ^ (w.q - 1) = 1 := by sorry

lemma stickelbergerChar_mul_invAvatar_frob (p : D.CriticalPair) (δ : ℤˣ) (τ : D.TameChar)
    {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) (hvQ : v ∉ τ.Q) (hv'Q : star v ∉ τ.Q) {A : ClosurePlace}
    (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    (p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ =
      ιℓ ((p.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v) ^ δ.1 := by sorry

lemma exists_finPart_baseChange_eq (x : unitary (𝔸 D.E)) :
    ∃ y : (𝔸f D.E)ˣ,
      ∀ τ : D.TameChar, τ.toAutChar.1 x = (τ.toAutChar.baseChange.finPart y).1 := by sorry

omit [PadicIso ℓ] in

noncomputable abbrev _root_.New.Data.TameChar.zpowOfAuxiliary (τ : D.TameChar) (δ : ℤˣ)
    {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1) : D.TameChar :=
  tameCharOfAuxiliary I hI (⟨(τ.toAutChar, τ.tamePart), τ.hasWeight, hτ⟩ ^ δ.1)

lemma exists_groupRingEval_eq_of_isIntegralMeasure {F : D.TameChar → ℂ}
    (hF : ∀ τ : D.TameChar, τ.IsIntegralMeasure F) (δ : ℤˣ) :
    ∃ Θ : ∀ I : Finset (FinPlace D.E), MonoidAlgebra (intQpBar ℓ) (U1ClassGroup I),
      groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Θ ∅) = ιℓ (F .one) ∧
      ∀ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) (τ : D.TameChar)
        (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1),
        IsFromU1 (placesDividing D.E ℓ) I τ.invAvatar →
          groupRingEval τ.invAvatar (Θ I) = ιℓ (F (τ.zpowOfAuxiliary δ hI hτ)) := by sorry

lemma ellVal_stickelbergerChar_tameGenerator_sub_one_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ellVal (p.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 : PadicAlgCl ℓ) ≤
      ellVal (w.q - 1 : PadicAlgCl ℓ) := by sorry

open scoped Classical in

lemma apply_insert_eq_mul_eulerFactor {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ}
    {F : D.TameChar → ℂ} (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (τ : D.TameChar) {v : FinPlace D.E}
    (hv : v ∉ τ.Q) (hQ : IsAuxiliary (badPlaces D ℓ) τ.Q)
    (hQ_insert : IsAuxiliary (badPlaces D ℓ) (insert v τ.Q))
    (hτ : ∀ u : FinPlace D.E, u ∉ insert v τ.Q → τ.tamePart u = 1)
    {A : ClosurePlace} (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    ιℓ (F (τ.zpowOfAuxiliary δ hQ_insert hτ)) =
      ιℓ (F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one)) *
        eulerFactor (K.toList.map Nat.cast)
          ((p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ) v.q := by sorry

lemma norm_apply_twist {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ} {F : D.TameChar → ℂ}
    (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (ξ : D.Twist)
    (hξ : IsAuxiliary (badPlaces D ℓ) ξ.Q) :
    ‖ιℓ (F (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one))‖ =
      ‖ιℓ (F .one)‖ * ‖ιℓ (p.ratio ξ δ)‖ ^ (m + 1) := by sorry

theorem exists_stickelbergerSystem_β_le_and_norm_eq {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl ℓ) ∧
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)‖ *
            ‖ιℓ (p.ratio ξ δ)‖ ^ (if p.z = 1 then 2 else 1) := by sorry

omit [PadicIso ℓ] in

lemma ellVal_le_of_norm_eq_mul_pow {x x₀ r : PadicAlgCl ℓ} {i : ℕ} {c : ENNReal} (hi : i ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₀_int : ‖x₀‖ ≤ 1) (hx : ‖x‖ = ‖x₀‖ * ‖r‖ ^ i)
    (h_le : ellVal x ≤ ellVal x₀ + c) : ellVal r ≤ c := by sorry

lemma exists_stickelbergerSystem_ellVal_ratio_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (p.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) + c := by sorry

end New.Selmer
