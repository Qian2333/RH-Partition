import New.Congruences.GaloisRepresentations.AttachedRepresentations
import New.Congruences.LocalLoss.LocalLattices
import New.Congruences.Selmer.SelmerData

namespace New.Selmer

open NumberField Matrix Period Fintype IsDiscreteValuationRing LinearMap Finset DFunLike

lemma exists_dvd_ell_pow (ℓ : ℕ) [ThePrime ℓ] {O : CoeffRing ℓ} {a : ↑O} (ha : a ≠ 0) :
    ∃ M : ℕ, a ∣ ℓ ^ M := by sorry

lemma ne_top_of_normLength_le {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {k : ℕ∞} {b : ENNReal}
    (hk : O.normLength k ≤ b) (hb : b ≠ ⊤) : k ≠ ⊤ := by sorry

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {n : Type} [Fintype n]
  [DecidableEq n] {t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E n}
  {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}

lemma IsMainSummandLike.nonempty (hrow : IsMainSummandLike D t J R) : Nonempty n := by sorry

lemma IsMainSummandLike.trace_lattice_conjGal (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) (g : AbsGal D) :
    (u (conjGal g)).trace = cyclotomicInv ℓ D.E O g ^ (t - 1) * (u g⁻¹).trace := by sorry

lemma IsMainSummandLike.conjGal_inv_eq_smul_one (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u)
    (h_span_top : Submodule.span O (Set.range u) = ⊤) {g : AbsGal D} {y : ↑O} (hy : u g = y • 1) :
    u (conjGal g)⁻¹ = (cyclotomicInv ℓ D.E O g⁻¹ ^ (t - 1) * y) • 1 := by sorry

lemma IsMainSummandLike.isUnit_of_eq_smul_one (hrow : IsMainSummandLike D t J R) {g : AbsGal D}
    {y : ↑O} (hy : u g = y • 1) : IsUnit y := by sorry

lemma IsMainSummandLike.sum_countP_neg_le (hrow : IsMainSummandLike D t J R) :
    ∑ σ : D.E →+* ℂ, (J σ).countP (· < 0) ≤ Core.numInfPlaces D.E * card n := by sorry

lemma IsMainSummandLike.sum_finrank_crysCocyclesAt_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) :
    ∑ v : placesDividing D.E ℓ, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing D.E ℓ) + Core.numInfPlaces D.E) * card n := by sorry

lemma IsMainSummandLike.normLength_congruenceTerm_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u)
    (h_span_top : Submodule.span O (Set.range u) = ⊤) {g : AbsGal D} {l : Fin 2} {α : ↑O}
    (h_cyc : (cyclotomicChar Ω ℓ g : ℤ_[ℓ]) = D.levelPrime l ^ card n) (hg : u g = α • 1) :
    O.normLength (congruenceTerm ℓ u) ≤ card n * padicValNat ℓ D.chosenGroupOrder := by sorry

omit [PadicIso ℓ] in

lemma IsLatticeIn.normLength_addVal_det_sub_one (hu : IsLatticeIn R u) (g : AbsGal D) :
    O.normLength (addVal O (u g - 1).det) = ellVal ((R g).1 - 1).det := by sorry

lemma IsMainSummandLike.normLength_localTerm_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) {v : FinPlace D.E} (hv : v ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (localTerm u v) ≤ card n * padicValNat ℓ D.chosenGroupOrder := by sorry

lemma IsMainSummandLike.normLength_firstPrimeTerms_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) {w : FinPlace D.E} (hw_chosen : D.IsChosen w)
    (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (firstPrimeTerms ℓ u w.isPlaceOver_placeOver.tameGenerator) ≤
      2 * (card n * padicValNat ℓ D.chosenGroupOrder) := by sorry

lemma IsMainSummandLike.normLength_placeTerms_add_firstPrimeTerms_le
    (hrow : IsMainSummandLike D t J R) (hu : IsLatticeIn R u)
    {S : Finset (FinPlace D.E)} (hS : ↑S = placesDividing D.E ℓ ∪ placesAboveM D) {w : FinPlace D.E}
    (hw_chosen : D.IsChosen w) (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (placeTerms ℓ u S +
        firstPrimeTerms ℓ u w.isPlaceOver_placeOver.tameGenerator) ≤
      (4 * D.f + 2) * card n * padicValNat ℓ D.chosenGroupOrder := by sorry

lemma IsMainSummandLike.exists_mem_inertiaAbove_eq_smul_one_isUnit
    (hrow : IsMainSummandLike D t J R) (hu : IsLatticeIn R u) :
    ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ), ∃ ζ : ↑O,
      u γ = ζ • 1 ∧ IsUnit (ζ ^ 2 - 1) := by sorry

theorem IsMainSummandLike.eventually_exists_selmerDatum (hrow : IsMainSummandLike D t J R)
    {w : FinPlace D.E} (hw_chosen : D.IsChosen w) (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    ∀ᶠ O : CoeffRing ℓ in .atTop,
      ∃ T : SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O n,
        IsLatticeIn R T.ρ ∧
        ↑T.places = placesDividing D.E ℓ ∪ placesAboveM D ∧
        T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤ (4 * D.f + 3) * card n * padicValNat ℓ D.chosenGroupOrder := by sorry

end New.Selmer
