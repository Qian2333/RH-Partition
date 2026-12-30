import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.Congruences.LocalLoss.CrystallineCocycles

namespace New.Selmer

open Period Lift Polynomial GaloisRep Multiset minpoly Pi Filter Function

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
  {n : Type} [Fintype n] [DecidableEq n]

lemma isTameType_of_roots {N r : ℕ} {K : O[X] → Prop} {M : Multiset (PadicAlgCl ℓ)}
    (h_card : card M ≤ N) (h_root : ∀ y ∈ M, ∃ a ∈ Set.Icc 1 r, y ^ (ℓ ^ a - 1) = 1)
    (hK : ∀ Q : O[X], (∀ y ∈ M, Q.aeval y = 0) → K Q) :
    Lift.IsTameType ℓ r (N * r) K := by sorry

noncomputable abbrev localLattice {m : Type} [Fintype m] [DecidableEq m]
    (ρ : AbsGal D →* Matrix m m O) (v : placesDividing D.E ℓ) :
    Lift.GalLattice O (decompGroup (AbsGal D) (placeOver v.val)) :=
  matrixLattice (ρ.comp (decompGroup (AbsGal D) (placeOver v.val)).subtype)

lemma IsLatticeIn.exists_equivariant_embedding {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) :
    ∃ (F : (n → ↑O) →ₗ[ℤ_[ℓ]] (n → PadicAlgCl ℓ))
      (b : Module.Basis n (PadicAlgCl ℓ) (n → PadicAlgCl ℓ)),
      (∀ x : n → ↑O, F x = 0 → x = 0) ∧
      (∀ (a : ↑O) (x : n → ↑O), F (a • x) = O.val.val a • F x) ∧
      (∀ i : n, F (basisFun O n i) = b i) ∧
      ∀ (g : AbsGal D) (x : n → ↑O), F ((u g).mulVec x) = matrixRep R g (F x) := by sorry

lemma IsLatticeIn.isAdmissible_localLattice {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) {w : placesDividing D.E ℓ}
    {𝓕 : Filter (decompGroup (AbsGal D) (placeOver w.val))}
    (h_le : nearOne (decompGroup (AbsGal D) (placeOver w.val)) ≤ 𝓕)
    (h_adm : Period.IsAdmissible (decompRep R (placeOver w.val)) 𝓕) :
    Period.IsAdmissible (localLattice u w).ρ 𝓕 := by sorry

lemma IsLatticeIn.isKilledBy_localLattice {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) {w : placesDividing D.E ℓ}
    {s : decompGroup (AbsGal D) (placeOver w.val)} {m : ℕ} {Q : O[X]}
    (hs : IsWeilPair (OverGp.toGp s : Gp ℓ) m)
    (h_kills : IsKilledBy (decompRep R (placeOver w.val)) s m (Q.map O.val.val)) :
    IsKilledBy (localLattice u w).ρ s m Q := by sorry

variable [PadicIso ℓ]

lemma IsConjSelfDualOfLevel.eq_one_of_mem_inertiaAbove {τ : (D.E →+* ℂ) → Multiset ℤ} {t : ℕ}
    {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E n} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) :
    ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ S)ᶜ, R g = 1 := by sorry

noncomputable abbrev complexEmbeddingAt (w : placesDividing D.E ℓ) (g : Gp ℓ) : D.E →+* ℂ :=
  complexEmbeddingOf ((localChart ℓ D.E w).e.comp (algebraMap D.E Ω)) g

noncomputable def crystallinityFilter (w : placesDividing D.E ℓ) :
    Filter (decompGroup (AbsGal D) (placeOver w.val)) :=
  ⨅ _ : w.val ∈ placesAboveM D, ⊥

def KillsAboveM (𝓡 : GalRep ℓ D.E n → Prop) (w : placesDividing D.E ℓ)
    (s : decompGroup (AbsGal D) (placeOver w.val)) (Q : O[X]) : Prop :=
  w.val ∈ placesAboveM D ∧
    ∀ R : GalRep ℓ D.E n, 𝓡 R → IsKilledBy (decompRep R (placeOver w.val)) s 0 (Q.map O.val.val)

noncomputable def jumpSetAt (τ : (D.E →+* ℂ) → Multiset ℤ) (w : placesDividing D.E ℓ)
    (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
  (τ (complexEmbeddingAt w (surjInv coefficientEmbedding_surjective γ))).toFinset

lemma IsConjSelfDualOfLevel.hasJumps_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)}
    (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hu : IsLatticeIn R u)
    (w : placesDividing D.E ℓ) (g : Gp ℓ) :
    HasJumps (localLattice u w).ρ (coefficientEmbedding O g) (τ (complexEmbeddingAt w g)) := by sorry

lemma IsConjSelfDualOfLevel.inClass_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)}
    {𝓡 : GalRep ℓ D.E n → Prop} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) (w : placesDividing D.E ℓ) :
    InClass (crystallinityFilter w) (KillsAboveM 𝓡 w) (jumpSetAt τ w) (localLattice u w) := by sorry

lemma hasJumps_and_inClass_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O}
    {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)} (w : placesDividing D.E ℓ)
    {𝓡 : GalRep ℓ D.E n → Prop} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) :
    (∀ g : Gp ℓ, HasJumps (localLattice u w).ρ (coefficientEmbedding O g)
      (τ (complexEmbeddingAt w g))) ∧
      InClass (crystallinityFilter w) (KillsAboveM 𝓡 w) (jumpSetAt τ w) (localLattice u w) := by sorry

end New.Selmer
