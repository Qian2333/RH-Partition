import Lib.GaloisRep.Main.AttachedRepresentations
import Lib.GaloisRep.Main.SeedRepresentation
import Lib.GaloisRep.WeightCongruence

section OddRank

open Matrix Polynomial Filter Finset Metric Nat New.Gf

structure New.GaloisRep.IsPlaceApart {ℓ : ℕ} {E : Type} (D : ℕ) [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield D E]
    (z y u x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ) : Prop where

  placeOfEmb_eq : placeOfEmb (θ.comp (algebraMap E Ω)) = x

  inducesPlacePair : InducesPlacePair (l := ℓ) x
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))

  not_inducesPlacePair : ¬InducesPlacePair (l := ℓ) u
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))

  isSplitPrimeToDisc : IsSplitPrimeToDisc (x.below (QuadField D))

  below_eq : x.below (QuadField D) = z.below (QuadField D)

  ne_left : x ≠ y

  star_ne_left : star x ≠ y

  ne_right : x ≠ u

  star_ne_right : star x ≠ u

lemma New.GaloisRep.exists_place_apart {ℓ : ℕ} {E : Type} {D : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E] [HasQuadSubfield D E]
    {z : FinPlace E} (hz : ↑ℓ ∈ z.asIdeal) (z_split : IsSplitPrimeToDisc (z.below (QuadField D)))
    (y u : FinPlace E) :
    ∃ (x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ), IsPlaceApart D z y u x θ := by sorry

lemma New.HasHeckePolyAt.coeff_pred_mem {ℓ : ℕ} {E : Type} {a : ℕ} {M : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] {f : Gf E (Fin a) → M → ℂ} {w : FinPlace E} {hw : star w ≠ w}
    {Q : ℂ[X]} (h_hecke : HasHeckePolyAt f w hw Q) {L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
    (hL : ∀ (g : Gf E (Fin a)) (i : M), ιℓ (f g i) ∈ L) {g₀ : Gf E (Fin a)} {i₀ : M}
    (hf₀ : f g₀ i₀ ≠ 0) :
    ιℓ (Q.coeff (a - 1)) ∈ L := by sorry

lemma New.GaloisRep.exists_attached_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ)
    {L : Set (PadicAlgCl ℓ)} (hL : IsComplete L) (d : FrobeniusDatum E → ℕ → N)
    {P : FinPlace E → ℂ[X]}
    (hd : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (P p.place).IsMonicOfDegree a ∧
      -ιℓ ((P p.place).coeff (a - 1)) ∈ L ∧
      ∀ j : ℕ,
        (d p j).val =
          (-ιℓ ((P p.place).coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦
            -ιℓ ((Q i p.place).coeff j))) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by sorry

lemma New.padicModel_one_ne_zero {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [CMType E] {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) :
    padicModel (l := ℓ) κ κ 1 f ≠ 0 := by sorry

lemma New.HasNoSmallRelations.const_add_mul {n : ℕ} {e : Fin n → ℤ} (he : HasNoSmallRelations e)
    (c : ℤ) {ε : ℤ} (hε : ε ≠ 0) :
    HasNoSmallRelations fun i : Fin n ↦ c + ε * e i := by sorry

lemma New.HasNoSmallRelations.exists_mem_jumps {E : Type} {a : ℕ} [Field E] [CMType E]
    {κ : Weight E} {σ : E →+* ℂ}
    (h_free : HasNoSmallRelations fun j : Fin a ↦
      -∑ h ∈ Finset.Ioo ↑j a, (κ.1 (NumberField.InfinitePlace.mk σ) h + 1)) :
    ∃ e : Fin a → ℤ, HasNoSmallRelations e ∧ ∀ i : Fin a, e i ∈ jumps κ a σ := by sorry

lemma New.GaloisRep.exists_isLevel_of_localCongruence_hom {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (V : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ),
      IsLevel K ∧
      χ =ᶠ[nhds 1] 1 ∧
      (∀ k ∈ stdLevel E (Fin a), atPlace v k = 1 → (k ∈ K ↔ k ∈ V)) ∧
      (∀ k : K, atPlace v k.val = 1 → χ k = 1) ∧
      ∀ j : localCongruence (Fin a) v 0, ∃ k : K,
        k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j := by sorry

lemma New.GaloisRep.isCompatibleAt_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) {u : FinPlace E}
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_sph : ∀ i : (η : Set.Ioi 0) × Fin (s η),
      IsSphericalAbove (r i) Eq (jumps κ a) u ((Q i).map ιℓ))
    (Q_deg : star u ≠ u → ∀ i : (η : Set.Ioi 0) × Fin (s η), (Q i).natDegree = a)
    (coeff_mem : ∀ (hu : star u ≠ u) (X : ℂ[X]), HasHeckePolyAt f u hu X → ∀ j : ℕ,
      ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧
        (c * ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ c * ιℓ ((Q i).coeff j)) ∈ N)
    {ρ : GalRep ℓ E (Fin a)} (ρ_cont : Continuous ρ) (ρ_nondeg : IsTraceNondeg ρ)
    (trace_mem : ∀ g : Gal(Ω/E),
      ((ρ g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N)
    {A : ClosurePlace} (hA : IsPlaceOver A u) :
    IsCompatibleAt f a u ρ A := by sorry

private lemma New.GaloisRep.exists_inf_trivialOn_le_offPartComap {E : Type} {a : ℕ} [Field E]
    [CMType E] {x : FinPlace E} (x_split : x.IsSplit) (H : OpenSubgroup (Gf E (Fin a))) :
    ∃ S : Finset (FinPlace E),
      x ∉ S ∧
      star x ∉ S ∧
      (∀ w : FinPlace E, x ≠ w → star x ≠ w → maxCompactAt (Fin a) w ≤ H.1 → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E (Fin a) ⊓ trivialOn (Fin a) S ≤ (offPartComap x_split H).1 := by sorry

private structure New.GaloisRep.IsTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (ϑ : localCongruence (Fin a) v 0 →* ℂ) (x : FinPlace E)
    (H : Subgroup (Gf E (Fin a))) (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ)
    (U : Finset (FinPlace E)) : Prop where

  isLevel : IsLevel K

  eventuallyEq_one : χ =ᶠ[nhds 1] 1

  exists_eq_ofSplitPlace (j : localCongruence (Fin a) v 0) :
    ∃ k : K, k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j

  mem_of_atPlace_eq_one (k : K) (k_v : atPlace v k.val = 1) (k_x : atPlace x k.val = 1) :
    k.val ∈ H ∧ χ k = 1

  exists_mem_of_trivialOn (k : Gf E (Fin a)) (hk : k ∈ stdLevel E (Fin a) ⊓ trivialOn (Fin a) U) :
    ∃ k_mem : k ∈ K, χ ⟨k, k_mem⟩ = 1

  mem : v ∈ U

  notMem : x ∉ U

  star_notMem : star x ∉ U

  notMem_of_maxCompactAt_le (w : FinPlace E) (v_ne : v ≠ w) (star_v_ne : star v ≠ w)
    (x_ne : x ≠ w) (star_x_ne : star x ≠ w) (le_H : maxCompactAt (Fin a) w ≤ H) :
    w ∉ U ∧ star w ∉ U

private lemma New.GaloisRep.exists_isTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v x : FinPlace E} (v_split : v.IsSplit) (x_split : x.IsSplit) (x_ne : x ≠ v)
    (star_x_ne : star x ≠ v) (H : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ) (U : Finset (FinPlace E)),
      IsTypeLevel v_split ϑ x H.1 K χ U := by sorry

private lemma New.GaloisRep.IsTypeLevel.levelSpace_le_span {E : Type} {a : ℕ} [Field E]
    [CMType E] {v x : FinPlace E} {v_split : v.IsSplit} {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    {H K : Subgroup (Gf E (Fin a))} {χ : K →* ℂ} {U : Finset (FinPlace E)}
    (hK : IsTypeLevel v_split ϑ x H K χ U) (μ : Weight E) :
    levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ ≤
      Submodule.span ℂ {g ∈ levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ |
        ∃ Q : FinPlace E → ℂ[X], IsSphericalOff U g.val Q} := by sorry

private lemma New.GaloisRep.exists_rep_of_free_weight {ℓ : ℕ} {E : Type} {a D : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E]
    [HasQuadSubfield D E] (ha : Odd a) {z u v x : FinPlace E} {θ θ' : Ω →+* PadicAlgCl ℓ}
    (hv : IsPlaceApart D z u u v θ') (hx : IsPlaceApart D z v u x θ)
    (u_split : IsSplitPrimeToDisc (u.below (QuadField D))) (huz : ↑ℓ ∈ u.asIdeal → u = z)
    {κ μ : Weight E}
    (μ_eq : ∀ τ : NumberField.InfinitePlace E,
      InducesPlacePair (l := ℓ) u τ → μ.1 τ = κ.1 τ ∧ μ.2 τ = κ.2 τ)
    (μ_free : ∀ τ : NumberField.InfinitePlace E, ¬InducesPlacePair (l := ℓ) u τ →
      HasNoSmallRelations fun j : Fin a ↦ -∑ h ∈ Finset.Ioo ↑j a, (μ.1 τ h + 1))
    {v_split : v.IsSplit} {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_type : Variety.IsCuspidalType (localCongruence (Fin a) v 0) ϑ)
    {H K : Subgroup (Gf E (Fin a))} {χ : K →* ℂ} {U : Finset (FinPlace E)}
    (hK : IsTypeLevel v_split ϑ x H K χ U) {g : (stdSpace E (Fin a)).forms μ}
    (hg : g ∈ levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ) {Q : FinPlace E → ℂ[X]}
    (hQ : IsSphericalOff U g.val Q) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      (∀ᶠ p : FrobeniusDatum E in mostFrobenii E, (r p.frob).val.charpoly = (Q p.place).map ιℓ) ∧
      (u ∉ U ∧ star u ∉ U → IsSphericalAbove r Eq (jumps κ a) u ((Q u).map ιℓ)) := by sorry

private lemma New.GaloisRep.exists_attached_of_coeff_mem {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a]
    {s : Set.Ioi (0 : ℝ) → ℕ} {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {P : FinPlace E → ℂ[X]} (h_eig : IsEigenform f P)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ) {U : Finset (FinPlace E)}
    (coeff_mem : ∀ (w : FinPlace E) (hw : star w ≠ w) (X : ℂ[X]) (j : ℕ),
      w ∉ U → star w ∉ U → ↑ℓ ∉ w.asIdeal → HasHeckePolyAt f w hw X →
      (-ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ -ιℓ ((Q i w).coeff j)) ∈ N) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by sorry

seal Finset.univ in

lemma New.GaloisRep.sphericalCompat_of_split {ℓ : ℕ} {E : Type} {a D : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E] (ha : Odd a)
    [HasQuadSubfield D E] {u : FinPlace E}
    (hsp : ∀ v : FinPlace E,
      ↑ℓ ∈ v.asIdeal ∨ v = u → IsSplitPrimeToDisc (v.below (QuadField D))) :
    SphericalCompat (ℓ := ℓ) E (Fin a) a u := by sorry

end OddRank
