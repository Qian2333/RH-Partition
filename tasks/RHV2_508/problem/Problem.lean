import Lib.GaloisRep.Main.DivisibleSelmerModules
import New.Congruences.Selmer.Mirror
import New.Congruences.Selmer.OneSystem

noncomputable section

namespace New.Selmer

open Module IsLocalRing LinearMap

open Fintype Polynomial Submodule in

lemma tilting {O m B : Type*} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] (evγ evφ : B →ₗ[O] m → O ⧸ I)
    (C : Submodule O B) :
    ∃ bad : List (ResidueField O),
      bad.length ≤ card m ∧
      ∀ a : O, residue O a ∉ bad →
        length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) := by sorry

section Levels

open Submodule Ideal

variable {O : Type} [CommRing O] [DVR O]

lemma exists_injective_quotSpan_onto_torsion {a b c : O} (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : b = a * c) : ∃ f : QuotSpan a →ₗ[O] QuotSpan b,
      Function.Injective f ∧ ∀ y : QuotSpan b, a • y = 0 → ∃ x : QuotSpan a, f x = y := by sorry

lemma isUnit_of_pow_smul_ne_zero {ϖ : O} (hϖ : Irreducible ϖ) {i : ℕ}
    {y : QuotSpan (ϖ ^ (i + 1))} (hy : ϖ ^ i • y ≠ 0) : IsUnit y := by sorry

end Levels

open Finset Function

lemma exists_length_selmerModule_pow_le {E O n : Type} [Field E] [EmbeddedNumberField E]
    [CommRing O] [DVR O] [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n O) {ϖ : O}
    (hϖ : Irreducible ϖ) (S : Set (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) (k : ℕ) :
    ∃ i ≤ k,
      length O (selmerModule ρ S K (QuotSpan (ϖ ^ k))) ≤
        length O (selmerModule ρ S K (QuotSpan (ϖ ^ i))) ∧
      (i ≠ 0 → ∃ z ∈ selmerModule ρ S K (QuotSpan (ϖ ^ i)),
        ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) := by sorry

lemma exists_unit_residue_notMem {O : Type} [CommRing O] [IsLocalRing O]
    {bad : Finset (ResidueField O)} (h_room : #bad + 1 < Nat.card (ResidueField O)) :
    ∃ s : Oˣ, residue O s ∉ bad := by sorry

lemma sum_lt_sum_of_ne_top {α : Type} {s : Finset α} {f g : α → ℕ∞} (h_le : ∀ a ∈ s, f a ≤ g a)
    (h_fin : ∀ a ∈ s, g a ≠ ⊤) {b : α} (hb : b ∈ s) (h_lt : f b < g b) :
    ∑ a ∈ s, f a < ∑ a ∈ s, g a := by sorry

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

lemma exists_isTiedPrimes_singleton {O ι : Type} [CommRing O] {W : Set Gal(Ω/E)}
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (hW : W ∈ nhds g₀)
    (V : ι → Gal(Ω/E) → Prop) (N : ℕ) :
    ∃ (P₀ : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsTiedPrimes ℓ S₀ V W N P₀ {P₀} fun _ : FinPlace E ↦ (l, (0 : ι → O)) := by sorry

variable {O ι : Type} [CommRing O] [PadicIntegerRing O ℓ]

namespace SelmerDatum

variable {M N : ℕ} {a : O} {n : Type} [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

lemma finite_tiedSelmer (ha : a ∣ ℓ ^ M) (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) :
    Finite (T.tiedSelmer R J x i a) := by sorry

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i j : ι}

open scoped Classical in

lemma selmerModule_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (R : Finset (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    selmerModule T.ρ (unionWithConj T.places J) K (QuotSpan a) ⊓
        ker (pi fun v : ↥(J \ R) ↦ evalConjPair (x v).1.tameGenerator) ≤
      selmerModule T.ρ (unionWithConj T.places R) K (QuotSpan a) := by sorry

lemma tiedSelmer_le_of_slope_eq_zero (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (h_slope : ∀ v ∈ J, (x v).2 i = 0) :
    T.tiedSelmer J J x i a ≤ selmerModule T.ρ T.places T.classRelations (QuotSpan a) := by sorry

open scoped Classical in

lemma tiedSelmer_insert_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E}
    {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    T.tiedSelmer (insert P J) J x j a ⊓ ker (evalConjPair l.tameGenerator) ≤
      T.tiedSelmer J J x j a := by sorry

open scoped Classical in

lemma tiedSelmer_update_le {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hP : P ∉ J) (s : ι → O) :
    T.tiedSelmer (insert P J) (insert P J) (update x P (l, s)) j a ≤
      T.tiedSelmer (insert P J) J x j a ⊓
        ker (evalConjPair l.tameGenerator - s j • evalConjPair l.frob) := by sorry

open scoped Classical in

lemma exists_length_tiedSelmer_insert_le [DecidableEq ι] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    ∃ bad : Finset (ResidueField O), #bad ≤ 2 * Fintype.card n ∧
      ∀ u : Oˣ, residue O u ∉ bad →
        length O (T.tiedSelmer (insert P J) (insert P J) (update x P (l, Pi.single i ↑u⁻¹)) i a) ≤
          length O ↥(T.tiedSelmer J J x i a ⊓ T.frobInTameImage J x i a P l) := by sorry

lemma length_tiedSelmer_le_of_isUnit (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (h_unit : ∃ z ∈ T.tiedSelmer J J x i a, ∃ (g : Gal(Ω/E)) (k : n), IsUnit (z g k))
    (h_le_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      T.tiedSelmer J J x i a ≤ T.frobInTameImage J x i a P l) :
    length O (T.tiedSelmer J J x i a) ≤ T.globalTerm + T.placesTerm := by sorry

lemma length_tiedSelmer_pow_le {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1)
    (hN : M < N) (he : ϖ ^ e ∣ ℓ ^ M)
    (h_le_frobInTameImage : ∀ k ∈ Icc 1 e, ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
        T.tiedSelmer J J x i (ϖ ^ k) ≤ T.frobInTameImage J x i (ϖ ^ k) P l) :
    length O (T.tiedSelmer J J x i (ϖ ^ e)) ≤ T.globalTerm + T.placesTerm := by sorry

end SelmerDatum

variable {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (n i))

def totalTiedLength [Fintype ι] (ϖ : O) (i₀ : ℕ) (J : Finset (FinPlace E)) {N : ℕ}
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : ℕ∞ :=
  ∑ p ∈ univ ×ˢ Icc 1 i₀, length O ((T p.1).tiedSelmer J J x p.1 (ϖ ^ p.2))

section Steps

variable {M N : ℕ} {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E}
  {J : Finset (FinPlace E)} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in

lemma exists_slope_totalTiedLength_lt [Fintype ι] [DecidableEq ι] {ϖ : O} {e k : ℕ} {i : ι}
    (h_room : 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (he : ϖ ^ e ∣ ℓ ^ M) (hk : k ∈ Icc 1 e)
    (h_fail : ¬(T i).tiedSelmer J J x i (ϖ ^ k) ≤ (T i).frobInTameImage J x i (ϖ ^ k) P l) :
    ∃ s : Oˣ, totalTiedLength T ϖ e (insert P J) (update x P (l, Pi.single i ↑s)) <
      totalTiedLength T ϖ e J x := by sorry

lemma exists_isTiedPrimes_length_tiedSelmer_le [Fintype ι] {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (h_room : ∀ i : ι, 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hV : ∀ (i : ι) (g : Gal(Ω/E)), V i g ↔ reduceModPow ℓ M (T i).ρ g = 1) (hN : M < N)
    (he : ϖ ^ e ∣ ℓ ^ M) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    ∃ (J' : Finset (FinPlace E)) (x' : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ V W N P₀ J' x' ∧
      (#J' : ℕ∞) ≤ #J + totalTiedLength T ϖ e J x ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J' J' x' i (ϖ ^ e)) ≤ (T i).globalTerm + (T i).placesTerm := by sorry

end Steps

lemma exists_totalTiedLength_le [Fintype ι] (V : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) {ϖ : O}
    {e M : ℕ} (he : ϖ ^ e ∣ ℓ ^ M) :
    ∃ b : ℕ, ∀ {N : ℕ} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
      {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)},
      IsTiedPrimes ℓ S₀ V W N P₀ J x → (∀ v ∈ J, (x v).2 = 0) → totalTiedLength T ϖ e J x ≤ b := by sorry

open IsDiscreteValuationRing in

theorem exists_isTiedPrimes_card_le_and_length_le [Finite ι]
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (M : ℕ)
    (h_room : ∀ i : ι,
      2 * Fintype.card (n i) * addVal O (ℓ ^ M) + 1 < Nat.card (ResidueField O))
    {W : Set Gal(Ω/E)} (hW : W ∈ nhds g₀) :
    ∃ s : ℕ, ∀ N > M, ∃ (P₀ : FinPlace E) (J : Finset (FinPlace E))
      (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ (fun (i : ι) (g : Gal(Ω/E)) ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J x ∧
      #J ≤ s ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J J x i (ℓ ^ M)) ≤ (T i).globalTerm + (T i).placesTerm := by sorry

end New.Selmer

end
