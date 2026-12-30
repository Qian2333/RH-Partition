import Lib.ClassField.Local.InvariantMap
import Lib.General.Algebra.CartanMap

namespace New

open DiscreteUnits Cohomology DFunLike DiscreteModule QZChar NeZero QZ Ideal AddSubgroup
  IsLocalGalois Nat Function

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [J : IsLocalGalois Γ k A]
  {l r : ℕ} [Fact l.Prime] {R S : Type} [CommRing R] [CommRing S]
  {M : DiscreteModule R Γ} {N : DiscreteModule S Γ}

lemma Cohomology.char_eq_zero_of_cyclicClass_eq_zero {χ : QZChar Γ}
    (h : ∀ w : Additive kˣ, cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω w) = 0) (g : Γ) :
    χ.val g = 0 := by sorry

lemma DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le {U : OpenSubgroup Γ}
    {X : AddSubgroup ↥(Z1 M.ρ)} {X' : AddSubgroup ↥(Z1 (M.restrictTo U).ρ)}
    {Y : AddSubgroup ↥(Z1 N.ρ)} {Y' : AddSubgroup ↥(Z1 (N.restrictTo U).ρ)} {i : ℤ}
    (hX : M.HoldsCorestrictions U X' X) (hY : N.HoldsCorestrictions U Y' Y)
    (h_inv : ∀ m : M, i • U.index • m = m)
    {b : (M.restrictTo (U : Subgroup Γ)).V →+ (N.restrictTo (U : Subgroup Γ)).V →+
      (unitsModule (U : Subgroup Γ)).V}
    (h_equivariant : ∀ (g : Γ) (x : M.V) (y : N.V),
      (b ((M.ρ g) x)) ((N.ρ g) y) = ((unitsModule Γ).ρ g) ((b x) y))
    (h_ann :
      pairingAnnihilator
        (cupProduct (unitsModule U.toSubgroup) (M.restrictTo U.toSubgroup)
          (N.restrictTo U.toSubgroup) b fun g : (U : Subgroup Γ) ↦ h_equivariant g).flip
        Y' ≤ X') :
    pairingAnnihilator (cupProduct (unitsModule Γ) M N b h_equivariant).flip Y ≤ X := by sorry

lemma card_dual_cocycles_le_of_trivial [Finite M] {d : ℕ}
    (hd : Nat.card (valRingBelow k A ⧸ span {(l : valRingBelow k A)}) = l ^ d)
    (h_kill : ∀ m : M, l • m = 0) (h_triv : M.TrivialOn ⊤) :
    Nat.card (Z1 M.cartierDual.ρ) ≤ Nat.card M ^ (2 + d) := by sorry

lemma eq_zero_of_evalCup_eq_zero_of_trivialOn [Finite M] (h_kill : ∀ m : M, l • m = 0)
    (h_triv : M.TrivialOn ⊤) {y : Z1 M.ρ} (hy : ∀ x : Z1 M.cartierDual.ρ, M.evalCup x y = 0) :
    y = 0 := by sorry

lemma card_mul_card_le_of_le_pairingAnnihilator [Finite M] {d : ℕ} (Q : Subgroup Γ)
    (hd : Nat.card (valRingBelow k A ⧸ span {(l : valRingBelow k A)}) = l ^ d)
    (hM : FiniteKilledFixedInj (l ^ r) Q 1 0 M) (h_pow : ∀ g : Γ, ∃ i : ℕ, g ^ l ^ i ∈ Q)
    (X : AddSubgroup ↥(Z1 M.cartierDual.ρ)) (W : AddSubgroup ↥(Z1 M.ρ))
    (h_orth : X ≤ pairingAnnihilator M.evalCup.flip W) :
    Nat.card X * Nat.card W ≤ Nat.card M ^ (2 + d) := by sorry

lemma card_mul_card_le_of_orthogonal {d : ℕ} (Q : Subgroup Γ)
    (hd : Nat.card (valRingBelow k A ⧸ span {(l : valRingBelow k A)}) = l ^ d)
    (hM : FiniteKilledFixedInj (l ^ r) Q 1 0 M) (h_pow : ∀ g : Γ, ∃ i : ℕ, g ^ l ^ i ∈ Q) :
    have : Finite M := hM.finite
    ∀ (X : AddSubgroup ↥(Z1 M.cartierDual.ρ)) (W : AddSubgroup ↥(Z1 M.ρ)),
      X ≤ pairingAnnihilator M.evalCup.flip W → Nat.card X * Nat.card W ≤ Nat.card M ^ (2 + d) := by sorry

lemma DiscreteModule.local_duality_card_dvd [Finite M] {U : OpenSubgroup Γ}
    {X : AddSubgroup ↥(Z1 M.cartierDual.ρ)} {W : AddSubgroup ↥(Z1 M.ρ)}
    {X' : AddSubgroup ↥(Z1 (M.cartierDual.restrictTo U).ρ)}
    {W' : AddSubgroup ↥(Z1 (M.restrictTo U).ρ)}
    (hX : M.cartierDual.HoldsCorestrictions U X' X) (hW : M.HoldsCorestrictions U W' W)
    (h_coprime : (Nat.card M).Coprime U.index)
    (h_orth : W' ≤ pairingAnnihilator (M.restrictTo U).evalCup X')
    (h_max : ∀ (Y : AddSubgroup ↥(Z1 (M.restrictTo U).cartierDual.ρ))
      (Z : AddSubgroup ↥(Z1 (M.restrictTo U).ρ)),
      Y ≤ pairingAnnihilator (M.restrictTo U).evalCup.flip Z →
      Nat.card Y * Nat.card Z ≤ Nat.card X' * Nat.card W')
    (L : AddSubgroup ↥(Z1 M.cartierDual.ρ)) :
    Nat.card (pairingAnnihilator M.evalCup L) * Nat.card L ∣ Nat.card W * Nat.card X := by sorry

end New
