import Lib.PadicHodge.BlochKato
import New.Congruences.FirstOrder.EvenClasses
import New.Congruences.FirstOrder.FittingBlock

namespace New.Selmer

section TateTwistSteps

open LinearMap Module Finset

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing ℓ}

lemma add_conjGal_mem_evenClasses {e ν : ℕ} {S : Set (FinPlace E)}
    {c : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (he : e ≠ 0)
    (hc_sel : c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ S.conjClosure) ∅
      (QuotSpan (ℓ ^ ν : ↑O)))
    (hc_local : ∀ g ∈ shaLocalSet ℓ E e, c g = 0) : c + c ∘ conjGal ∈ evenClasses O S ν e := by sorry

open Matrix.Module in

lemma apply_withConjInv_false_eq_neg {e ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (h_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + tateTwist ℓ E O e g • z g') (j : J) :
    z (withConjInv τ (j, false)) = -z (conjGal (τ j)) ∧
      z (withConjInv φ (j, false)) = -z (conjGal (φ j)) := by sorry

open Matrix.Module in

lemma apply_eq_zero_of_mem_obeying_crysRelations {e ν : ℕ}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (h_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + tateTwist ℓ E O e g • z g')
    (h_crys : z ∈ obeying (crysRelations (tateTwist ℓ E O e)) (QuotSpan (ℓ ^ ν : ↑O)))
    {g : Gal(Ω/E)} (hg : g ∈ shaLocalSet ℓ E e) : z g = 0 := by sorry

lemma relLength_torsionBy_le_length_shaOdd [Fintype J] [LinearOrder J] {ν : ℕ}
    {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)} {t : ℕ} {g₀ : Gal(Ω/E)} {h c : ℕ} {e : Fin t}
    {ty : J →o {k : Fin t // 0 < k.val}} (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty h c)
    (he : e.val ≠ 0) {S : Submodule O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hS_g₀ : ∀ z ∈ S, (cyclotomicInv ℓ E O g₀ ^ e.val - 1) • z g₀ = 0)
    (hS_unr : ∀ z ∈ S, z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅
      (QuotSpan (ℓ ^ ν : ↑O)))
    (hS_loc : ∀ z ∈ S, ∀ g ∈ shaLocalSet ℓ E e, z g = 0)
    (hS_φ : ∀ z ∈ S, ∀ j : J, (ty j).val = e → (z + z ∘ conjGal) (φ j) = 0) :
    relLength S (Submodule.torsionBy O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)) (ℓ ^ h)) ≤
      length O (shaOdd ℓ E O e ν) := by sorry

lemma hasTriangleCost_tateTwist [Fintype J] [LinearOrder J] {ν : ℕ} {w : J → FinPlace E}
    {τ φ : J → Gal(Ω/E)} {t : ℕ} {g₀ : Gal(Ω/E)} {h c : ℕ} {e : Fin t}
    {ty : J →o {k : Fin t // 0 < k.val}} (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty h c)
    {Z : Submodule O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hZ_sel : Z ≤ selmerModule (tateTwist ℓ E O e)
      (placesDividing E ℓ ∪ Set.conjClosure (Set.range w)) ∅ (QuotSpan (ℓ ^ ν : ↑O)))
    (hZ_g₀ : ∀ z ∈ Z,
      z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)) →
      (cyclotomicInv ℓ E O g₀ ^ e.val - 1) • z g₀ = 0)
    {b : ℕ∞}
    (h_loss_add_shaOdd :
      relLength Z (obeying (crysRelations (tateTwist ℓ E O e)) (QuotSpan (ℓ ^ ν : ↑O))) +
        length O (shaOdd ℓ E O e ν) ≤ b) :
    HasTriangleCost Z τ (fun j : J ↦ (conjGal (τ j))⁻¹) φ (fun j : J ↦ (conjGal (φ j))⁻¹)
      {j : J | (ty j).val = e} (ℓ ^ h) b := by sorry

end TateTwistSteps

end New.Selmer
