import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.ClassField.HeckeL.EulerProduct
import Lib.Weil.Construction.FiniteMultiplier

section MassBasic

open Matrix New.U Fintype Function

namespace New

variable {E : Type*} [Field E] [CMType E] {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma mem_stdRatPoints_iff {g : Gf E κ} :
    g ∈ (stdRatPoints : Subgroup (Gf E κ)) ↔
      ∀ i j : κ, g.val i j ∈ (algebraMap E (𝔸f E)).range := by sorry

variable (E κ)

open Pointwise in

lemma classSum_stdRatPoints_eq_mass :
    classSum stdRatPoints (stdLevel E κ) (1 : Gf E κ → ℝ) = mass E (card κ) := by sorry

lemma mass_pos (l : ℕ) : 0 < mass E l := by sorry

variable {E κ}

def normOneLatticeVectors (g : Gf E κ) : Set (κ → E) :=
  {y : κ → E | star y ⬝ᵥ y = 1 ∧ ∀ i : κ, (g⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ y) i ∈ Ô E}

private lemma replicateCol_gram_eq_one {R : Type*} [CommRing R] [StarRing R] {x : κ → R}
    (hx : star x ⬝ᵥ x = 1) :
    (replicateCol Unit x)ᴴ * (1 : Matrix κ κ R) * replicateCol Unit x = 1 := by sorry

private lemma exists_mulVec_eq_of_star_dotProduct_eq_one {x y : κ → E} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : ∃ γ : U (1 : Matrix κ κ E), γ.val.val *ᵥ x = y := by sorry

private lemma exists_mem_stdLevel_mulVec_eq_of_norm_one [HasPrimitiveRoot5040 E] {x y : κ → 𝔸f E}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hx_int : ∀ i : κ, x i ∈ Ô E)
    (hy_int : ∀ i : κ, y i ∈ Ô E) : ∃ k ∈ stdLevel E κ, k.val.val *ᵥ x = y := by sorry

variable (E)

open MulAction Pointwise in

lemma image_normOneLatticeVectors_eq_orbit_inter [HasPrimitiveRoot5040 E] {j : ℕ}
    (g : Gf E (Fin j ⊕ Unit)) :
    (fun y : Fin j ⊕ Unit → E ↦ algebraMap E (𝔸f E) ∘ y) '' normOneLatticeVectors g =
      orbit (stdRatPoints : Subgroup (Gf E (Fin j ⊕ Unit)))
          (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) ∩
        g • orbit (stdLevel E (Fin j ⊕ Unit)) (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) := by sorry

open MulAction Pointwise in

lemma classSum_card_norm_one_eq_mass [HasPrimitiveRoot5040 E] (j : ℕ) :
    classSum stdRatPoints (stdLevel E (Fin j ⊕ Unit))
        (fun g : Gf E (Fin j ⊕ Unit) ↦ ((normOneLatticeVectors g).ncard : ℝ)) =
      mass E j := by sorry

end New

end MassBasic

namespace New

open MeasureTheory Measure ENNReal Fintype AddSubgroup Set NumberField AddChar Circle stdLattice

variable {A n : Type} [CommRing A] {R : Subring A} {μ e : ℕ} {E : Type _} [Field E] [NumberField E]

noncomputable def idealZeta (R : Subring A) (s : ℕ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ s

lemma le_two_of_pow_le_ofReal {x : ℝ≥0∞}
    (h_pow : x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ e)) : x ≤ 2 := by sorry

lemma lintegral_le_idealZeta_mul (hμ : idealZeta R μ ≤ 2) {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {f : α → ℝ≥0∞} {V : ℝ≥0∞} {s : Set α} (S : Ideal R → Set α)
    (h_cover : ∀ᵐ x : α ∂ρ, x ∈ s → ∃ I : Ideal R,
      I.cardQuot ≠ 0 ∧ x ∈ S I ∧ I.cardQuot ^ μ * (f x * ρ (S I)) ≤ V) :
    ∫⁻ x : α in s, f x ∂ρ ≤ idealZeta R μ * V := by sorry

lemma coe_stdLattice :
    (stdLattice E n : Set (n → 𝔸f E)) = univ.pi fun _ : n ↦ (Ô E : Set (𝔸f E)) := by sorry

section GaussSums

variable {E : Type _} [Field E] [CMType E]

noncomputable def characterKernel {E : Type*} [Field E] [NumberField E] (b : 𝔸f E) :
    AddSubgroup (𝔸f E) where
  carrier := {r : 𝔸f E | ∀ v : Ô E, ψf E (b * r * v) = 1}
  zero_mem' := by simp
  add_mem' := by simp +contextual [mul_add, add_mul, map_add_eq_mul]
  neg_mem' := by simp +contextual [map_neg_eq_inv]

lemma isOpen_characterKernel (b : 𝔸f E) : IsOpen (characterKernel b : Set (𝔸f E)) := by sorry

noncomputable def conductorIdeal {E : Type*} [Field E] [NumberField E] (b : 𝔸f E) :
    Ideal (Ô E) where
  toAddSubmonoid := ((characterKernel b).addSubgroupOf (Ô E).toAddSubgroup).toAddSubmonoid
  smul_mem' c r hr v := by simpa [mul_assoc, mul_left_comm] using hr (c * v)

lemma cardQuot_conductorIdeal_ne_zero (b : 𝔸f E) : (conductorIdeal b).cardQuot ≠ 0 := by sorry

lemma gauss_sum_sq_le [Fintype n] (b : selfAdjoint (𝔸f E)) (Γ : 𝔸f E) :
    (conductorIdeal b.val).cardQuot ^ card n *
        ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
          (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ^ 2 ≤
      (volÔ E ^ card n) ^ 2 := by sorry

lemma lintegral_gauss_sum_le_idealZeta (hμ : idealZeta (Ô E) μ ≤ 2) [Fintype n]
    (hd : 2 * (μ + 1) ≤ card n) (Γ : 𝔸f E) :
    ∫⁻ b : selfAdjoint (𝔸f E), ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
        (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ≤
      idealZeta (Ô E) μ * volÔ E ^ card n := by sorry

end GaussSums

open Ideal Nat Real Complex

lemma idealZeta_intAdeles_pow_le (u : ℕ) {v n : ℕ} (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by sorry

end New
