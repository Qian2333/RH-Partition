import Lib.Weil.Construction.ThetaDictionary

open NumberField Complex ComplexConjugate Pointwise

namespace New

open WeilData stdLattice Space

section Representatives

variable {A ι : Type} [AddCommGroup A] {K H : AddSubgroup A} {y : ι → A}

structure IsRepresentativeSystem (y : ι → A) (K H : AddSubgroup A) : Prop where

  mem : ∀ i : ι, y i ∈ K

  existsUnique : ∀ x ∈ K, ∃! i : ι, x - y i ∈ H

namespace IsRepresentativeSystem

lemma mk_eq_mk_iff_sub_mem {x x' : K} :
    (x : K ⧸ H.addSubgroupOf K) = (x' : K ⧸ H.addSubgroupOf K) ↔ (x : A) - x' ∈ H := by sorry

lemma out (K H : AddSubgroup A) :
    IsRepresentativeSystem (fun q : K ⧸ H.addSubgroupOf K ↦ (q.out : A)) K H := by sorry

lemma eq_of_sub_mem (hy : IsRepresentativeSystem y K H) {i j : ι} (h_mem : y i - y j ∈ H) : i = j := by sorry

lemma exists_mem_iff_eq (hy : IsRepresentativeSystem y K H) :
    ∃ i₀ : ι, ∀ i : ι, y i ∈ H ↔ i = i₀ := by sorry

lemma card_eq_relIndex (hy : IsRepresentativeSystem y K H) : Nat.card ι = H.relIndex K := by sorry

lemma sum_add_left (hy : IsRepresentativeSystem y K H) [Fintype ι] {M : Type} [AddCommMonoid M]
    {f : A → M} (hf : ∀ x ∈ K, ∀ x' ∈ K, x - x' ∈ H → f x = f x') {a : A} (ha : a ∈ K) :
    ∑ i : ι, f (a + y i) = ∑ i : ι, f (y i) := by sorry

open Classical in

lemma sum_character (hy : IsRepresentativeSystem y K H) [Fintype ι] {ψ : A → ℂ}
    (h_add : ∀ x x' : A, ψ (x + x') = ψ x * ψ x') (h_triv : ∀ x ∈ H, ψ x = 1) :
    ∑ i : ι, ψ (y i) = if ∀ x ∈ K, ψ x = 1 then (Fintype.card ι : ℂ) else 0 := by sorry

lemma exists_of_relIndex_ne_zero (h_index : H.relIndex K ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → A), IsRepresentativeSystem y K H := by sorry

end IsRepresentativeSystem

end Representatives

lemma relIndex_map_nsmul_toAddSubgroup {M : Type} [AddCommGroup M] (N : ℕ) (L : Submodule ℤ M)
    [Module.Free ℤ L] [Module.Finite ℤ L] :
    (L.toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex L.toAddSubgroup =
      N ^ Module.finrank ℤ L := by sorry

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  {F : (InfinitePlace E × n → ℂ) → ℂ} {δ : E} {N : ℕ}

lemma ratShift_neg_ratShift (y : n → E) : ratShift (-y) (ratShift y F) = F := by sorry

lemma ratPhase_swap (γ y : n → E) : ratPhase y γ = ratPhase (-γ) y := by sorry

lemma IsThetaFunction.ratShift {Y : AddSubgroup (n → E)} (hF : IsThetaFunction Y F) {y : n → E}
    (hy : ∀ γ ∈ Y, ratPhase γ y = 1) : IsThetaFunction Y (ratShift y F) := by sorry

lemma IsThetaFunction.sum_signedShift [DecidableEq n]
    {Y : AddSubgroup (n → E)} (hF : IsThetaFunction Y F)
    {Γ : Type} [Fintype Γ] {γ : Γ → n → E} (hγ : IsRepresentativeSystem γ (idealLattice E n) Y) :
    IsThetaFunction (idealLattice E n) (∑ j : Γ, signedShift (-γ j) F) := by sorry

omit [WeilData E] in
lemma ne_zero_of_mul_star_eq (hN_ne : N ≠ 0) (hN : δ * star δ = N) : δ ≠ 0 := by sorry

section

omit [Fintype n]

lemma star_smul_idealLattice_le (hδ : (δ : 𝔸f E) ∈ Ô E) :
    star δ • idealLattice E n ≤ idealLattice E n := by sorry

lemma idealLattice_le_inv_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hδ_ne : δ ≠ 0) :
    idealLattice E n ≤ δ⁻¹ • idealLattice E n := by sorry

lemma relIndex_star_smul_inv_smul (hδ_ne : δ ≠ 0) (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
      ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) := by sorry

end

variable [DecidableEq n]

lemma relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) =
      N ^ (2 * Fintype.card (InfinitePlace E × n)) := by sorry

lemma relIndex_mul_relIndex_idealLattice (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (idealLattice E n) *
      (idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by sorry

lemma exists_isRepresentativeSystem_inv_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    ∃ (Y : Type) (_ : Fintype Y) (y : Y → n → E),
      IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n) := by sorry

lemma exists_isRepresentativeSystem_star_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    ∃ (Γ : Type) (_ : Fintype Γ) (γ : Γ → n → E),
      IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n) := by sorry

section Inversion

variable {Y Γ : Type} [Fintype Y] [Fintype Γ] {y : Y → n → E} {γ : Γ → n → E}

open Classical in

lemma sum_ratPhase_inv_smul
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hδ_ne : δ ≠ 0) {x : n → E} (hx : x ∈ idealLattice E n) :
    ∑ i : Y, ratPhase x (y i) =
      if x ∈ star δ • idealLattice E n then (Fintype.card Y : ℂ) else 0 := by sorry

open Classical in

lemma sum_ratPhase_star_smul
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) {x : n → E} (hx : x ∈ δ⁻¹ • idealLattice E n) :
    ∑ j : Γ, ratPhase (γ j) x = if x ∈ idealLattice E n then (Fintype.card Γ : ℂ) else 0 := by sorry

lemma card_representatives_inv_smul_eq_card_star_smul
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) : Fintype.card Y = Fintype.card Γ := by sorry

lemma card_representatives_idealLattice
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) :
    Fintype.card Y = N ^ Fintype.card (InfinitePlace E × n) ∧
      Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) := by sorry

lemma IsThetaFunction.sum_ratShift_sum_signedShift
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∑ i : Y, New.ratShift (-y i) (∑ j : Γ, signedShift (-γ j) (New.ratShift (y i) F)) =
      (Fintype.card Y : ℂ) • F := by sorry

lemma Space.exists_smul_entireTheta_vacElem_eq {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • entireTheta V.vacElem = ∑ j : Γ, signedShift (-γ j) (ratShift (y i) F)) ∧
      ∑ i : Y, c i • ratShift (-y i) (entireTheta V.vacElem) =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • F := by sorry

theorem Space.fourier_inversion {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by sorry

end Inversion

theorem Space.exists_entireTheta_eq_of_isThetaFunction {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ φ ∈ V.finitePart, entireTheta φ = F := by sorry

theorem Space.exists_fourier_coefficients {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ (Y Γ : Type) (_ : Fintype Y) (_ : Fintype Γ) (y : Y → n → E) (γ : Γ → n → E) (c : Y → ℂ),
      (∀ i : Y, δ • y i ∈ idealLattice E n) ∧
      (∀ j : Γ, γ j ∈ idealLattice E n) ∧
      Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) ∧
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by sorry

lemma Space.exists_sum_finHeisenbergOp_apply_eq {ε : n → ℤˣ} (V : Space E n ε) {J : Type}
    [Fintype J] (a : J → n → 𝔸f E) (b x : n → 𝔸f E) (φ : 𝒮 V) :
    ∃ (w : J → 𝔸f E) (z : J → n → 𝔸f E),
      (∑ j : J, V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ)) (finVec x) =
        ∑ j : J, selfDualAddChar E (w j) * φ (finVec (z j)) := by sorry

lemma Space.norm_mul_vacElem_le_one_of_eq_sum {ε : n → ℤˣ} (V : Space E n ε) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {φ : 𝒮 V} (hφ : ∀ x : n → 𝔸f E, ‖ιₚ (φ (finVec x))‖ ≤ 1)
    {c : ℂ} {J : Type} [Fintype J] {a : J → n → 𝔸f E} {b : n → 𝔸f E}
    (hc : c • V.vacElem = ∑ j : J, V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ)) (x : n → 𝔸f E) :
    ‖ιₚ (c * V.vacElem (finVec x))‖ ≤ 1 := by sorry

end New
