import Lib.ClassField.Places.TameInertia
import Lib.General.Groups.CongruenceSubgroups

section TateVanishing

open Algebra New.Selmer Finset Polynomial IntermediateField Submodule Units NeZero Set
  IsUltrametricDist InfiniteGalois AdjoinSimple NonarchimedeanGroup PadicComplex Subgroup

private lemma New.Period.exists_norm_normalizedTrace_le_of_pow_eq_one (p : ℕ) [ThePrime p] :
    ∃ C > 0, ∀ (n : ℕ) (η : PadicAlgCl p), η ^ p ^ (n + 1) = 1 →
      ‖normalizedTrace ℚ_[p] (PadicAlgCl p) η‖ ≤ C := by sorry

private lemma New.Period.exists_sum_smul_sub_one_pow_eq {p : ℕ} [ThePrime p] {n : ℕ}
    {ζ z : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (h_fix : ∀ g : Gp p, g ζ = ζ → g z = z) :
    ∃ a : ℕ → ℚ_[p], ∑ i ∈ .range (p ^ (n + 1)).totient, a i • (ζ - 1) ^ i = z := by sorry

lemma New.Period.exists_norm_normalizedTrace_le (p : ℕ) [ThePrime p] :
    ∃ C : ℝ, ∀ z : PadicAlgCl p, z ∈ fixedField cyclotomicGp.ker →
      ‖normalizedTrace ℚ_[p] (PadicAlgCl p) z‖ ≤ C * ‖z‖ := by sorry

lemma New.Period.eq_zero_of_smul_eq_cyclotomicGp_zpow_smul {p : ℕ} [ThePrime p] {y : ℂ_[p]} {n : ℤ}
    (hn : n ≠ 0) (hy : ∀ g : Gp p, g • y = cyclotomicGp g ^ n • y) :
    y = 0 := by sorry

lemma New.Period.tate_eq_zero_of_cyclotomicGp_twist {p : ℕ} [ThePrime p] {x : ℂ_[p]} {u v : ℤ}
    (hu : u ≠ v)
    (hx : ∀ᶠ g : Gp p in nhds 1, (cyclotomicGp g ^ u).val • g • x = (cyclotomicGp g ^ v).val • x) :
    x = 0 := by sorry

end TateVanishing

section Elimination

open UniformSpace.Completion Submodule Units

lemma New.Period.le_of_echelon {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : V ≃ₗ[A] ι →₀ A) {W W' : Submodule A V}
    (h_exists_pivot : ∀ v ∈ W, v ≠ 0 →
      (∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v) →
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b v i = 0 → b u i = 0) :
    W ≤ W' := by sorry

lemma New.Period.le_of_hodgeTate_stable {p : ℕ} [ThePrime p] {ι : Type*} [Finite ι]
    {F : Filter (Gp p)} (hF : nhds 1 ≤ F) (u : ι → ℤ) (W W' : Submodule ℂ_[p] (ι → ℂ_[p]))
    (hW : ∀ a ∈ W, ∀ᶠ g : Gp p in F, (fun i : ι ↦ (cyclotomicGp g ^ u i).val • g • a i) ∈ W)
    (h_pure : ∀ (a : ι → PadicAlgCl p) (k : ι), (↑) ∘ a ∈ W →

      (∀ i : ι, ‖a i‖ ≤ 1) →

      (∀ i : ι, u i = u k ∨ a i = 0) →

      a k = 1 →

      (∀ i : ι, ∀ᶠ g : Gp p in F, g (a i) = a i) →
      (↑) ∘ a ∈ W') :
    W ≤ W' := by sorry

end Elimination

namespace New.Period

variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [𝒥 : OverGp Γ p] {m n : ℤ} {x : BdR}
  {y : BdRPlus}

lemma forall_smul_eq_iff_mem_localFieldOf {x : ℂ_[p]} :
    (∀ g : Γ, 𝒥.toGp g • x = x) ↔ ∃ a ∈ localFieldOf Γ, x = a := by sorry

open BdRPlus Algebra IsDiscreteValuationRing IsFractionRing Submodule algebraMap

lemma prime_tPeriod : Prime tPeriod := by sorry

noncomputable def tUnit : BdRˣ := Units.mk0 tPeriod (mod_cast prime_tPeriod.ne_zero)

noncomputable def hodgeFil (n : ℤ) : Submodule BdRPlus BdR := BdRPlus ∙ (tUnit ^ n).val

lemma mem_hodgeFil : x ∈ hodgeFil n ↔ ∃ y : BdRPlus, y * (tUnit ^ n).val = x := by sorry

@[simp]
lemma algebraMap_mem_hodgeFil_zero : algebraMap BdRPlus BdR y ∈ hodgeFil 0 := by sorry

lemma hodgeFil_anti : Antitone hodgeFil := by sorry

lemma mul_mem_hodgeFil {y : BdR} : x ∈ hodgeFil m → y ∈ hodgeFil n → x * y ∈ hodgeFil (m + n) := by sorry

lemma algebraMap_mem_hodgeFil_iff_xi_pow_dvd {M : ℕ} :
    ↑y ∈ hodgeFil M ↔ (xi : BdRPlus) ^ M ∣ y := by sorry

lemma algebraMap_mem_hodgeFil_one_iff : ↑y ∈ hodgeFil 1 ↔ thetaBdR y = 0 := by sorry

lemma coe_mem_hodgeFil_iff {x : PadicAlgCl p} : ↑x ∈ hodgeFil n ↔ 0 < n → x = 0 := by sorry

lemma smul_tUnit_zpow (g : Gp p) (k : ℤ) :
    g • ((tUnit ^ k : BdRˣ) : BdR) =
      ((cyclotomicGp g ^ k : ℤ_[p]ˣ) : ℤ_[p]) • ((tUnit ^ k : BdRˣ) : BdR) := by sorry

lemma BdR.exists_sub_mem_of_smul_sub_mem (S : Submodule BdRPlus BdR) {x : BdR}
    (hx : ∀ g : Γ, toGp g • x - x ∈ S) :
    ∃ a : localFieldOf Γ, x - a.val ∈ S := by sorry

end New.Period
