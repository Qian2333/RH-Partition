import Lib.PadicHodge.Crystalline.FixedRatios

namespace New.Period

open TensorProduct Filter Submodule Finsupp Module LinearMap Function Polynomial Lift Free
  Bmax Multiplicative IsPrincipal Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

lemma eventually_tensorAction_eq {x : ι → Bmax ⊗[ℤ_[p]] T}
    (hx : ∀ i : ι, x i ∈ fixedPeriods ρ Bmax F) (a : ι →₀ Bmax) :
    ∀ᶠ g : Γ in F,
      tensorAction Bmax (toGp g) (ρ g) (linearCombination Bmax x a) =
        linearCombination Bmax x (toGp g • a) := by sorry

@[simp]
lemma coeffEnd_tmul (a : R) (b : Bmax) (x : T) : coeffEnd R T a (b ⊗ₜ x) = b ⊗ₜ (a • x) := by sorry

lemma map_eq_zero_of_roots {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring A]
    (φ : K[X] →+* A) {P Q : K[X]} (h_unity : ∃ n > (0 : ℕ), φ X ^ n = 1) (hQ : φ Q = 0)
    (h_roots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by sorry

lemma IsWeilPair.inv : IsWeilPair (toGp s) 0 → IsWeilPair (toGp s⁻¹) 0 := by sorry

open AlgebraTensorModule in

lemma exists_leftInverse_baseChange (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
    (h_inj : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0) :
    ∃ Ψ : ((i : κ) → Bmax ⊗[ℤ_[p]] S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T',
      LeftInverse Ψ fun (x : Bmax ⊗[ℤ_[p]] T') (i : κ) ↦ (f i).baseChange Bmax x := by sorry

section

lemma fontaine_regularity (hF : nearOne Γ ≤ F) {b : Bmax} (w : ι →₀ Bmax) (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Γ in F, b • toGp g • w = (toGp g • b) • w) :
    ∃ a : ι →₀ Bmax, w = b • a ∧ ∀ᶠ g : Γ in F, toGp g • a = a := by sorry

include hF in

lemma le_of_fixed_mem_of_saturated {W W' : Submodule Bmax (ι →₀ Bmax)}
    (h_sat : ∀ b ≠ (0 : Bmax), ∀ w : ι →₀ Bmax, b • w ∈ W → w ∈ W)
    (h_stable : ∀ v ∈ W, ∀ᶠ g : Γ in F, toGp g • v ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ᶠ g : Γ in F, toGp g • w = w) → w ∈ W') :
    W ≤ W' := by sorry

lemma IsAdmissible.exists_basis (hF : nearOne Γ ≤ F) (h : IsAdmissible ρ F) :
    ∃ s : Set (fixedPeriods ρ Bmax F), ∃ v : Basis s Bmax (Bmax ⊗[ℤ_[p]] T), ∀ i : s,
      v i ∈ fixedPeriods ρ Bmax F := by sorry

lemma IsAdmissible.of_retraction (hF : nearOne Γ ≤ F) (hA : ∀ i : κ, IsAdmissible (τ i) F)
    (Φ : ∀ i : κ, Bmax ⊗[ℤ_[p]] T' →ₗ[Bmax] Bmax ⊗ S i)
    (hΦ : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : Bmax ⊗[ℤ_[p]] T',
      Φ i (tensorAction Bmax (toGp g) (ρ' g) x) = tensorAction Bmax (toGp g) (τ i g) (Φ i x))
    (Ψ : (∀ i : κ, Bmax ⊗ S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T') (hΨ : LeftInverse Ψ (LinearMap.pi Φ)) :
    IsAdmissible ρ' F := by sorry

include hF hA hf hi in

lemma IsAdmissible.of_jointly_injective : IsAdmissible ρ' F := by sorry

end

private lemma tensorAction_gp_eq_tensorAction_frobGal (g : Gp p) (f : End R T)
    (x : Bmax ⊗[ℤ_[p]] T) :
    tensorAction Bmax g f x = tensorAction Bmax ((1, g) : FrobGal) f x := by sorry

section

lemma IsWeilPair.smul_eq_of_fixed_nearOne (hs : IsWeilPair (toGp s) m) {b : Bmax}
    (h_fixed : ∀ᶠ g : Γ in nearOne Γ, toGp g • b = b) :
    (ofAdd m, toGp s) • b = b := by sorry

include h hs in

@[local simp] lemma linearFrob_apply {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s m d = tensorAction Bmax ((ofAdd m, toGp s) : FrobGal) (ρ s) d := by sorry

lemma linearFrob_zero_apply (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (toGp s) 0)
    {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s 0 d = tensorAction Bmax (toGp s) (ρ s) d := by sorry

include h hs in

lemma linearFrob_mul (ht : IsWeilPair (toGp t) k) :
    linearFrob ρ (s * t) (m + k) = linearFrob ρ s m * linearFrob ρ t k := by sorry

include h hs in

lemma linearFrob_pow (n : ℕ) : linearFrob ρ (s ^ n) (n * m) = linearFrob ρ s m ^ n := by sorry

include h hs in

lemma baseChange_linearFrob (h' : IsPotentiallyCrystalline ρ') (f : T →ₗ[ℤ_[p]] T')
    (hf : ∀ᶠ g : Γ in nearOne Γ ⊔ pure s, ∀ x : T, f (ρ g x) = ρ' g (f x)) (x : Bmax ⊗[ℤ_[p]] T) :
    f.baseChange Bmax (linearFrob ρ s m x) = linearFrob ρ' s m (f.baseChange Bmax x) := by sorry

include h hs in

lemma commute_coeffEnd_linearFrob (a : R) : Commute (coeffEnd R T a) (linearFrob ρ s m) := by sorry

include h hs in

lemma linearFrob_twist_cyclotomicGp (d : ℕ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ (-d : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    linearFrob σ s m = (p : Bmax) ^ (m * d) • linearFrob ρ s m := by sorry

end

include hs hf hi in

lemma IsKilledBy.of_jointly_injective (h_le : nearOne Γ ⊔ pure s ≤ F)
    (h : ∀ i : κ, IsKilledBy (τ i) s m P) {φ : R' →+* R} {Q : R'[X]}
    (hP : Polynomial.map φ Q = P) (hφ : ∀ (i : κ) (a : R') (x : T'), f i (a • x) = φ a • f i x) :
    IsKilledBy ρ' s m Q := by sorry

lemma IsCrystalline.linearFrob_eq_one (h : IsCrystalline ρ) (hs : IsWeilPair (toGp s) 0) :
    linearFrob ρ s 0 = 1 := by sorry

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

lemma IsPotentiallyCrystalline.eventually_linearFrob_eq_one [Module.Finite R T] [Free.{0} R T]
    (h : IsPotentiallyCrystalline ρ) :
    ∀ᶠ g : Γ in nearOne Γ, IsWeilPair (toGp g) 0 → linearFrob ρ g 0 = 1 := by sorry

include hB_equiv

lemma baseChangePairing_mem_fixedPeriods {x : Bmax ⊗[ℤ_[p]] T''} {y : Bmax ⊗[ℤ_[p]] T} :
    x ∈ fixedPeriods σ Bmax F →
    y ∈ fixedPeriods ρ Bmax F →
    baseChangePairing B x y ∈ fixedPeriods ρ' Bmax F := by sorry

lemma IsAdmissible.of_bilinear (hσ : IsAdmissible σ F) (hρ : IsAdmissible ρ F)
    (h_surj : Surjective (TensorProduct.lift B)) :
    IsAdmissible ρ' F := by sorry

include h hs v in

lemma linearFrob_baseChangePairing (hρ' : IsPotentiallyCrystalline ρ') :
    (baseChangePairing B).compl₁₂ (linearFrob σ s m) (linearFrob ρ s m) =
      (baseChangePairing B).compr₂ (linearFrob ρ' s m) := by sorry

omit hB_equiv

include hF

lemma IsAdmissible.of_pairing [Module.Finite R T] [Free.{0} R T]
    (h_adm : IsAdmissible ρ F) (b : T'' ≃ₗ[R] T →ₗ[R] R)
    (h_equiv : ∀ (g : Γ) (x : T'') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    IsAdmissible σ F ∧
    ∀ (s : Γ) (Q : R[X]), IsWeilPair (toGp s) 0 → IsKilledBy ρ s 0 Q → IsKilledBy σ s⁻¹ 0 Q := by sorry

end New.Period

section CrystallineDescent

open Submodule Subgroup IsIntegral Module.End NonarchimedeanGroup

lemma New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes {p : ℕ} [ThePrime p]
    {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p] {ρ : Representation R Γ T}
    (h : IsPotentiallyCrystalline ρ)
    (hI : ∀ s : Γ, IsWeilPair (toGp s) 0 → linearFrob ρ s 0 = 1) :
    IsCrystalline ρ := by sorry

end CrystallineDescent
