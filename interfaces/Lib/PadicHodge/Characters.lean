import Lib.ClassField.Global.ExistenceTheorem
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.NumberTheory.PadicLimitsValuation

namespace New

open NumberField Subgroup Finset

variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

lemma exists_avatar :
    ∃ av : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ, ∀ θ : AlgHeckeChar K,

      Continuous (av θ) ∧

      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ →
        (av θ g).val = ιℓ (θ.character x) *
          ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ := by sorry

namespace AlgHeckeChar

noncomputable def avatar : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ :=
  (exists_avatar (K := K)).choose

@[fun_prop]
lemma continuous_avatar : Continuous (avatar θ) := by sorry

lemma avatar_apply_of_artinMap_eq {x : (𝔸f K)ˣ} {g : Gal(Ω/K)} (hg : artinMap Gal(Ω/K) x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character x) *
      ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ := by sorry

lemma avatar_localArtin {A : ValuationSubring Ω} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hA : IsPlaceOver A v)
    (hv : ↑p ∉ v.asIdeal ∨ ∀ σ : K →+* ℂ, inducedPrime σ = v → θ.infinityType σ = 0)
    {x : (v.adicCompletion K)ˣ} {g : decompGroup Gal(Ω/K) A}
    (hg : localArtin Gal(Ω/K) A v x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character (locIdele v x)) := by sorry

end AlgHeckeChar

end New

namespace New.GaloisRep

open Polynomial Period IsCrystalline PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

lemma IsFiniteTypeAt.aeval_eq_zero_of_roots (hr : IsFiniteTypeAt r A) (hA : A.valuation ℓ = 1)
    {s : Gal(Ω/E)} (hs : s ∈ inertiaGroup Gal(Ω/E) A) {P : (PadicAlgCl ℓ)[X]}
    (hP : PolyKillsAt r A s P) (Q : (PadicAlgCl ℓ)[X])
    (h_roots : ∀ x : PadicAlgCl ℓ, P.IsRoot x → Q.IsRoot x) : aeval (r s).val Q = 0 := by sorry

lemma PolyKillsAt.isKilledBy_of_roots [L : PadicPlaceEmbedding E A ℓ]
    {s : decompGroup Gal(Ω/E) A} (hs : IsWeilPair (L.toGp s) 0) {P Q : (PadicAlgCl ℓ)[X]}
    (hP : PolyKillsAt r A s P) (h_roots : ∀ x : PadicAlgCl ℓ, P.IsRoot x → Q.IsRoot x) :
    IsKilledBy (decompRep r A) s 0 Q := by sorry

lemma PolyKillsAt.of_dvd {s : Gal(Ω/E)} {P Q : (PadicAlgCl ℓ)[X]} (hP : PolyKillsAt r A s P)
    (h_dvd : P ∣ Q) : PolyKillsAt r A s Q := by sorry

lemma isGoodAt_iff : IsGoodAt r A ↔
    IsFiniteTypeAt r A ∧ ∀ s ∈ inertiaGroup Gal(Ω/E) A, PolyKillsAt r A s (X - 1) := by sorry

end New.GaloisRep

section LocalTwist

open Matrix Polynomial New.Period Multiset

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m] [DecidableEq m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

variable (ℓ m) in

noncomputable def twistPairing :
    (Fin 1 → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (m → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] m → PadicAlgCl ℓ :=
  (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (m → PadicAlgCl ℓ)).toLinearMap ∘ₗ LinearMap.proj 0

lemma twistPairing_decompRep (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (g : decompGroup Gal(Ω/E) A) (u : Fin 1 → PadicAlgCl ℓ) (x : m → PadicAlgCl ℓ) :
    twistPairing ℓ m (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A g u)
      (decompRep r A g x) = decompRep r' A g (twistPairing ℓ m u x) := by sorry

lemma isAdmissible_twist [OverGp (decompGroup Gal(Ω/E) A) ℓ]
    {F : Filter (decompGroup Gal(Ω/E) A)} (hr : IsAdmissible (decompRep r A) F)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsAdmissible (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) F) :
    IsAdmissible (decompRep r' A) F := by sorry

lemma twist_apply_eq_one (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    {s : Gal(Ω/E)} (hr : r s = 1) (hμ : (GeneralLinearGroup.scalar (Fin 1)).comp μ s = 1) :
    r' s = 1 := by sorry

lemma IsFiniteTypeAt.twist (hr : IsFiniteTypeAt r A)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsFiniteTypeAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) : IsFiniteTypeAt r' A := by sorry

lemma IsGoodAt.twist (hr : IsGoodAt r A)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : IsGoodAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) : IsGoodAt r' A := by sorry

lemma eval₂_comp_C_mul_X {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S} {β : S}
    (h_comm : ∀ a : R, Commute (f a) β) (Q : R[X]) (c : R) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) := by sorry

lemma PolyKillsAt.twist {s : Gal(Ω/E)} {Q : (PadicAlgCl ℓ)[X]} {c : PadicAlgCl ℓ}
    (hr : PolyKillsAt r A s (Q.comp (C c * X)))
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : PolyKillsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A s (X - C c)) :
    PolyKillsAt r' A s Q := by sorry

lemma jump_twist [OverGp (decompGroup Gal(Ω/E) A) ℓ] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : jump (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) γ u = 1) (w : ℤ) :
    jump (decompRep r' A) γ (w + u) = jump (decompRep r A) γ w := by sorry

variable [PadicIso ℓ]

lemma JumpsRelAt.twist {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {u : (E →+* ℂ) → ℤ}
    (hr : JumpsRelAt r A R J) (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : HasJumpsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A fun τ : E →+* ℂ ↦ {u τ}) :
    JumpsRelAt r' A R fun τ : E →+* ℂ ↦ (J τ).map fun v : ℤ ↦ v + u τ := by sorry

lemma localConditions_twist (A : ClosurePlace)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val) :
    (IsFiniteTypeAt r A → IsFiniteTypeAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A →
      IsFiniteTypeAt r' A) ∧
    (IsGoodAt r A → IsGoodAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A → IsGoodAt r' A) ∧
    (∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {u : (E →+* ℂ) → ℤ},
      JumpsRelAt r A R J →
      HasJumpsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A (fun τ : E →+* ℂ ↦ {u τ}) →
      JumpsRelAt r' A R fun τ : E →+* ℂ ↦ (J τ).map fun v : ℤ ↦ v + u τ) ∧
    ∀ {s : Gal(Ω/E)} {Q : (PadicAlgCl ℓ)[X]} {c : PadicAlgCl ℓ},
      PolyKillsAt r A s (Q.comp (C c * X)) →
      PolyKillsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A s (X - C c) →
      PolyKillsAt r' A s Q := by sorry

end New.GaloisRep

end LocalTwist

namespace New.Period

open Polynomial Filter Function Algebra TensorProduct Module Multiplicative Ideal Topology
  IsScalarTower Subgroup LinearMap IsAdicComplete Selmer PadicComplex

variable {p : ℕ} [ThePrime p] {Γ T : Type*} [Group Γ] [CommRing T]
  [Algebra ℤ_[p] T] [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

noncomputable instance : MulSemiringAction FrobGal (Ainf ⊗[ℤ_[p]] T) :=
  ⟨by simp [one_def, smul_tmul'], fun m ↦
    (map (MulSemiringAction.toAlgHom ℤ_[p] _ m) (.id _ T)).map_mul⟩

private lemma rTensor_frobenius_sub_id_apply (z : Ainf ⊗[ℤ_[p]] T) :
    (DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id).rTensor T z =
      ((ofAdd 1, 1) : FrobGal) • z - z := by sorry

private lemma exists_frobenius_smul_sub_eq (v : Ainf ⊗[ℤ_[p]] T) :
    ∃ x : Ainf ⊗[ℤ_[p]] T, ((ofAdd 1, 1) : FrobGal) • x - x = v := by sorry

private lemma exists_one_tmul_eq_of_frobenius_smul_eq [Flat ℤ_[p] T] {z : Ainf ⊗[ℤ_[p]] T}
    (hz : ((ofAdd 1, 1) : FrobGal) • z = z) : ∃ o : T, 1 ⊗ₜ o = z := by sorry

private lemma map_toWittResidue_smul_of_isWeilPair {s : Gp p} {k : ℕ} (hs : IsWeilPair s k)
    (z : Ainf ⊗[ℤ_[p]] T) :
    map toWittResidue (.id ℤ_[p] T) (((ofAdd k, s) : FrobGal) • z) =
      map toWittResidue (.id ℤ_[p] T) z := by sorry

private lemma exists_isUnit_mul_frobenius_smul_eq [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, ↑p ∣ (1 - a) ^ e) :
    ∃ y : Ainf ⊗[ℤ_[p]] T, IsUnit y ∧ 1 ⊗ₜ a * ((ofAdd 1, 1) : FrobGal) • y = y := by sorry

lemma exists_unramified_period [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, ↑p ∣ (1 - a) ^ e) :
    ∃ y : Ainf ⊗[ℤ_[p]] T,
      IsUnit y ∧

      (∀ m : FrobGal, ∃ o : T, m • y = 1 ⊗ₜ o * y) ∧

      ∀ (s : Gp p) (k : ℕ), IsWeilPair s k →
        ((ofAdd k, s) : FrobGal) • y = y ∧ s • y = 1 ⊗ₜ a ^ k * y := by sorry

lemma exists_root_near_one {b : PadicAlgCl p} {f : ℕ} (hf : f ≠ 0) (hb : ‖1 - b‖ < 1) :
    ∃ a : PadicAlgCl p, a ^ f = b ∧ ‖1 - a‖ < 1 := by sorry

private lemma exists_openSubgroup_trivial_on_inertia_and_norm_sub_lt_one [TopologicalSpace Γ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) :
    ∃ U : OpenSubgroup (Gp p), ∀ g : Γ, toGp g ∈ U →
      (IsWeilPair (toGp g) 0 → ν g = 1) ∧ ‖1 - (ν g).val‖ < 1 := by sorry

private lemma exists_isFrob_and_dense [TopologicalSpace Γ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) (U : OpenSubgroup (Gp p)) :
    ∃ (f : ℕ) (φ : Γ), f ≠ 0 ∧ toGp φ ∈ U ∧ IsFrob (intQpBar p) (p ^ f) (toGp φ) ∧
      ∀ S : Set Γ, IsClosed S →
        (∀ (k : ℕ) (i : Γ), toGp i ∈ U → toGp i ∈ inertiaGroup (Gp p) (intQpBar p) →
          φ ^ k * i ∈ S) →
        ∀ g : Γ, toGp g ∈ U → g ∈ S := by sorry

lemma exists_period_of_character [TopologicalSpace Γ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) :
    ∃ (O : CoeffRing p) (y : Ainf ⊗[ℤ_[p]] O.val),
      IsUnit y ∧

      (∀ (s : Gp p) (k : ℕ), IsWeilPair s k → ((ofAdd k, s) : FrobGal) • y = y) ∧

      ∀ᶠ g : Γ in nearOne Γ, ∃ o : O.val, toGp g • y = 1 ⊗ₜ o * y ∧ o.val = (ν g⁻¹).val := by sorry

private lemma span_range_one_tmul_mul_eq_top {z : Bmax ⊗[ℤ_[p]] T} (hz : IsUnit z) :
    Submodule.span Bmax (Set.range fun x : T ↦ 1 ⊗ₜ x * z) = ⊤ := by sorry

variable [Algebra (PadicAlgCl p) T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T]

omit [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T] in

private lemma jump_eq_jump_one_of_period {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {O : CoeffRing p}
    {y : Ainf ⊗[ℤ_[p]] O.val} (hy : IsUnit y)
    (h_near : ∀ᶠ g : Γ in nearOne Γ,
      ∃ o : O.val, toGp g • y = 1 ⊗ₜ o * y ∧ o.val = (ν g⁻¹).val) :
    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) := by sorry

variable (T) in

private noncomputable def toBmaxTensor (O : CoeffRing p) :
    Ainf ⊗[ℤ_[p]] O.val →ₐ[ℤ_[p]] Bmax ⊗[ℤ_[p]] T :=
  map (toAlgHom ℤ_[p] Ainf Bmax) ((toAlgHom ℤ_[p] (PadicAlgCl p) T).comp O.val.val)

omit [OverGp Γ p] in

private lemma tensorAction_one_tmul_mul_toBmaxTensor {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {O : CoeffRing p} (m : FrobGal) (h g : Γ)
    (x : T) (z : Ainf ⊗[ℤ_[p]] O.val) :
    tensorAction Bmax m (ρ g) (1 ⊗ₜ x * toBmaxTensor T O z) =
      coeffEnd (PadicAlgCl p) T (ν h).val (1 ⊗ₜ ρ (h⁻¹ * g) x * toBmaxTensor T O (m • z)) := by sorry

private lemma one_tmul_mul_toBmaxTensor_mem_dpcris {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {O : CoeffRing p} {y : Ainf ⊗[ℤ_[p]] O.val}
    (h_near : ∀ᶠ g : Γ in nearOne Γ,
      ∃ o : O.val, toGp g • y = 1 ⊗ₜ o * y ∧ o.val = (ν g⁻¹).val) (x : T) :
    1 ⊗ₜ x * toBmaxTensor T O y ∈ Dpcris ρ := by sorry

variable [TopologicalSpace Γ]

lemma IsPotentiallyCrystalline.of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp)
    (hν : Continuous ν) (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1)
    {ρ : Γ →* End (PadicAlgCl p) T} (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) :
    IsPotentiallyCrystalline ρ := by sorry

omit [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T] in

lemma jump_eq_jump_one_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) :
    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) := by sorry

lemma isKilledBy_X_sub_C_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {s : Γ} {k : ℕ} (hs : IsWeilPair (toGp s) k) :
    IsKilledBy ρ s k (X - C (ν s).val) := by sorry

lemma isPotentiallyCrystalline_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp)
    (hν : Continuous ν) (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1)
    {ρ : Γ →* End (PadicAlgCl p) T} (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) :

    IsPotentiallyCrystalline ρ ∧

    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) ∧

    ∀ (s : Γ) (k : ℕ), IsWeilPair (toGp s) k → IsKilledBy ρ s k (X - C (ν s).val) := by sorry

end New.Period

namespace New.GaloisRep

open NumberField Matrix.GeneralLinearGroup Polynomial Period QuotientGroup AlgHeckeChar

section FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} {m : Type} [Fintype m] [DecidableEq m]

lemma eventually_eq_one_of_finite_image_inertia (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    ∀ᶠ s : Gal(Ω/E) in nhds 1, s ∈ inertiaGroup Gal(Ω/E) A → μ s = 1 := by sorry

private lemma isOpenEmbedding_toGp (L : PadicPlaceEmbedding E A ℓ) :
    Topology.IsOpenEmbedding L.toGp := by sorry

private lemma eventually_eq_one_of_isWeilPair_zero [L : PadicPlaceEmbedding E A ℓ]
    (hμ : Continuous μ) (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    ∀ᶠ s : decompGroup Gal(Ω/E) A in nhds 1,
      IsWeilPair (L.toGp s) 0 → μ.domRestrict (decompGroup Gal(Ω/E) A) s = 1 := by sorry

lemma IsFiniteTypeAt.scalar_of_finite_image_inertia (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) : IsFiniteTypeAt ((scalar m).comp μ) A := by sorry

lemma polyKillsAt_X_sub_C_of_finite_image_inertia (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) (s : Gal(Ω/E)) :
    PolyKillsAt ((scalar m).comp μ) A s (X - C (μ s).val) := by sorry

end FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
  {m : Type} [Fintype m] [DecidableEq m]

lemma JumpsRelAt.congr {r : GalRep ℓ E m} {R : ℕ → ℕ → Prop} {J J' : (E →+* ℂ) → Multiset ℤ}
    (hA : IsPlaceOver A w) (h : JumpsRelAt r A R J)
    (hJ : ∀ τ : E →+* ℂ, inducedPrime τ = w → J τ = J' τ) : JumpsRelAt r A R J' := by sorry

lemma hasJumpsAt_zero_of_finite_image_inertia [Unique m] (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    HasJumpsAt ((scalar m).comp μ) A fun _ : E →+* ℂ ↦ {0} := by sorry

lemma localConditions_char_of_finite_image_inertia [Unique m] (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    let r : GalRep ℓ E m := (scalar m).comp μ

    IsFiniteTypeAt r A ∧

    HasJumpsAt r A (fun _ : E →+* ℂ ↦ {0}) ∧

    ∀ s : Gal(Ω/E), PolyKillsAt r A s (X - C (μ s).val) := by sorry

variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

variable (w) in

def AvatarCompatAt : Prop :=
  ∀ ⦃A : ValuationSubring Ω⦄, IsPlaceOver A w →
    let r : GalRep ℓ E (Fin 1) := (scalar (Fin 1)).comp θ.avatar

    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (fun τ : E →+* ℂ ↦ {-θ.infinityType τ}) ∧

    ∀ s : Gal(Ω/E), ∀ m ≤ (1 : ℕ), ∀ h : IsFrob A (w.q ^ m) s⁻¹,
      ∃ x : (w.adicCompletion E)ˣ,
        Valued.v x.val = .exp (-m) ∧
        localArtin Gal(Ω/E) A w x = (⟨s, inv_mem h.1⟩ : decompGroup Gal(Ω/E) A) ∧
        PolyKillsAt r A s (X - C (ιℓ (θ.character (locIdele w x))))

lemma _root_.New.AlgHeckeChar.avatar_frob (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    (h_unr : New.CharUnramifiedAt θ.character w) {s : Gal(Ω/E)} (hs : IsFrob A w.q s⁻¹) :
    (avatar θ s).val = ιℓ (heckeCoeff θ.character ∅ w) := by sorry

lemma _root_.New.AlgHeckeChar.eventually_avatar_frob :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (avatar θ y.frob).val = ιℓ (heckeCoeff θ.character ∅ y.place) := by sorry

lemma avatarCompatAt_of_type_eq_zero
    (h_type : ∀ σ : E →+* ℂ, inducedPrime σ = w → θ.infinityType σ = 0) : AvatarCompatAt w θ := by sorry

lemma AvatarCompatAt.isSphericalAbove_of_unramified {θ : AlgHeckeChar E} (h_av : AvatarCompatAt w θ)
    (h_unr : New.CharUnramifiedAt θ.character w) :
    IsSphericalAbove ((scalar (Fin 1)).comp (avatar θ)) Eq (fun τ : E →+* ℂ ↦ {-θ.infinityType τ}) w
      (X - C (ιℓ (heckeCoeff θ.character ∅ w))) := by sorry

end New.GaloisRep
