import Lib.Cohomology.WoodsHole
import Lib.PadicComparison.CrystallineFrobenius
import Lib.PadicHodge.Limit.CrystallineLimit
import Lib.Shimura.CongruenceRelation.EichlerShimura
import Lib.Shimura.Transfer.Lefschetz

section EigenQuotient

namespace New.Variety

open Polynomial TensorProduct Period Submodule Module LinearMap IsScalarTower nonZeroDivisors
  ModuleCat.Algebra DFinsupp

variable {ℓ : ℕ} {Γ ι : Type*}
  {σ : Sort _} [ThePrime ℓ] [Group Γ] {V : ι → ModuleCat ℚ_[ℓ]}
  (ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)) (T : ∀ i : ι, σ → End ℚ_[ℓ] (V i))
  (θ : σ → PadicAlgCl ℓ) {N : ℕ} (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
  (F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ)

structure IsEigenQuotient : Prop where

  map_equivariant : ∀ (i : ι) (g : Γ) (x : V i), matrixRep r g (F i x) = F i (ρ i g x)

  span_range_eq_top : span (PadicAlgCl ℓ) (Set.range fun x : Σ i : ι, V i ↦ F x.1 x.2) = ⊤

  map_T_eq_smul : ∀ (i : ι) (s : σ) (x : V i), F i (T i s x) = θ s • F i x

  exists_factor : ∀ (M : Type) [AddCommGroup M] [Module (PadicAlgCl ℓ) M] [Module ℚ_[ℓ] M]
      [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) M] (f : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] M),
    (∀ (i : ι) (s : σ) (x : V i), f i (T i s x) = θ s • f i x) →
    ∃ φ : (Fin N → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] M, ∀ (i : ι) (x : V i), φ (F i x) = f i x

variable {ρ T}

lemma exists_isEigenQuotient [Fintype ι] [∀ i, Module.Finite ℚ_[ℓ] (V i)]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (h_comm : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hρ_cont : ∀ (i : ι) (x : V i) {N : ℕ} (f : V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      Continuous fun g : Γ ↦ f (ρ i g x)) :
    ∃ (N : ℕ) (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
        (F : (i : ι) → V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      IsEigenQuotient (N := N) ρ T θ r F ∧ Continuous r := by sorry

variable {θ r F} (h : IsEigenQuotient ρ T θ r F) {s : Finset ℕ} {m : ℕ → ℤ} {d : ℕ → ℕ}
  (t : ℕ → σ) [OverGp Γ ℓ] (hρ : ∀ i : ι, IsCrystalline (ρ i))

include h hρ

lemma IsEigenQuotient.isCrystalline : IsCrystalline (matrixRep r) := by sorry

lemma IsEigenQuotient.isKilledBy {f : ℕ} {g : Γ} (hg : IsWeilPair (toGp g) f)
    (h_rel : ∀ (i : ι) (y : Bmax ⊗[ℤ_[ℓ]] V i),
      ∑ k ∈ s,
        m k •
          baseChange Bmax ((T i (t k)).restrictScalars ℤ_[ℓ])
            (linearFrob (ρ i) (g ^ d k) (d k * f) y) = 0) :
    IsKilledBy (matrixRep r) g f (∑ k ∈ s, C (m k * θ (t k)) * X ^ d k) := by sorry

lemma IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero [Fintype ι]
    [∀ i, Module.Finite ℚ_[ℓ] (V i)] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    {a : Gp ℓ} (ha : ∀ x : PadicAlgCl ℓ, γ x = a x)
    (hTρ : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hTT : ∀ (i : ι) (s t : σ), Commute (T i s) (T i t)) (h_jump : jump (matrixRep r) γ u = 0) :
    ∃ c : List σ →₀ PadicAlgCl ℓ,

      (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦ z * (L.map (a ∘ θ)).prod) = 1 ∧

      ∀ (i : ι) (y : ℂ_[ℓ] ⊗[ℤ_[ℓ]] V i),
        HasHodgeTateWeight (ρ i) u y →
        (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦
            z • ((L.map (T i)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y = 0 := by sorry

end New.Variety

end EigenQuotient

section GaloisRep

open Matrix Polynomial New GaloisRep Period Variety Finset Module IsLocalization Submodule
  ellAdicCohom LinearMap Flat Filter IsEigenQuotient ModuleCat.Algebra Int

open scoped NumberField

lemma New.Variety.algebraMap_mem_of_isLocalization {E : Type} [Field E] [NumberField E]
    [Algebra E Ω] {R : Subalgebra (𝓞 E) E} {M : Submonoid (𝓞 E)} [IsLocalization M R]
    {w : FinPlace E} (hM : M ≤ w.asIdeal.primeCompl) {A : ClosurePlace} (hA : IsPlaceOver A w)
    (x : R) :
    algebraMap (CommRingCat.of R) Ω x ∈ A := by sorry

lemma New.Variety.Model.isNullHecke_mul_of_kills_weight {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] {A : ClosurePlace} [place : PadicPlaceEmbedding E A ℓ]
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A) (ε : ℂ ≃+* PadicAlgCl ℓ)
    (hε : ∀ y : E, ε (algebraMap E ℂ y) = place.e (algebraMap E Ω y))
    (T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base)))
    (hT_word : ∀ (n : Set.Iic (X.dimension + X.dimension)) (L : List (SafePlace 𝔑 × ℕ)),
      ∀ b ∈ spanOn ℂ (GUPlus E (Fin a)),
        ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a)) in atTop,
        ∀ {N : Type 2} [AddCommGroup N] [Module ℂ N]
          (Ψ : ((ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]]
            (ellAdicCohom (.of R) Ω n).obj (.op (X.cover i))) →+ N),
          cosetSum (fun q ↦ Ψ (X.legPullback (ellAdicCohom (.of R) Ω n) i q))
              (b * (L.map tauHecke).prod.val) =
            cosetSum (fun q ↦
              Ψ (X.legPullback (ellAdicCohom (.of R) Ω n) i q ∘ₗ (L.map (T n)).prod)) b)
    {h : ℕ} {c : List (SafePlace 𝔑 × ℕ) →₀ PadicAlgCl ℓ}
    (hc_kill : ∀ (n : Set.Iic (X.dimension + X.dimension))
      (y : TensorProduct ℤ_[ℓ] ℂ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
      HasHodgeTateWeight (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) h y →
        (c.sum fun (L : List (SafePlace 𝔑 × ℕ)) (z : PadicAlgCl ℓ) ↦
          z • ((L.map (T n)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y = 0)
    (b : heckeAlgebra (Fin a) ℂ 𝔑) :
    IsNullHecke ν h (b * ∑ L ∈ c.support, ε.symm (c L) • (L.map tauHecke).prod) := by sorry

open scoped Classical in

lemma New.Variety.Model.jumpsRelAt_of_isEigenQuotient {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ) (J : Multiset ℤ)
    (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight a ν θ h) {A : ClosurePlace}
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT : ∀ n : Set.Iic (X.dimension + X.dimension),
      X.IsHeckeAction (ellAdicCohom (.of R) Ω n) l (T n))
    (hT_gal : ∀ (n : Set.Iic (X.dimension + X.dimension)) (s : SafePlace 𝔑 × ℕ) (g : Gal(Ω/E)),
      Commute (T n s) (galoisAction (.of R) Ω Gal(Ω/E) X.base n g))
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F)
    (h_crys : ∀ [PadicPlaceEmbedding E A ℓ] (n : ℕ),
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n)) :
    JumpsRelAt r A OccursIn (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) := by sorry

lemma New.Variety.Model.aeval_heckePoly_eq_zero_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : (ellAdicCohom (.of R) Ω n).obj (.op X.base)),
      ((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom (T n (w, j) x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          ((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦ galoisAction (.of R) Ω Gal(Ω/E) X.base n) T
        (ιℓ ∘ ↿θ) r F)
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) (hℓ : A.valuation ℓ = 1) :
    Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
      (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) = 0 := by sorry

lemma New.Variety.Model.isKilledBy_heckePoly_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull_cris : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : TensorProduct ℤ_[ℓ] Bmax ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
      (((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom.restrictScalars ℤ_[ℓ]).baseChange
          Bmax (((T n (w, j)).restrictScalars ℤ_[ℓ]).baseChange Bmax x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          (((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom.restrictScalars
              ℤ_[ℓ]).baseChange Bmax x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F)
    (h_crys : ∀ [PadicPlaceEmbedding E A ℓ] (n : ℕ),
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n))
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) [place : PadicPlaceEmbedding E A ℓ]
    {hs' : s ∈ decompGroup Gal(Ω/E) A} {k : ℕ} (h_weil : IsWeilPair (place.toGp ⟨s, hs'⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs'⟩ k (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) := by sorry

open scoped Classical in

lemma New.Variety.Model.exists_galois_rep {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] (M : Submonoid (𝓞 E))
    (hM : ∀ w : FinPlace E, IsSafe 𝔑 w → M ≤ w.asIdeal.primeCompl) [IsLocalization M R]
    [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ) (J : Multiset ℤ) (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight a ν θ h) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ w : SafePlace 𝔑,
        IsSphericalAbove ρ.rep OccursIn
          (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) w.val.val
          (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) := by sorry

end GaloisRep
