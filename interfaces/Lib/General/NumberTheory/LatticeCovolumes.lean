import Lib.Adelic.Reduction.MinkowskiTheorems
import Lib.Shimura.Uniformisation.AdelicFrames

namespace New

section LatticeComplement

open Matrix Fintype AddSubgroup Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in

lemma Filling.submoduleIndex_dvd_of_le (hD : D ≤ K.comap P) (hK' : K' ≤ M.map P ⊔ K) :
    submoduleIndex K K' ∣ submoduleIndex D M := by sorry

lemma ne_zero_and_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : a ≠ 0 ∧ a ≤ b := by sorry

omit [DecidableEq π] in

lemma fromRows_mul_fromCols_eq_one {P : Matrix σ π A} {Q : Matrix π σ A} {n : Matrix π τ A}
    {l : Matrix τ π A} (hPQ : P * Q = 1) (hPn : P * n = 0) (hln : l * n = 1) :
    fromRows P (l - l * Q * P) * fromCols Q n = 1 := by sorry

lemma exists_mulVec_eq_of_orthogonal [Fintype τ] [StarRing A] {J : GL π A} {F : Matrix π σ A}
    {n : Matrix π τ A} (h_herm : J.valᴴ = J.val) (hF : HasLeftInv F) (hn : HasLeftInv n)
    (hFn : Fᴴ * J.val * n = 0) (hπ : card π = card σ + card τ) {v : π → A}
    (hv : nᴴ *ᵥ J.val *ᵥ v = 0) :
    ∃ w : σ → A, F *ᵥ w = v := by sorry

variable [Fintype τ]

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include ad

lemma genIndex_det_conj [PolishSpace A] :
    genIndex (Jᴴ * H * J).det = genIndex H.det * genIndex J.det ^ 2 := by sorry

lemma genIndex_det_conj_of_isIntMatrix [PolishSpace A] (hn : IsIntMatrix R n) (hl : IsIntMatrix R l)
    (hln : l * n = 1) (hnl : n * l = 1) :
    genIndex H.det = genIndex (nᴴ * H * n).det := by sorry

omit [IsTopologicalRing A] [LocallyCompactSpace A] in

lemma exists_isPrimitiveMatrix_mul_fromBlocks (m : Matrix π (σ ⊕ τ) A) (hm : HasLeftInv m) :
    ∃ᵉ (a : GL σ A) (e : GL τ A) (z : Matrix σ τ A),
      IsPrimitiveMatrix R (m * fromBlocks a.val z 0 e.val) := by sorry

omit [IsTopologicalRing A] [LocallyCompactSpace A] in

lemma exists_preimageLattice_eq_colLattice (hm : HasLeftInv m) :
    ∃ a : GL σ A, preimageLattice R m = colLattice R a.val ∧ IsPrimitiveMatrix R (m * a.val) := by sorry

omit [DecidableEq π] ad in

lemma hasLeftInv_of_genIndex_det_ne_zero [DecidableEq ρ] {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    {p : Matrix π ρ A} {c : Aˣ}
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (h_det : genIndex N.det ≠ 0) : HasLeftInv F := by sorry

omit [Fintype π] [DecidableEq π] in

lemma submoduleIndex_intVectors_mul_genIndex_det [PolishSpace A] {a : GL σ A} (hF : IsIntMatrix R F)
    (h_sat : preimageLattice R F = colLattice R a.val) :
    submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.val.det = 1 := by sorry

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] ad in

lemma one_add_fromRows_mul_fromCols_eq [DecidableEq ρ] {u : GL π A} {a : GL σ A}
    {Q : Matrix π σ A} {p : Matrix π ρ A} {c : Aˣ} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    (h_herm : u.1ᴴ = u.1) (hPQ : (F * a.1)ᴴ * u.1 * Q = 1)
    (hN : N = (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)) :
    1 + fromRows ((F * a.1)ᴴ * u.1) (pᴴ * u.1 * (1 - Q * ((F * a.1)ᴴ * u.1))) *
        fromCols (u⁻¹.1 * ((F * a.1)ᴴ * u.1)ᴴ - Q) (c⁻¹ • p) =
      fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) := by sorry

variable [PolishSpace A]

lemma genIndex_det_orthogonal_mul_submoduleIndex_sq [DecidableEq ρ] {J : Matrix π π A}
    {F : Matrix π σ A} {n : Matrix π τ A} (hJ : IsUnimodular R J) (hF : IsIntMatrix R F)
    (hF_inv : HasLeftInv F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ) :
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1)).det := by sorry

lemma Filling.jacobi_perp_discriminant [DecidableEq ρ] {J : Matrix π π A} {F : Matrix π σ A}
    {n : Matrix π τ A} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A} (hJ : IsUnimodular R J)
    (hF : IsIntMatrix R F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ)
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (hFN : HasLeftInv F ∨ genIndex N.det ≠ 0) :

    (∀ u : π → A, nᴴ *ᵥ J *ᵥ u = 0 → ∃ v : σ → A, F *ᵥ v = u) ∧

    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex N.det := by sorry

end LatticeComplement

section Quotient

open Matrix Fintype Sum

variable {A : Type*} {π σ μ : Type} [CommRing A] [StarRing A] {R : Subring A} [Fintype π]
  [Fintype σ] [Fintype μ] [DecidableEq π] [DecidableEq σ] [DecidableEq μ]

omit [DecidableEq π] in

lemma orthogonal_symm {J : Matrix π π A} (hJ : Jᴴ = J) {ρ ρ' : Type} {x : Matrix π ρ A}
    {y : Matrix π ρ' A} (h : xᴴ * J * y = 0) : yᴴ * J * x = 0 := by sorry

variable (R) in

structure IsQuotientBasis (J : Matrix π π A) (ι : Matrix π σ A) (B : Matrix π μ A)
    (q : Matrix μ π A) : Prop where

  isIntMatrix_basis : IsIntMatrix R B

  isIntMatrix_coord : IsIntMatrix R q

  coord_mul_isotropic : q * ι = 0

  coord_mul_basis : q * B = 1

  basis_orthogonal : ιᴴ * J * B = 0

  exists_eq_add : ∃ l : Matrix σ π A, IsIntMatrix R l ∧
    ∀ {ρ : Type} {x : Matrix π ρ A}, ιᴴ * J * x = 0 → x = ι * (l * x) + B * (q * x)

namespace IsQuotientBasis

variable {J : Matrix π π A} {ι : Matrix π σ A} {B : Matrix π μ A} {q : Matrix μ π A}
  {ρ ρ' : Type} {x : Matrix π ρ A} {y : Matrix π ρ' A}

omit [DecidableEq π] [DecidableEq σ] in

lemma mul_basis_mul_coord (h : IsQuotientBasis R J ι B q) (hx : xᴴ * J * ι = 0)
    (hy : ιᴴ * J * y = 0) : xᴴ * J * B * (q * y) = xᴴ * J * y := by sorry

omit [DecidableEq π] [DecidableEq σ] in

lemma gram_coord (h : IsQuotientBasis R J ι B q) (hJ : Jᴴ = J) (hx : ιᴴ * J * x = 0)
    (hy : ιᴴ * J * y = 0) : (q * x)ᴴ * (Bᴴ * J * B) * (q * y) = xᴴ * J * y := by sorry

omit [DecidableEq σ] in

lemma isUnimodular [IsStarStable R] (h : IsQuotientBasis R J ι B q) (hJ : IsUnimodular R J) :
    IsUnimodular R (Bᴴ * J * B) := by sorry

end IsQuotientBasis

lemma exists_isQuotientBasis [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
    [PolishSpace A] [IsAdelic R] {J : Matrix π π A} (hJ : IsUnimodular R J) {ι₀ : Matrix π σ A}
    {y : Matrix π μ A} (h_inv : HasLeftInv (fromCols ι₀ y)) (h_orth : ι₀ᴴ * J * fromCols ι₀ y = 0)
    (h_card : card π = card (σ ⊕ μ) + card σ) :
    ∃ (a : GL σ A) (B : Matrix π μ A) (q : Matrix μ π A),
      IsIntMatrix R (ι₀ * a.val) ∧ IsQuotientBasis R J (ι₀ * a.val) B q := by sorry

end Quotient

section FundamentalDomains

open NumberField MeasureTheory Matrix Finset Variety ZSpan MeasurableEquiv mixedEmbedding

variable {E n : Type _} [Field E] [CMType E] [Fintype n]

lemma existsUnique_mul_toRealVectors_add_mem [DecidableEq n] {t : RealVectors E n} (ht : IsUnit t)
    {m : GL n (𝔸f E)} {F : Set (RealVectors E n)}
    (h_fund : ∀ x : RealVectors E n,
      ∃! l : classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft ht.unit), l.val + x ∈ F)
    (z : RealVectors E n) (w : AdelicTorsion E n) :
    ∃! y : n → E, t * toRealVectors y + z ∈ F ∧ frameTorsionClass m⁻¹ y = w := by sorry

lemma exists_fundamental_domain_classLattice [DecidableEq n] (t : RealVectors E n) (ht : IsUnit t)
    (m : GL n (𝔸f E)) :
    ∃ F : Set (RealVectors E n),
      MeasurableSet F ∧

      volume.real F =
        (∏ w : InfinitePlace E, ‖∏ j : n, t j w‖ ^ 2) / genIndex m.val.det /
          volÔ E ^ Fintype.card n ∧

      ∀ x : RealVectors E n, ∃! l : classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft ht.unit),
        l.val + x ∈ F := by sorry

lemma Filling.existsUnique_mul_mem_box {G ι : Type*} [Group G] [Fintype ι] {V : ι → Type*}
    [∀ i : ι, AddGroup (V i)] (deg : ι → ℕ) (c : G → ∀ i : ι, V i) (h_inj : c.Injective)
    (Γ : Subgroup G) (L : ∀ i : ι, AddSubmonoid (V i)) (F : ∀ i : ι, Set (V i))
    (hF : ∀ (i : ι) (v : V i), ∃! l : L i, l.val + v ∈ F i)
    (h_onto : ∀ i : ι, ∀ l ∈ L i, ∃ γ : Γ, c γ i = l ∧ ∀ j ≠ i, deg j ≤ deg i → c γ j = c 1 j)
    (h_mem : ∀ (γ : Γ) (i : ι), (∀ j : ι, deg j < deg i → c γ j = c 1 j) → c γ i ∈ L i)
    (h_transl : ∀ (γ : Γ) (i : ι),
      (∀ j : ι, deg j < deg i → c γ j = c 1 j) → ∀ x : G, c (x * γ) i = c γ i + c x i)
    (x : G) :
    ∃! γ : Γ, c (x * γ) ∈ Set.univ.pi F := by sorry

noncomputable def Filling.imSkewLattice (t : InfinitePlace E → ℝ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjoint (𝓞 E)).map
    (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (Φ v s.val).im)
      (by simp [funext_iff, mul_add]))

lemma Filling.mem_imSkewLattice {t l : InfinitePlace E → ℝ} :
    l ∈ imSkewLattice t ↔
      ∃ s : 𝓞 E, star s = -s ∧ (fun v : InfinitePlace E ↦ t v * (Φ v s.val).im) = l := by sorry

lemma Filling.mem_imSkewLattice_iff_exists_real {t : InfinitePlace E → ℝ} {ι : 𝓞 E}
    (hι_sq : ι * ι = -1) (hι_star : star ι = -ι) (h_re : ∀ v : InfinitePlace E, (Φ v ι.val).re = 0)
    (l : InfinitePlace E → ℝ) :
    l ∈ imSkewLattice t ↔ ∃ a : 𝓞 (maximalRealSubfield E),
      (fun v : InfinitePlace E ↦ t v * ((Φ v ι.val).im * (Φ v a.val.val).re)) = l := by sorry

lemma Filling.exists_fundamental_domain_im_skew [HasPrimitiveRoot5040 E] (t : InfinitePlace E → ℝ)
    (ht : ∀ v : InfinitePlace E, t v ≠ 0) :
    ∃ F : Set (InfinitePlace E → ℝ),
      MeasurableSet F ∧

      volume.real F = (∏ v : InfinitePlace E, |t v|) * √√|NumberField.discr E| ∧

      ∀ x : InfinitePlace E → ℝ, ∃! l : imSkewLattice t, l.val + x ∈ F := by sorry

end FundamentalDomains

section IntegralLattice

open MeasureTheory Matrix Module Fintype ZSpan

lemma volume_fundamentalDomain_pi_basis {ι : Type*} [Fintype ι] {σ V : ι → Type*}
    [∀ i : ι, NormedAddCommGroup (V i)] [∀ i : ι, NormedSpace ℝ (V i)]
    [∀ i : ι, MeasureSpace (V i)] [∀ i : ι, SigmaFinite (volume : Measure (V i))]
    (b : ∀ i : ι, Basis (σ i) ℝ (V i)) (hb : ∀ i : ι, volume (fundamentalDomain (b i)) = 1) :
    volume (fundamentalDomain (Pi.basis b)) = 1 := by sorry

lemma volume_fundamentalDomain_basisOneI : volume (fundamentalDomain Complex.basisOneI) = 1 := by sorry

lemma exists_isAddFundamentalDomain_of_integral {V σ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] [Fintype σ] (e : Basis σ ℝ V) (he : μ (fundamentalDomain e) = 1)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (h_int : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, ∑ s : σ, e.repr x s * e.repr y s = n) :
    ∃ D : Set V, MeasurableSet D ∧ IsAddFundamentalDomain L D μ ∧ 1 ≤ μ D ∧ μ D ≠ ⊤ := by sorry

end IntegralLattice

end New
