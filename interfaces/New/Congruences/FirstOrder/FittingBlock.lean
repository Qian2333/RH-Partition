import Lib.General.Algebra.BlockFittingBound
import New.Congruences.LocalLoss.Basic

namespace New.Selmer

open Submodule Finset IsDiscreteValuationRing fittingIdeal MvPolynomial

variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] [Fintype n]
  {s : Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

def HasTriangleCost {B : Type*} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B))
    (τ τ' φ φ' : J → G) (I : Finset J) (C : O) (b : ℕ∞) : Prop :=
  ∃ L : Set G,

    (∀ j ∈ I, ∀ c ∈ Z ⊓ Submodule.pi L ⊥,
      (∀ i < j, c (τ i) = c (τ' i) ∧ (i ∈ I → c (φ i) = c (φ' i))) →
      C • c (τ j) = C • c (τ' j)) ∧

    ∀ S ≤ Z ⊓ Submodule.pi L ⊥,
      (∀ c ∈ S, (∀ j : J, c (τ j) = 0 ∧ c (τ' j) = 0) ∧ ∀ j ∈ I, c (φ j) = c (φ' j)) →
      relLength Z (Submodule.pi L ⊥) + relLength S (torsionBy O (G → B) C) ≤ b

omit [LinearOrder J] in

lemma exists_mem_fittingIdeal_addVal_constantCoeff_le [DecidableEq G] [Finite J] {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} (C : O) (hp : p ≠ 0)
    (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ T) :
    ∃ d ∈ fittingIdeal T, addVal O (constantCoeff d) ≤
      relLength (formsMod Φ z (T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤) p)
        (torsionBy O (G → Unit → QuotSpan p) C) + #s * addVal O C := by sorry

lemma smul_X_smul_mem_of_forall_form {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p C : O} {τ τ' φ φ' : J → G} {j : J}
    (hp : p ≠ 0) (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_tie : ∀ i : J, Φ (z (τ i) - z (τ' i)) - X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_lt : ∀ i < j, X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_form : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃v : n → O⦄, Φ v ∈ T → Ψ v = 0) →
      (∀ i < j, Ψ (z (τ i)) = Ψ (z (τ' i))) → C • Ψ (z (τ j)) = C • Ψ (z (τ' j))) :
    (C • X (R := O) j) • Φ (z (φ j) - z (φ' j)) ∈ T := by sorry

lemma exists_mul_prod_X_mem_fittingIdeal [DecidableEq G] [Finite J] {z : G → n → O}
    {N : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} {τ τ' φ φ' : J → G}
    {C : O} {I : Finset J} {b : ℕ∞} (hp : p ≠ 0)
    (h_cost : HasTriangleCost (formsMod Φ z N p) τ τ' φ φ' I C b)
    (hN_smul_p : ∀ v : n → O, Φ (p • v) ∈ N)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ N)
    (hτ : ∀ j : J, Φ (z (τ j)) - X (R := O) j • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j : J, Φ (z (τ' j)) - X (R := O) j • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v : s → MvPolynomial J O, X (R := O) i • v ∈ N) :
    ∃ F : MvPolynomial J O,
      addVal O (constantCoeff F) ≤ b + (#I + #s) * addVal O C ∧
      F * ∏ j ∈ I, X j ∈ fittingIdeal N := by sorry

end New.Selmer

section RibetFirstOrder

namespace New.Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice
open Finsupp (linearCombination)
open MvPolynomial hiding X C aeval eval funext comap ext

section Definitions

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  {S : Subalgebra O (Y → MvPolynomial J L)}

structure IsTraceIdeal (𝒥 : Submodule S (Y → MvPolynomial J L)) {A : Type*} {K : Sort*}
    [CommRing A] [Algebra O A] [Algebra A L] (u : Y → G → Matrix σ σ A) (p : O) (τ φ : K → G)
    (k : K → J) (ε : J → O[X]) : Prop where

  X_mem (j : J) : (fun _ : Y ↦ MvPolynomial.X j) ∈ S

  charpoly_coeff_mem (g : G) (n : ℕ) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L ((u x g).charpoly.coeff n))) ∈ S

  smul_trace_mem (g : G) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L (p • (u x g).trace))) ∈ 𝒥

  trace_relation_mem (g : G) (i : K) :
    (fun x : Y ↦
      MvPolynomial.C (algebraMap A L ((u x (τ i) - 1) * u x g).trace) -
        MvPolynomial.X (k i) *
          MvPolynomial.C
            (algebraMap A L (((X - 1) * ε (k i)).aeval (u x (φ i)) * u x g).trace)) ∈ 𝒥

variable [Group G] (u : Y → G →* Matrix σ σ O) (𝒥 : Submodule S (Y → MvPolynomial J L))

noncomputable def ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r]
    (ρ : G →* Matrix r r O) (B : Type) [AddCommGroup B] [Module O B] (T : Set G) (γ : G) :
    Submodule O (G → r → B) :=
  ribetCocyclesIn u ρ B ⊓ Submodule.pi T ⊥ ⊓ (LinearMap.proj γ).ker

lemma mem_ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r] {ρ : G →* Matrix r r O}
    {B : Type} [AddCommGroup B] [Module O B] {T : Set G} {γ : G} {c : G → r → B} :
    c ∈ ribetCocyclesVanishingOn u ρ B T γ ↔
      c ∈ ribetCocyclesIn u ρ B ∧ (∀ g ∈ T, c g = 0) ∧ c γ = 0 := by sorry

noncomputable abbrev rankOneRep (χ : G →* O) : G →* Matrix Unit Unit O :=
  (scalar Unit).toMonoidHom.comp χ

def IsCharacterCocycle (χ : G →* O) (δ : W → G) (γ a : G) {p : O} (c : G → Unit → QuotSpan p) :
    Prop :=

  c ∈ ribetCocycles u (rankOneRep χ) p ∧

  (∀ v : W, c (δ v) = 0) ∧

  (c γ = 0 → ∀ g : G, (χ g - 1) • c a = 0)

def IsDetectedBy {B : Type*} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B))
    (s : Finset G) : Prop :=
  ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0

def IsCommonRibetElement [Fintype J] {I : Type*} (β : I → Y → L) {𝓧 : Set Y} (π : 𝓧) (c : L) :
    Prop :=
  (∀ i : I, (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ S) ∧
  (∀ (i : I) (x : 𝓧), β i x = 0) ∧
  ∃ f : S,

    (∀ i : I, f.1 * (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ 𝒥) ∧

    (∀ x : 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.1 x).coeff d = 0) ∧

    (f.1 π).coeff (∑ j : J, Finsupp.single j 1) = c

end Definitions

attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

lemma exists_common_unit_row {Λ A E ι κ : Type} [CommRing Λ] [Ring A] [Algebra Λ A] [Fintype E]
    [Fintype κ] [DecidableEq κ] (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (h_unit : ∀ (e : E) (i : κ), ∃ w ∈ N, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ (e : E) (j : κ), η e (w (c j)) = if j = i then 1 else 0 := by sorry

lemma exists_rows_det_eq_pow_mul_det {Λ R E ι₀ ι : Type} [CommRing Λ] [Ring R] [Algebra Λ R]
    [Fintype E] [DecidableEq E] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
    (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) (N : Submodule R (ι₀ ⊕ ι → R))
    (h_gen : ∀ (e : E) (i : ι₀), ∃ w ∈ N, ∀ j : ι₀, χ e (w (.inl j)) = if j = i then 1 else 0)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∃ w ∈ N,
      (∀ j : ι₀, χ e (w (.inl j)) = 0) ∧ ∀ i : ι, χ e (w (.inr i)) = B e l i) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ k : ι₀ ⊕ ι, M k ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by sorry

lemma exists_relations_det_eq_pow_mul_det {Λ R C E ι₀ ι : Type} [CommRing Λ] [Ring R]
    [Algebra Λ R] [AddCommGroup C] [Module R C] [Fintype E] [DecidableEq E] [Fintype ι₀]
    [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) {y : ι₀ ⊕ ι → C}
    (hy : Submodule.span R (Set.range y) = ⊤)
    (h_gen : ∀ e : E, Submodule.span R (Set.range (y ∘ Sum.inr)) ⊔ RingHom.ker (χ e) • ⊤ = ⊤)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∑ i : ι, algebraMap Λ R (B e l i) • y (.inr i) ∈
      RingHom.ker (χ e) • (⊤ : Submodule R C)) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ l : ι₀ ⊕ ι, ∑ k : ι₀ ⊕ ι, M l k • y k = 0) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by sorry

lemma exists_forall_eq_one_and_forall_eq_zero {Λ A B E I : Type} [CommRing Λ] [Ring A] [Ring B]
    [Algebra Λ A] [Algebra Λ B] [Fintype I] (η : E → A →ₐ[Λ] Λ) (ψ : I → A →ₐ[Λ] B)
    (h_each : ∀ x : I, ∃ k : A, (∀ e : E, η e k = 1) ∧ ψ x k = 0) :
    ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x : I, ψ x k = 0 := by sorry

lemma exists_apply_eq_ite_of_prod_dvd {Λ A E : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype E] [DecidableEq E] (η : E → A →ₐ[Λ] Λ) (a : A) {e : E} {c : Λ}
    (hc : ∏ k ∈ ({e}ᶜ : Finset E), (η e a - η k a) ∣ c) :
    ∃ q : A, ∀ e' : E, η e' q = if e' = e then c else 0 := by sorry

lemma exists_sum_mul_det_of_mem_fittingIdeal_map {R ι M : Type} [CommRing R] [Fintype ι]
    [DecidableEq ι] [AddCommGroup M] [Module R M] {N : Submodule R M} {f : M →ₗ[R] ι → R} {d : R}
    (hd : d ∈ fittingIdeal (N.map f)) :
    ∃ (l : ℕ) (w : Fin l → R) (B : Fin l → Matrix ι ι R) (B' : Fin l → ι → M),
      (∀ (i : Fin l) (j : ι), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : ι), f (B' i j) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by sorry

noncomputable abbrev nonDivisorIdeal (O J : Type) [CommRing O] [Fintype J] :
    Ideal (MvPolynomial J O) :=
  restrictSupportIdeal O (Set.Iic (∑ j : J, Finsupp.single j 1))ᶜ (isLowerSet_Iic _).compl

lemma mem_nonDivisorIdeal [Fintype J] {f : MvPolynomial J O} :
    f ∈ nonDivisorIdeal O J ↔ ∀ d ∈ f.support, ¬d ≤ ∑ j : J, Finsupp.single j 1 := by sorry

lemma X_mem_colon_nonDivisorIdeal [Fintype J] {t : ℕ} {ty : J → Fin t} {i : J} {e : Fin t}
    (h_lt : ty i < e) :
    MvPolynomial.X i ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} := by sorry

lemma coeff_mul_prod_of_mem_colon [Fintype J] [LinearOrder J] {t : ℕ} (ty : J →o Fin t)
    {d ζ Γ : Fin t → MvPolynomial J O}
    (hζ : ∀ e : Fin t, ζ e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j})
    (hdζ : ∀ e : Fin t, d e + ζ e = Γ e * ∏ j : J with ty j = e, MvPolynomial.X j)
    (F : MvPolynomial J O) {i : J →₀ ℕ} (hi : i ≤ ∑ j : J, Finsupp.single j 1) :
    (F * ∏ e : Fin t, d e).coeff i =
      if ∑ j : J, Finsupp.single j 1 = i then constantCoeff (F * ∏ e : Fin t, Γ e) else 0 := by sorry

lemma exists_mem_span_add_mul_eq_add_mul {S : Subalgebra O (Y → MvPolynomial J L)}
    (𝒥 : Submodule S (Y → MvPolynomial J L)) {Λ ι : Type} [CommRing Λ]
    [Algebra Λ (MvPolynomial J L)] (χ : Y → Λ[G] →ₐ[Λ] Matrix σ σ Λ) (η₀ : Λ[G] →ₐ[Λ] Λ)
    (hη₀ : ∀ g : G, η₀ (.single g 1) = 1) (y : ι → Λ[G])
    (hy : ∀ g : G, ∃ m ∈ span Λ[G] (Set.range y), ∀ x : Y, χ x (.single g 1) = χ x m + 1)
    (ρ₀ : Λ[G]) {b m : Λ[G]}
    (hb : b ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥})
    (hm : η₀ m = 0) :
    ∃ b' ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥},
      ∃ m' ∈ span Λ[G] (Set.range y), b + m * ρ₀ = b' + m' * ρ₀ := by sorry

lemma exists_block_rows (u : Y → G →* Matrix σ σ O) [DVR O] {r ι A K : Type} [Fintype r]
    [DecidableEq r] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A]
    (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤) (ψ₀ : A →ₐ[O] Matrix r r O)
    (ofGroup : G →* A) (hψ₀ : ∀ g : G, ψ₀ (ofGroup g) = ρ g) (v : (ι → O) →ₗ[O] ι → A)
    (hψ₀v : ∀ (m : ι → O) (j : ι), ψ₀ (v m j) = m j • 1) (gen : ι → G) (z : G → ι → O)
    (N : Submodule A (ι → A)) (τ : K → G) (γ : G) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀)
    (h_cocycle : ∀ g h : G, v (z (g * h) - z g) - ofGroup g • v (z h) ∈ N)
    (h_gen : ∀ i : ι, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      v (linearCombination O z θ) ∈ N)
    (h_τ : ∀ k : K, ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z (τ k)) j))
    (h_γ : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z γ) j)) :
    ∃ B₀ : Matrix ι ι A,
      (∀ i : ι, B₀ i ∈ N) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map ψ₀)).det ≤ b₀ := by sorry

lemma isCharacterCocycle_of_mem_formsMod [DVR O] {n ι R : Type} [CommRing R] [Algebra O R]
    (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) {p : O} (ξ : G →* O)
    (δ : W → G) (a γ : G) (c₁ : O) (h_cocycle : ∀ g h : G, Φ (z (g * h) - z g - ξ g • z h) ∈ N)
    (h_δ : ∀ w : W, Φ (z (δ w)) ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      Φ (linearCombination O z θ) ∈ N)
    (h_fix : ∀ g : G, Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ N) :
    ∀ c ∈ formsMod Φ z N p, IsCharacterCocycle u ξ δ γ a c := by sorry

lemma exists_unit_row {O G : Type} [CommRing O] [DVR O] {Λ A W S₀ : Type} [CommRing Λ]
    [Algebra O Λ] [Ring A] [Algebra Λ A] [Algebra O A] [IsScalarTower O Λ A] [Fintype W]
    [DecidableEq W] [Fintype S₀] [DecidableEq S₀] [DecidableEq G] {s : Finset G} (η : A →ₐ[Λ] Λ)
    (N : Submodule A (W ⊕ S₀ ⊕ s → A)) (v : (W ⊕ S₀ ⊕ s → O) →ₗ[O] W ⊕ S₀ ⊕ s → A)
    (gen : W ⊕ S₀ ⊕ s → G) (z : G → W ⊕ S₀ ⊕ s → O) {p : O} (hp : p ≠ 0)
    (h_p : ∀ w : W ⊕ S₀ ⊕ s → A, p • w ∈ N)
    (h_gen : ∀ i : W ⊕ S₀ ⊕ s, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_gen_s : ∀ j : s, gen (inr (inr j)) = j)
    (E : (W ⊕ S₀ ⊕ s → A) →ₗ[Λ] S₀ → Λ)
    (hE : ∀ (w : W ⊕ S₀ ⊕ s → A) (j : S₀), E w j = η (w (inr (inl j))))
    (h_detect :
      IsDetectedBy (formsMod (E.restrictScalars O ∘ₗ v) z ((N.restrictScalars Λ).map E) p) s)
    (i : S₀) :
    ∃ w ∈ N, ∀ j : S₀, η (w (inr (inl j))) = if j = i then 1 else 0 := by sorry

lemma exists_row_apply_eq_zero {Λ A W S₀ S : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype S₀] [DecidableEq S₀] [Fintype S] [DecidableEq S] (η : A →ₐ[Λ] Λ)
    {N : Submodule A (W ⊕ S₀ ⊕ S → A)} {ν : S₀ → W ⊕ S₀ ⊕ S → A} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, η (ν i (inr (inl j))) = if j = i then 1 else 0)
    {w : W ⊕ S₀ ⊕ S → A} (hw : w ∈ N) :
    ∃ w' ∈ N,
      (∀ i : S₀, η (w' (inr (inl i))) = 0) ∧
      (fun j : S ↦ η (w' (inr (inr j)))) =
        vecMulLinear
          (fromRows (-of fun (i : S₀) (j : S) ↦ η (ν i (inr (inr j)))) (1 : Matrix S S Λ))
          fun l : S₀ ⊕ S ↦ η (w (inr l)) := by sorry

end SmallLemmas

end New.Selmer

end RibetFirstOrder
