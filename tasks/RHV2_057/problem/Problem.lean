import Lib.General.LinearAlgebra.Eigenvalues

namespace New

open Matrix Algebra Submodule Polynomial MonoidAlgebra Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

@[simps!]
def blockFlattenAlgEquiv (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N (Matrix σ σ L) ≃ₐ[R] Matrix (N × σ) (N × σ) L :=
  { compRingEquiv N σ L with
    commutes' _ := comp_diagonal_diagonal _ }

lemma amitsur_charpoly_comp_coeff_mem_range (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range) (P : Matrix N N Λ)
    (k : ℕ) :
    (Matrix.comp N N σ σ L (P.map ρ)).charpoly.coeff k ∈ (algebraMap R L).range := by sorry

lemma Selmer.exists_adjugate_polynomial (ρ : Λ →ₐ[R] Matrix σ σ L)
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range)
    (B : Matrix N N Λ[X]) :
    ∃ (P : R[X]) (B' : Matrix N N Λ[X]),
      algebraMap R L (P.eval 0) = (comp N N σ σ L (B.map fun p : Λ[X] ↦ ρ (p.coeff 0))).det ∧
      ∀ (i j : N) (m : ℕ), ρ (((B' * B) i j).coeff m) =
        ρ (((diagonal fun _ : N ↦ P.map (algebraMap R Λ)) i j).coeff m) := by sorry

lemma Selmer.mul_aeval_eq_zero_of_adjugate {Q : Type*} [Ring Q] (π : Λ →+* Q) (y : N → Λ)
    (ρ₀ : Λ) (B B₁ : Matrix N N Λ) (h_kill : ∀ i : N, π ((B *ᵥ y) i) = π ((B₁ *ᵥ y) i * ρ₀))
    (P : R[X]) (B' : Matrix N N Λ[X])
    (h_adj : ∀ (i j : N) (m : ℕ), π (((B' * (B.map C - (X : Λ[X]) • B₁.map C)) i j).coeff m) =
      π (((diagonal fun _ : N ↦ P.map (algebraMap R Λ)) i j).coeff m))
    (i : N) :
    π (y i * aeval ρ₀ P) = 0 := by sorry

lemma Selmer.exists_ribet_polynomial [Nonempty σ] (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ_span : span R {w : Λ | ∀ k : ℕ, (ρ w).charpoly.coeff k ∈ (algebraMap R L).range} = ⊤)
    (𝔞 : TwoSidedIdeal Λ) (hρ_ker : ∀ w : Λ, ρ w = 0 → w ∈ 𝔞) (y : N → Λ) (ρ₀ : Λ)
    (B : Matrix N N Λ)
    (hB : ∀ i : N, ∃ a ∈ 𝔞, ∃ z ∈ span Λ (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ P : R[X],
      algebraMap R L (P.eval 0) = (comp N N σ σ L (B.map ρ)).det ∧
      (∀ z ∈ span Λ (Set.range y), z * aeval ρ₀ P ∈ 𝔞) ∧
      (∀ ρ₁ : Λ, (ρ (ρ₁ * aeval ρ₀ P)).trace ∈ (algebraMap R L).range) ∧
      ∀ (ρ₁ : Λ) (δ : R), (∃ z ∈ span Λ (Set.range y), ρ z = algebraMap R (Matrix σ σ L) δ) →
        ∃ a ∈ 𝔞, algebraMap R L δ * (ρ (ρ₁ * aeval ρ₀ P)).trace = (ρ a).trace := by sorry

lemma exists_family_algHom_charpoly_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O)
    (κ : O →+* S) (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S) :
    ∃ ρ : S[G] →ₐ[S] Matrix σ σ (Y → L),

      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧

      ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range := by sorry

lemma Selmer.det_comp_map_eq_mul_prod {R A ι r : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {t : ℕ} (blockEquiv : r ⊕ Fin t ≃ σ) {χ : A → Matrix σ σ R}
    {ψ : A → Matrix r r R} {η : Fin t → A → R}
    (hχ : ∀ c : A, χ c = reindex blockEquiv blockEquiv
      (fromBlocks (ψ c) 0 0 (diagonal fun e : Fin t ↦ η e c)))
    (M : Matrix ι ι A) :
    (Matrix.comp ι ι σ σ R (M.map χ)).det =
      (Matrix.comp ι ι r r R (M.map ψ)).det * ∏ e : Fin t, (M.map (η e)).det := by sorry

lemma Selmer.det_mem_of_coeff_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ S := by sorry

def Selmer.traceIdeal (ρ : Λ →ₐ[R] Matrix σ σ L) (𝒥 : Submodule R L) : TwoSidedIdeal Λ :=
  .mk' {w | ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥}
    (fun s ↦ by simp)
    (fun hw hw' s ↦ by simpa [add_mul] using add_mem (hw s) (hw' s))
    (fun hw s ↦ by simpa [neg_mul] using neg_mem (hw s))
    (fun {w w'} hw' s ↦ by simpa [mul_assoc, trace_mul_comm (ρ w)] using hw' (s * w))
    (fun {w w'} hw s ↦ by simpa [mul_assoc] using hw (w' * s))

lemma Selmer.mem_traceIdeal {ρ : Λ →ₐ[R] Matrix σ σ L} {𝒥 : Submodule R L} {w : Λ} :
    w ∈ Selmer.traceIdeal ρ 𝒥 ↔ ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥 := by sorry

lemma Selmer.trace_mul_mem_of_mem_span (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
    (𝒥 : Submodule S (Y → L)) {r : O[G]}
    (hr : r ∈ span O[G] {w : O[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥})
    (b : S[G]) :
    (ρ (b * mapRingHom G κ r)).trace ∈ 𝒥 := by sorry

lemma Selmer.trace_mul_aeval_apply (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L)) (ρ₀ ρ₁ : S[G]) (P : S[X])
    (x : Y) (h_zero : ∀ i j : σ, ρ (ρ₁ * ρ₀) i j x = 0) :
    (ρ (ρ₁ * aeval ρ₀ P)).trace x = (P.coeff 0 : Y → L) x * (ρ ρ₁).trace x := by sorry

lemma Selmer.exists_mul_eq_algebraMap_det (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
    (h_charpoly : ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range)
    (w : O[G]) :
    ∃ D : S, ((D : Y → L) = fun x : Y ↦ algebraMap O L (u x w).det) ∧
      ∃ v : S[G], ρ (v * mapRingHom G κ w) = algebraMap S (Matrix σ σ (Y → L)) D := by sorry

lemma Selmer.map_mem_span_range {A B ι : Type*} [Ring A] [Ring B] [Fintype ι] (f : A →+* B)
    (y : ι → A) {w : A} (hw : w ∈ span A (Set.range y)) :
    f w ∈ span B (Set.range (f ∘ y)) := by sorry

lemma Selmer.map_mul_eq_zero_of_blocks {A r : Type*} [Ring A] [Algebra O A] [Fintype r]
    [DecidableEq r] {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (χ : A →ₐ[O] Matrix σ σ O)
    (ψ : A →ₐ[O] Matrix r r O) (η : Fin t → A →ₐ[O] O)
    (hχ : ∀ w : A, χ w = reindex blockEquiv blockEquiv
      (fromBlocks (ψ w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    {ρ₀ ρ₁ : A} {μ₀ : O} (hψ₁ : ψ ρ₁ = 0) (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    χ (ρ₁ * ρ₀) = 0 := by sorry

lemma Selmer.exists_ribet_element_of_tied_rows {r : Type*} [Fintype r] [DecidableEq r] {t : ℕ}
    [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : S,
      (∀ w ∈ span O[G] (Set.range y),
        (f : Y → L) * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → L) x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) := by sorry

end New
