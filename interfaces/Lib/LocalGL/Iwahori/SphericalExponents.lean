import Lib.LocalGL.Iwahori.HeckeDegrees

noncomputable section

namespace New

open Matrix Valued Finset Equiv IsLocalRing WithZero Function

attribute [local instance low] Fintype.ofFinite

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {m : Fin N} {x : ρ} {φ : ρ →ₗ[ℂ] ℂ}

lemma exists_v_entry_eq_one_of_mem_intGL {k : GL (Fin N) F} (hk : k ∈ intGL (Fin N) 𝒪[F])
    (m : Fin N) :
    ∃ r : Fin N, v (k⁻¹ m r) = 1 ∧ v (k r m) = 1 := by sorry

open scoped Classical in

lemma sum_by_last_nonzero_coord [CompactSpace 𝒪[F]] (a : Fin N → ℂ) (I : Finset (Fin N)) :
    letI q : ℂ := Nat.card 𝓀[F]
    ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : Fin N with m ≤ j ∧ I ⊆ Iic j,
        q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * a j := by sorry

private lemma permGL_swap_mem_blockParahoric_min {j : Fin N} (hj : m ≤ j) :
    permGL (swap m j) ∈ blockParahoric (F := F) (min m) := by sorry

private lemma mem_blockParahoric_min_of_mem_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) : k ∈ blockParahoric (min m) := by sorry

private lemma v_apply_lt_one_of_mem_blockParahoric_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) {r : Fin N} (hr : r ≠ m) : v (k m r) < 1 := by sorry

private def reduceParahoric (m : Fin N) :
    blockParahoric (F := F) (N := N) (min m) →* GL (Fin N) 𝓀[F] :=
  (intGL.map (residue _)).comp ((blockParahoric (F := F) (N := N) (min m)).inclusion fun _ h ↦ h.1)

private def residueCol (m : Fin N) (p : blockParahoric (F := F) (N := N) (min m)) : Fin N → 𝓀[F] :=
  (reduceParahoric m p).val.col m

private lemma reduceParahoric_mulVec_residueCol (k p : blockParahoric (F := F) (N := N) (min m)) :
    reduceParahoric m k *ᵥ residueCol m p = residueCol m (k * p) := by sorry

private lemma apply_eq_of_residueCol_eq
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    {u t : blockParahoric (F := F) (N := N) (min m)} (h_eq : residueCol m u = residueCol m t) :
    ρ u x = ρ t x := by sorry

private def colVector (m : Fin N) (x : ρ) : (Fin N → 𝓀[F]) → ρ :=
  (residueCol m).extend (fun p ↦ ρ p x) 0

private lemma colVector_residueCol
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (p : blockParahoric (F := F) (N := N) (min m)) :
    colVector m x (residueCol m p) = ρ p x := by sorry

private lemma colVector_eq_zero_of_not_exists {c : Fin N → 𝓀[F]}
    (hc : ¬∃ p : blockParahoric (F := F) (N := N) (min m), residueCol m p = c) :
    colVector m x c = 0 := by sorry

private lemma exists_mem_blockParahoric_updateCol {c : Fin N → 𝒪[F]} {j : Fin N}
    (hc_unit : 1 ≤ v (c j : F)) (hc_below : ∀ r > j, v (c r : F) < 1) :
    ∃ u : GL (Fin N) F, u ∈ blockParahoric (min N) ∧
      u.val = updateCol (1 : Matrix (Fin N) (Fin N) F) j (fun r : Fin N ↦ (c r : F)) := by sorry

open scoped Classical in

private lemma map_colVector_eq_sum
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) (c : Fin N → 𝓀[F]) :
    φ (colVector m x c) =
      ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, φ (ρ (permGL (swap m j)) x) := by sorry

private lemma apply_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (c : Fin N → 𝓀[F]) :
    ρ k (colVector m x c) = colVector m x (reduceParahoric m k *ᵥ c) := by sorry

variable [CompactSpace 𝒪[F]]

open scoped Classical in

private lemma apply_sum_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (I : Finset (Fin N)) (i : Fin N)
    (h_row : ∀ a ∈ I, ∀ r ≠ a, reduceParahoric m k i r = 0) :
    ρ k (∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, colVector m x c) =
      ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I.image (fun _ ↦ i), c s ≠ 0, colVector m x c := by sorry

lemma exists_compactMean_and_swap_eq_sum [IsSmoothRep ρ.ρ]
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) :
    let q : ℂ := Nat.card 𝓀[F]
    let a (j : Fin N) : ℂ :=
      q ^ N * ((1 - q⁻¹) / q ^ j.rev.val) * φ (ρ (permGL (Equiv.swap m j)) x)
    ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),

      φ (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ j ≥ m, a j ∧

      ∀ i ≥ m, φ (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ j > i, a j + a i := by sorry

end New

section HeckeOnLineStabiliser

open Valued WithZero Matrix Subgroup Pi

namespace New.Patching

variable {E : Type*} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {g : GL (Fin N) (LocField w)} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]

lemma exists_clear_first_row (hg : g ∈ blockParahoric (min 1)) :
    ∃ u ∈ proIwahori, ∀ j ≠ (0 : Fin N), (u * g :) 0 j = 0 := by sorry

noncomputable def parahoricEigenspace (f : ℕ → ℕ) (c : GL (Fin N) (LocField w) → ℂ) :
    Submodule ℂ ρ :=
  levelSpace ρ.ρ proIwahori ⊓
    { carrier := {z : ρ | ∀ k ∈ blockParahoric f, ρ k z = c k • z}
      add_mem' := by simp_all
      zero_mem' := by simp
      smul_mem' := by simp_all [smul_comm (c _)] }

lemma conj_diagGL_mulSingle_zero_mem_blockParahoric {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {m : GL (Fin N) (LocField w)} (hm : m ∈ blockParahoric (min 1)) (h_row : ∀ j ≠ 0, m 0 j = 0) :
    (diagGL (mulSingle 0 ϖ))⁻¹ * m * diagGL (mulSingle 0 ϖ) ∈ blockParahoric (min 1) := by sorry

lemma parahoricEigenspace_mem_invtSubmodule {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {χ : LocField w → ℂ} :
    let t : GL (Fin N) (LocField w) := diagGL (mulSingle 0 ϖ)
    parahoricEigenspace ρ (min 1) (χ ∘ fun k : GL (Fin N) (LocField w) ↦ k 0 0) ∈
      (heckeCoset ρ.ρ proIwahori t).invtSubmodule := by sorry

end New.Patching

end HeckeOnLineStabiliser

section SphericalExponent

open WithZero Valued Finset Equiv Pi Function

lemma New.conj_diagGL_mulSingle_mem_blockParahoric {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {m : Fin N} {ϖ : Fˣ} (hϖ : v ϖ.val = exp (-1))
    {p : GL (Fin N) F} (hp : p ∈ blockParahoric (min (m : ℕ)))
    (hp_col : ∀ r ≠ m, v (p r m) < 1) :
    (diagGL (mulSingle m ϖ⁻¹))⁻¹ * p * diagGL (mulSingle m ϖ⁻¹) ∈
      blockParahoric (update (min (m : ℕ)) m N) := by sorry

lemma New.IsExponent.apply_swap_diagGL_mulSingle {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) {m : Fin N} {z : ρ}
    (hz : z ∈ levelSpace ρ.ρ (blockParahoric (update (min (m : ℕ)) m N))) (i : Fin N) :
    l (ρ (permGL (Equiv.swap m i)) (ρ (diagGL (mulSingle m ϖ⁻¹)) z)) =
      (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) := by sorry

lemma New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_invariant : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, l (ρ k z) = l z) {m : Fin N}
    (h_mean_eq_zero : ∀ y : ρ, l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0)
    (j : Fin (N + 1)) (x : ρ)
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (h_swap : ∀ i : Fin N, j ≤ i.castSucc → l (ρ (permGL (Equiv.swap m i)) x) = 0) :
    l x = 0 := by sorry

lemma New.IsExponent.eq_zero_of_eq_zero_on_spherical {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} (hϖ : v ϖ.val = exp (-1))
    (hl : IsExponent ρ (torusChar θ) l)
    (hθ_unit : ∀ y : Fˣ, v y.val = 1 → ∀ i : Fin N, (θ i y).val = 1)
    (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_sph : ∀ y ∈ levelSpace ρ.ρ (intGL (Fin N) 𝒪[F]), l y = 0) :
    l x = 0 := by sorry

end SphericalExponent

end
