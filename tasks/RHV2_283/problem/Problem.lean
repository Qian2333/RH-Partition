import Lib.LocalGL.Iwahori.QuadraticRelation
import Lib.LocalGL.Shintani.LiftingGreenCharacters

section SortedExponents

open Matrix WithZero Valued Equiv Module Units Pi Submodule ComplexOrder Submonoid.LocalizationMap
  Filter.Germ

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

theorem _root_.Fin.rev_val_eq_rev_val_add_one_of_covBy {n : ℕ} {i j : Fin n} (h : i ⋖ j) :
    i.rev.val = j.rev.val + 1 := by sorry

lemma torusChar_comp_swap [CompactSpace 𝒪[F]]
    (θ : Fin N → Fˣ →* ℂˣ) {i j : Fin N} (hcov : i ⋖ j) (t : Fin N → Fˣ) :
    torusChar (θ ∘ Equiv.swap i j) t =
      torusChar θ (t ∘ Equiv.swap i j) * normAbsChar (t i / t j) := by sorry

lemma transvectionGL_apply_diagGL_compactMean [CompactSpace 𝒪[F]]
    {a b : Fin N} {t : Fin N → Fˣ} {c : F} {z : ρ} {h : a ≠ b}
    (hc : transvectionGL h ((t b).val / (t a).val * c) ∈ proIwahori) :
    ρ (transvectionGL h c) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)) =
      ρ (diagGL t) (compactMean ρ.ρ proIwahori z) := by sorry

lemma IsExponent.apply_permGL_swap_diagGL_compactMean [CompactSpace 𝒪[F]] {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l)
    (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus)
    (ht₁ : log (v (t j / t i).val) ≤ 1) (z : ρ) :
    l (ρ (permGL (Equiv.swap i j)) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z))) =
      ξ (t ∘ Equiv.swap i j) * l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by sorry

private def stepTorus (ϖ : Fˣ) (j : Fin N) : Fin N → Fˣ := fun a ↦ if a < j then ϖ else 1

private lemma stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) (j : Fin N) :
    stepTorus ϖ j ∈ dominantTorus := by sorry

omit [Valued F ℤᵐ⁰] in

private lemma stepTorus_comp_swap {i j : Fin N} (hij : i < j) :
    stepTorus ϖ j ∘ Equiv.swap i j = stepTorus ϖ j * mulSingle j ϖ * mulSingle i ϖ⁻¹ := by sorry

private lemma div_stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) {i j : Fin N}
    (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) (h_lt : v (t i).val < v (t j).val) :
    t / stepTorus ϖ j ∈ dominantTorus := by sorry

variable [CompactSpace 𝒪[F]]

private lemma IsExponent.apply_permGL_swap_compactMean_of_forall_transvectionGL
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l) {i j : Fin N} (hcov : i ⋖ j) {z : ρ}
    (hz : ∀ a : F, v a ≤ 1 → ρ (transvectionGL hcov.ne a) z = z) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) =
      l (ρ (permGL (Equiv.swap i j)) z) := by sorry

private lemma IsExponent.quadratic_relation_stepTorus {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) (z : ρ) (κ : ℂ)
    (hκ : ∀ u : Fˣ, v u.val = 1 → letI d := mulSingle i (-u⁻¹) * mulSingle j u
      (∀ a : Fin N, v (d a).val = 1) →
        l (ρ (diagGL d) (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z))) = κ) :
    Nat.card 𝓀[F] • l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z)))) =
      ξ (stepTorus ϖ j ∘ Equiv.swap i j) *
          l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) +
        (Nat.card 𝓀[F] - 1) • κ := by sorry

private lemma IsExponent.swap_compactMean_apply_diagGL_of_apply_eq_zero
    (hl : IsExponent ρ (torusChar θ) l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j)
    {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) {z : ρ} (hz : l z = 0) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)))) =
      torusChar (θ ∘ Equiv.swap i j) t *
        l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by sorry

private lemma IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (b : Fin N) {ε : Fˣ} (hε : v ε.val = 1) (σ' : Perm (Fin N)) :
    (ξ (mulSingle b ε) : ℂ) = τ (mulSingle (σ' b) ε) ∨ l (ρ (permGL σ'⁻¹) x) = 0 := by sorry

private lemma IsExponent.apply_permGL_swap_compactMean_ne_zero {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hx : x ∈ levelSpace ρ.ρ proIwahori) {σ : Perm (Fin N)}
    {i j : Fin N} (hcov : i ⋖ j) (hl_y : l (ρ (permGL (σ * Equiv.swap i j)⁻¹) x) = 0)
    (hl_swap_y : l (ρ (permGL (Equiv.swap i j)) (ρ (permGL (σ * Equiv.swap i j)⁻¹) x)) ≠ 0) :
    l (ρ (permGL (Equiv.swap i j))
      (compactMean ρ.ρ proIwahori (ρ (permGL (σ * Equiv.swap i j)⁻¹) x))) ≠ 0 := by sorry

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

lemma IsExponent.exists_sorted (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    (hl : IsExponent ρ (torusChar θ) l) (hlx : l x ≠ 0) :
    ∃ σ : Perm (Fin N),
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar (θ ∘ σ)) l ∧ l (ρ (permGL σ⁻¹) x) ≠ 0) ∧
      Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) := by sorry

private lemma IsExponent.eventually_apply_diagGL_pow_eq_zero (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori) {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val)
    (h_perm : ∀ σ : Perm (Fin N), l (ρ (permGL σ) x) = 0) {z : ρ} (hz : z ∈ cyclicSpan ρ.ρ x) :
    ∀ᶠ n : ℕ in Filter.atTop, l (ρ (diagGL (s ^ n)) z) = 0 := by sorry

omit [CompactSpace 𝒪[F]] in

private lemma exists_mul_powers_eq_of_strictMono {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val) (t : Fin N → Fˣ) :
    ∃ p : dominantTorus (n := Fin N) (F := F) ×
        Submonoid.powers (⟨s, hs.monotone⟩ : dominantTorus),
      t * (p.2.val : Fin N → Fˣ) = (p.1 : Fin N → Fˣ) := by sorry

lemma IsIwahoriEigen.exists_isExponent {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))]
    {ξ : (Fin N → Fˣ) →* ℂˣ} {y : ρ} (h_eig : IsIwahoriEigen ρ ξ y) (hy : y ∈ cyclicSpan ρ.ρ x) :
    ∃ w ∈ cyclicSpan ρ.ρ x, B w w ≠ 0 ∧ IsExponent ρ ξ (B w) := by sorry

lemma exists_sorted_isIwahoriEigen_of_diagGL_smul (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
    ∃ θ : Fin N → Fˣ →* ℂˣ,
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
      ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
        ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y := by sorry

end New

end SortedExponents

section ExponentOfLabel

open Matrix Valued IsLocalRing MulChar Fintype Submodule Pi Function Polynomial
open scoped WithZero

attribute [local instance low] Fintype.ofFinite

lemma New.exists_monovary_card_fiber {n : Type*} {N r : ℕ} [Fintype n] (e : n ≃ Fin N)
    {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N) :
    ∃ b : n → Fin r, Monovary e b ∧ (fun a : Fin r ↦ card {i // b i = a}) = m := by sorry

private lemma New.reindexGL_symm_mem_intGL {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {g : GL (Fin N) F}
    (hg : g ∈ intGL (Fin N) 𝒪[F]) : (reindexGL e).symm g ∈ intGL n 𝒪[F] := by sorry

private lemma New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {x : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} (b : n → Fin r)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n (IsLocalRing.ResidueField 𝒪[F]) → intGL n 𝒪[F]}
    (h_lift : ∀ g : GL n (IsLocalRing.ResidueField 𝒪[F]), intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n (IsLocalRing.ResidueField 𝒪[F]),
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (card {i // b i = a})).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, y ≠ 0 ∧
      ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
        ρ (reindexGL e g) y =
          (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y := by sorry

private lemma New.blockTriangular_intGL_map_reindexGL_symm_of_valuation_lt_one {F : Type*}
    [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ Fin N) {k : ℕ} (c : n → Fin k) (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
    (h_low : ∀ i j : Fin N, c (e.symm j) < c (e.symm i) → v (g i j) < 1) :
    BlockTriangular (intGL.map (residue 𝒪[F])
      (⟨(reindexGL e).symm g, reindexGL_symm_mem_intGL e hg⟩ : intGL n 𝒪[F])).val c := by sorry

private lemma New.reindexGL_apply_eq_prod_smul_of_blockTriangular {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} {b : n → Fin r} (hb : Monovary e b)
    (h_block : ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
      ρ (reindexGL e g) y =
        (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y)
    (g : intGL n 𝒪[F]) (hg : BlockTriangular (intGL.map (residue 𝒪[F]) g).val e) :
    ρ (reindexGL e g) y = (∏ i : n, χ (b i) (intGL.map (residue 𝒪[F]) g i i)) • y := by sorry

private lemma New.mem_levelSpace_proIwahori_of_forall_apply_eq_prod_smul {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {R : F → 𝓀[F]} (hR : ∀ a : 𝒪[F], R a = residue 𝒪[F] a)
    (f : Fin N → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ)
    (h_upper : ∀ g : GL (Fin N) F, g ∈ intGL (Fin N) 𝒪[F] → (∀ i j : Fin N, j < i → v (g i j) < 1) →
      ρ g y = (∏ i : Fin N, f i (R (g i i))) • y) :
    y ∈ levelSpace ρ.ρ proIwahori := by sorry

private lemma New.apply_eq_prod_smul_of_valuation_lt_one {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} {b : n → Fin r} (hb : Monovary e b)
    {R : F → 𝓀[F]} (hR : ∀ a : 𝒪[F], R a = residue 𝒪[F] a)
    (h_block : ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
      ρ (reindexGL e g) y =
        (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y)
    (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
    (h_low : ∀ i j : Fin N, j < i → v (g i j) < 1) :
    ρ g y = (∏ i : Fin N, χ (b (e.symm i)) (R (g i i))) • y := by sorry

private lemma New.eq_of_forall_mulChar_residue_eq {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {r : ℕ} {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ}
    (hχ : Injective χ) {a a' : Fin r}
    (h_eq : ∀ u : 𝒪[F]ˣ, χ a (residue 𝒪[F] u) = χ a' (residue 𝒪[F] u)) : a = a' := by sorry

lemma Polynomial.prod_X_sub_C_eq_prod_pow_of_card_fiber {A ι κ : Type*} [CommRing A] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {f : ι → A} {g : κ → A} {c : ι → κ} {m : κ → ℕ}
    (h_card : ∀ a : κ, card {i : ι // c i = a} = m a) (h_val : ∀ i : ι, f i = g (c i)) :
    ∏ i : ι, (X - C (f i)) = ∏ a : κ, (X - C (g a)) ^ m a := by sorry

lemma New.exists_sorted_of_detChar {F : Type*} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]]
    {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    [∀ z : ρ, Module.Finite ℂ ((cyclicSpan ρ.ρ z).submoduleOf (levelSpace ρ.ρ proIwahori 1))]
    (hB : IsUnitary ρ.ρ B) {n : Type*} {r : ℕ} {χ : Fin r → MulChar 𝓀[F] ℂ} [Fintype n]
    [DecidableEq n] (e : n ≃ Fin N) (hχ : Injective χ) {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n 𝓀[F] → intGL n 𝒪[F]} (h_lift : ∀ g : GL n 𝓀[F], intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n 𝓀[F],
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (m a)).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, ∃ (θ : Fin N → Fˣ →* ℂˣ) (c : Fin N → Fin r),
      IsIwahoriEigen ρ (torusChar θ) y ∧
      (Antitone fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∧
      (∀ a : Fin r, card {i : Fin N // c i = a} = m a) ∧
      ∀ (t : Fˣ) (ht_unit : v t.val = 1) (i : Fin N),
        (θ i t : ℂ) = χ (c i) (residue 𝒪[F] ⟨t, ht_unit.le⟩) := by sorry

end ExponentOfLabel
