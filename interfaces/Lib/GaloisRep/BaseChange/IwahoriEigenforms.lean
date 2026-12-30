import Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
import Lib.GaloisRep.LocalGlobal.LocalFormTypes
import Lib.LocalGL.Iwahori.HeckeDegrees

namespace New

section IwahoriMatching

open Matrix WithZero Valued Polynomial GeneralLinearGroup DoubleCoset Finset Function

variable {F F' : Type*}
  {N : ℕ} [Field F] [Valued F ℤᵐ⁰] [Field F'] [Valued F' ℤᵐ⁰]
  [CompactSpace 𝒪[F']] {σ : F →+* F} {p : ℕ}

lemma map_mem_proIwahori_iff_of_isometry (hv : ∀ x : F, v (σ x) = v x) {g : GL (Fin N) F} :
    g.map σ ∈ proIwahori ↔ g ∈ proIwahori := by sorry

lemma v_ringHom_pow_apply (hv : ∀ x : F, v (σ x) = v x) (i : ℕ) (x : F) :
    v ((σ ^ i) x) = v x := by sorry

lemma exists_coboundary_proIwahori (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) {c : F}
    (hc_int : v c ≤ 1) (hc_trace : ∑ i ∈ range p, (σ ^ i) c = 1)
    {s : GL (Fin N) F} (hs_mem : s ∈ proIwahori) (hs_norm : twistedNorm (.map σ) p s = 1) :
    ∃ t ∈ proIwahori, s * t.map σ = t := by sorry

private lemma exists_twisted_conj_diag_and_twistedNorm_conj [CompactSpace 𝒪[F]]
    (hv : ∀ x : F, v (σ x) = v x)
    (hσ : σ ^ p = 1) (hp : 0 < p) (hσ_cont : Continuous σ) {t : Fin N → Fˣ}
    (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val) {δ : GL (Fin N) F}
    (hδ : δ ∈ iwahoriDoubleCoset t) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ, diagGL d ∈ proIwahori ∧
      k⁻¹ * δ * k.map σ = diagGL (t * d) ∧
      k⁻¹ * twistedNorm (.map σ) p δ * k = twistedNorm (.map σ) p (diagGL (t * d)) := by sorry

private lemma exists_conj_map_eq_twistedNorm_diagGL {ι : F' →+* F} (h_val : (v.comap ι).IsEquiv v)
    (h_norms : ∀ x : F', v (ι x - 1) < 1 → ∃ y : Fˣ,
      v (y.val - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) y = ι x)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ} (hs_mono : StrictMono fun i : Fin N ↦ v (s i).val)
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t))
    {x : GL (Fin N) F'} (hx : x ∈ iwahoriDoubleCoset s) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ, diagGL d ∈ proIwahori ∧
      k⁻¹ * x.map ι * k = twistedNorm (.map σ) p (diagGL (t * d)) := by sorry

private lemma eq_of_prod_ringHom_pow_apply_eq (hv : ∀ x : F, v (σ x) = v x) (hp : 0 < p)
    {t d d' : Fin N → Fˣ} (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val)
    (hd : diagGL d ∈ proIwahori) (hd' : diagGL d' ∈ proIwahori) (i j : Fin N)
    (h_eq : ∏ l ∈ range p, (σ ^ l) ((t * d) i : F) = ∏ l ∈ range p, (σ ^ l) ((t * d') j : F)) :
    i = j := by sorry

omit [Valued F ℤᵐ⁰] in

private lemma charpoly_diagonal_dvd_twistedNorm_sub_X (hσ : σ ^ p = 1) {c e : Fin N → F}
    (hc_inj : Injective c) (hc : ∀ i : Fin N, c i = ∏ l ∈ range p, (σ ^ l) (e i)) {z : F[X]}
    (hz : ∀ i : Fin N, z.eval (c i) = e i) :
    (diagonal c).charpoly ∣ twistedNorm (Polynomial.map σ) p z - X := by sorry

omit [Valued F ℤᵐ⁰] in

private lemma aeval_eq_conj_diagonal_eval {c c' : Fin N → F} {k γ : GL (Fin N) F}
    (hγ : γ.val.charpoly = (diagonal c).charpoly) (h_conj : (k⁻¹ * γ * k).val = diagonal c')
    (h_inj : ∀ i l : Fin N, c' i = c l → i = l) (z : F[X]) :
    aeval γ.val z = k.val * diagonal (fun i : Fin N ↦ z.eval (c i)) * k⁻¹.val := by sorry

omit [CompactSpace 𝒪[F']] in

private lemma mem_iwahoriDoubleCoset_of_conj_map_eq_twistedNorm (hv : ∀ x : F, v (σ x) = v x)
    {ι : F' →+* F} (h_range : ∀ x : F, σ x = x → x ∈ ι.range) (h_val : (v.comap ι).IsEquiv v)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ}
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t))
    {k a : GL (Fin N) F} (hk : k ∈ proIwahori) {d₀ d : Fin N → Fˣ} (hd : diagGL d ∈ proIwahori)
    (h_twist : k⁻¹ * a * k.map σ = diagGL (t * d)) (ha : k * diagGL (t * d₀) * k⁻¹ = a)
    {x : GL (Fin N) F'} (hx : k⁻¹ * x.map ι * k = twistedNorm (.map σ) p (diagGL (t * d))) :
    x ∈ iwahoriDoubleCoset s := by sorry

private lemma inv_mul_mem_proIwahori_of_twisted_conj (hv : ∀ x : F, v (σ x) = v x)
    {t d₀ d : Fin N → Fˣ} {k a δ : GL (Fin N) F} (hk : k ∈ proIwahori)
    (hd₀ : diagGL d₀ ∈ proIwahori) (hd : diagGL d ∈ proIwahori)
    (h_twist : k⁻¹ * δ * k.map σ = diagGL (t * d)) (ha : k * diagGL (t * d₀) * k⁻¹ = a) :
    a⁻¹ * δ ∈ proIwahori := by sorry

variable (σ p) in

structure IsIwahoriMatchingPolynomial (ι : F' →+* F) (s : Fin N → F'ˣ) (t : Fin N → Fˣ)
    (P z : F[X]) : Prop where

  dvd_twistedNorm_sub_X : P ∣ twistedNorm (Polynomial.map σ) p z - X

  mem_iwahoriDoubleCoset_iff : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ x : GL (Fin N) F', x.map ι = γ → twistedNorm (GeneralLinearGroup.map σ) p a = γ →
      (x ∈ iwahoriDoubleCoset s ↔ a ∈ iwahoriDoubleCoset t)

  inv_mul_mem_proIwahori : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ δ ∈ iwahoriDoubleCoset t, twistedNorm (GeneralLinearGroup.map σ) p δ = γ →
      a⁻¹ * δ ∈ proIwahori

lemma proIwahori_doubleCoset_match [CompactSpace 𝒪[F]]
    (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) (hp : 0 < p)
    (hσ_cont : Continuous σ) {ι : F' →+* F}
    (h_range : ∀ x : F, σ x = x → x ∈ ι.range) (h_val : (v.comap ι).IsEquiv v)
    (h_norms : ∀ x : F', v (ι x - 1) < 1 → ∃ y : Fˣ,
      v (y.val - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) y = ι x)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ} (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val)
    (hs_mono : StrictMono fun i : Fin N ↦ v (s i).val)
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t)) (P : F[X])
    (hP : P ∈ (fun γ : GL (Fin N) F ↦ γ.val.charpoly) ''
      (GeneralLinearGroup.map ι '' iwahoriDoubleCoset s ∪
        twistedNorm (GeneralLinearGroup.map σ) p '' iwahoriDoubleCoset t)) :
    ∃ z : F[X], IsIwahoriMatchingPolynomial σ p ι s t P z := by sorry

end IwahoriMatching

section BaseChangeEigenchar

open Matrix Polynomial Valued Finset Patching

variable {E E' : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E'] {m : Type _}
  {μ : (𝔸f E)ˣ →* ℂˣ} [Fintype m] [DecidableEq m] {u : FinPlace E'} [hμ : IsStep E' μ]
  {hw : (u.below E).IsSplit} (hu : u.IsSplit)

lemma iterate_adeleMap_apply {τ : Gal(E'/E)} (hs : u.comap τ = u) (i : ℕ) (x : 𝔸f E') :
    (adeleMap τ)^[i] x u = (locMap (τ : E' →+* E') hs)^[i] (x u) := by sorry

lemma exists_local_norm_eq
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep E' μ] {τ : Gal(E'/E)} (hτ : τ ≠ 1)
    (hs : u.comap τ = u) (x : LocField (u.below E))
    (hx : v (locMap (algebraMap E E') rfl x - 1 : LocField u) < 1) :
    ∃ y : (LocField u)ˣ,
      v (y.val - 1) < 1 ∧
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) y =
        locMap (algebraMap E E') rfl x := by sorry

include hμ in

private lemma locMap_pow_finrank_eq_one {τ : Gal(E'/E)} (hs : u.comap τ = u) :
    locMap (τ : E' →+* E') hs ^ Module.finrank E E' = 1 := by sorry

include hμ in

private lemma mem_range_locMap_of_locMap_eq_self
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u) {τ : Gal(E'/E)}
    (hτ : τ ≠ 1) (hs : u.comap τ = u) {x : LocField u} (hx : locMap (τ : E' →+* E') hs x = x) :
    x ∈ (locMap (algebraMap E E') rfl : LocField (u.below E) →+* LocField u).range := by sorry

include hμ in

private lemma locMap_localNorm_eq_prod {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    (y : (LocField u)ˣ) :
    locMap (algebraMap E E') rfl (localNorm E u y : LocField (u.below E)) =
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) (y : LocField u) := by sorry

include hμ in

private lemma cocyclesSplit_comap_proIwahori {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    (hρ_retr : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}))
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs)) :
    CocyclesSplit (Module.finrank E E') (idem (placesAbove E' {u.below E})) (proIwahori.comap ρ)
      (galoisGf τ) := by sorry

private lemma map_evalAt_twistedNorm_one_add_idem_smul {τ : Gal(E'/E)} (hs : u.comap τ = u)
    (p : ℕ) (y : (𝔸f E')[X]) :
    (twistedNorm (.map (adeleMap (τ : E' →+* E'))) p (1 + idem {u} • (y - 1))).map (evalAt u) =
      twistedNorm (.map (locMap (τ : E' →+* E') hs)) p (y.map (evalAt u)) := by sorry

private lemma isMatchingPairAbove_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    (hw : (u.below E).IsSplit) {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    {r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E))}
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs))
    (hρ_val : ∀ g : Gf E' m, (ρ g).val =
      reindexAlgEquiv (LocField u) (LocField u) (Fintype.equivFin m) (g.atPlace u).val)
    (hρ_charpoly :
      ∀ g : Gf E' m, (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u))
    (hρ_baseChange : ∀ x : Gf E m, ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl))
    {t : Fin (Fintype.card m) → (LocField u)ˣ}
    (ht : StrictMono fun i : Fin (Fintype.card m) ↦ v (t i : LocField u)) :
    IsMatchingPairAbove (n := m) τ μ {u.below E} (proIwahori.comap ρ)
      ((iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1 ∘ r)
      ((iwahoriDoubleCoset t).indicator 1 ∘ ρ) := by sorry

lemma isLocalMatching_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1) :
    IsLocalMatching (n := m) μ {u.below E} (embedAtSplit hw) (embedAtSplit hu) proIwahori proIwahori
      {t : dominantTorus | StrictMono fun i : Fin (Fintype.card m) ↦ v (t.val i).val}
      (fun t : dominantTorus ↦ (iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1)
      fun t : dominantTorus ↦ (iwahoriDoubleCoset t.val).indicator 1 := by sorry

private lemma heckeFun_iwahoriDoubleCoset_mul {F : Type} [Field F] [NumberField F] {o : FinPlace F}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField o))) [IsSmoothRep ρ.ρ] {s t : Fin N → (LocField o)ˣ}
    (hs : s ∈ dominantTorus) (ht : t ∈ dominantTorus) (x : ρ)
    (hx : x ∈ levelSpace ρ.ρ proIwahori) :
    heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset s).indicator 1)
        (heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x) =
      heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset (s * t)).indicator 1) x := by sorry

seal Finset.univ in
attribute [-simp] mem_levelSpace exists_const MonoidHom.coe_comp in

lemma exists_baseChange_isIwahoriEigen
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    [HasPrimitiveRoot5040 E'] {κ : Weight E} {f : localFormRep (stdSpace E m) κ hw}
    {θ : Fin (Fintype.card m) → (LocField (u.below E))ˣ →* ℂˣ}
    (hf : IsIwahoriEigen (localFormRep (stdSpace E m) κ hw) (torusChar θ) f) :
    ∃ f' : (stdSpace E' m).forms κ.baseChange, ∃ P : FinPlace E' → ℂ[X],

      IsEigenform f'.val P ∧

      IsWeakBaseChange μ {u.below E} f.val f'.val ∧

      IsIwahoriEigen (localFormRep (stdSpace E' m) κ.baseChange hu)
        (torusChar fun i : Fin (Fintype.card m) ↦ (θ i).comp (localNorm E u)) f' := by sorry

end BaseChangeEigenchar

end New
