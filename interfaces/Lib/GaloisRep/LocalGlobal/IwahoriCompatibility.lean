import Lib.GaloisRep.BaseChange.IwahoriEigenforms
import Lib.GaloisRep.Main.AllRanks
import Lib.LocalGL.Iwahori.SortedExponents
import Lib.LocalGL.Iwahori.SphericalExponents

namespace New

open Polynomial Valued Subgroup WithZero QuotientGroup Period Patching Fintype ComplexOrder Ideal
  MonoidHom Set Finite Algebra QZChar Int

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  {w : FinPlace E} [Fintype n] [DecidableEq n]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
  {hw : Star.star w ≠ w} {f : (stdSpace E n).forms κ}

lemma IsIwahoriEigen.apply_eq_one_of_principal_unit
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    {y : (LocField w)ˣ} (hy : v (y.val - 1) < 1) :
    normAbsChar.prod (MonoidHom.pi ξ) y = 1 := by sorry

lemma IsIwahoriEigen.char_pow_q_sub_one_eq_one
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    (y : (LocField w)ˣ) (hy : v y.val = 1) :
    normAbsChar.prod (MonoidHom.pi ξ) (y ^ (w.q - 1)) = 1 := by sorry

omit [PadicIso ℓ] [CMType E] in

lemma GaloisRep.PolyKillsAt.of_mul_frob_pow [EmbeddedNumberField E] {r : GalRep ℓ E n}
    {A : ClosurePlace} {N : ℕ} {α a : Fin N → PadicAlgCl ℓ}
    {s φ : decompGroup Gal(Ω/E) A} (hA : IsPlaceOver A w) (hφ : IsFrob A w.q φ.val)
    (ha : ∀ i : Fin N, a i ≠ 0) (hφa : PolyKillsAt r A (φ⁻¹).val (∏ i : Fin N, (X - C (a i))))
    (hpow : ∀ m > (0 : ℕ),
      PolyKillsAt r A (s * φ⁻¹ ^ m).val (∏ i : Fin N, (X - C (α i * a i ^ m)))) :
    PolyKillsAt r A s.val (∏ i : Fin N, (X - C (α i))) := by sorry

seal Finset.univ in

lemma IsIwahoriEigen.exists_hasHeckePolyAt
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {ϖ : (LocField w)ˣ} (he : IsEigenform f.val P)
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    ∃ g : (stdSpace E n).forms κ,
      IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) := by sorry

lemma IsIwahoriEigen.antitone_norm
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E]
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    {x : (LocField w)ˣ} {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖ := by sorry

lemma IsIwahoriEigen.finiteIndex_comap_zpowers
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {x : (LocField w)ˣ} {k : ℕ}
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk : 0 < k) :
    ((zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)).comap
      (normAbsChar.prod (MonoidHom.pi ξ))).FiniteIndex := by sorry

lemma IsIwahoriEigen.eq_of_localArtin_eq
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {A : ClosurePlace} (hA : IsPlaceOver A w) {x y : (LocField w)ˣ}
    (hunit : v (y / x).val = 1) (hart : localArtin Gal(Ω/E) A w y = localArtin Gal(Ω/E) A w x) :
    normAbsChar.prod (MonoidHom.pi ξ) y = normAbsChar.prod (MonoidHom.pi ξ) x := by sorry

omit [DecidableEq n] in

lemma IsIwahoriEigen.order_eq_one_and_unramified [EmbeddedNumberField E] {x : (LocField w)ˣ}
    {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : (LocField w)ˣ,
      normAbsChar.prod (MonoidHom.pi ξ) y ∈ zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)) :
    k = 1 ∧
    ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1 := by sorry

variable [Nonempty n] [WeilData E]

lemma exists_char_trivial_of_prime_dvd_index {G : Type} [CommGroup G] (D : Subgroup G)
    [D.FiniteIndex] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ (χ : G →* Multiplicative QZ) (x₀ : G),
      χ x₀ ≠ 1 ∧ (∀ y : G, χ y ^ p = 1) ∧ ∀ y ∈ D, χ y = 1 := by sorry

lemma index_comap_lt_of_char_ne_one {G G' M : Type*} [CommGroup G] [Group G'] [Group M]
    {D : Subgroup G} [D.FiniteIndex] {N : G' →* G} {χ : G →* M} {x₀ : G} (hχ₀ : χ x₀ ≠ 1)
    (hχD : ∀ y ∈ D, χ y = 1) (hχN : ∀ z : G', χ (N z) = 1) :
    (D.comap N).index < D.index := by sorry

lemma GaloisRep.Attached.local_global_of_eigencharacter_of_unramified
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) {s : Gal(Ω/E)} (hs_frob : IsFrob A w.q s⁻¹)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s (∏ i : Fin (card n), (X - C (ιℓ (ξ i ϖ)))) := by sorry

lemma GaloisRep.Attached.local_global_of_eigencharacter_of_pos
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk_pos : 0 < k)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by sorry

lemma GaloisRep.Attached.local_global_of_eigencharacter
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by sorry

end New

section TypeFrobenius

open NumberField Matrix Polynomial Finset Valued Pi Nat Algebra Fintype

namespace New.Patching

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n : Type} [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] [Nonempty n]
  {V : Space E n 1} {κ : Weight E} [V.IsStd] [WeilData E]
  {w : FinPlace E} {hw : star w ≠ w} {A : ClosurePlace}
  {ϖ u : (LocField w)ˣ} {s τ : decompGroup Gal(Ω/E) A} {x : Isotypic V κ} {y : V.forms κ}

structure IsParahoricCompatible {E : Type} [Field E] [NumberField E] {w : FinPlace E}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]
    (z : ρ) (ϖ : (LocField w)ˣ) (d : Fin N → ℂ) (F T : Matrix n n (PadicAlgCl ℓ)) : Prop where

  aeval_inertia_eq_zero :
    ∀ p : (PadicAlgCl ℓ)[X], (∀ i : Fin N, p.IsRoot (ιℓ (d i))) → aeval T p = 0

  commute : Commute F T

  exists_characters : ∃ θ : Fin N → (LocField w)ˣ →* ℂˣ,
    (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l z ≠ 0) ∧
    ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (ιℓ (θ i ϖ * d i ^ b)))) = 0

lemma isParahoricCompatible_galRep (hA : IsPlaceOver A w) (hϖ : v ϖ.val = WithZero.exp (-1))
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s) (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu : v u.val = 1) (hu_artin : localArtin Gal(Ω/E) A w u = τ)
    (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val)
    (hy_ne : y ≠ 0) (f : ℕ → ℕ) {c : GL (Fin (card n)) (LocField w) → ℂ}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) f c)
    (h_blocks : ∀ i k : Fin (card n),
      c (diagGL (mulSingle i u)) = c (diagGL (mulSingle k u)) → f i = f k) :
    IsParahoricCompatible (localFormRep V κ hw) y ϖ
      (fun i : Fin (Fintype.card n) ↦ c (diagGL (mulSingle i u))) (x.galRep s).val
      (x.galRep τ).val := by sorry

omit [Nonempty n] in

lemma mul_sub_one_eq_smul_sub_one {k : Type*} {N : ℕ} [Field k] [NeZero N] {F T : Matrix n n k}
    {α d : Fin N → k} (hd : ∀ i : Fin N, i ≠ 0 → d i = 1) (hd_ne : d 0 ≠ 0) (hζ : d 0 ^ N ! ≠ 1)
    (hα : ∀ i : Fin N, α i ≠ 0) (hFT : Commute F T)
    (hT : ∀ p : k[X], (∀ i : Fin N, p.IsRoot (d i)) → aeval T p = 0)
    (hF : ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (α i * d i ^ b))) = 0) :
    F * (T - 1) = α 0 • (T - 1) := by sorry

lemma hecke_eq_frob_on_parahoricEigenspace (hA : IsPlaceOver A w)
    (hϖ : v ϖ.val = WithZero.exp (-1)) (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹) (hu : v u.val = 1)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ) (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A)
    (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val) (χ : LocField w → ℂ) (hχ : χ u ≠ 0)
    (hζ : χ u ^ (card n)! ≠ 1) (G : ℂ[X]) {M : Matrix n n (PadicAlgCl ℓ)}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) (min 1)
      (χ ∘ fun g : GL (Fin (card n)) (LocField w) ↦ g 0 0)) :
    let U := heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))
    let F := (x.galRep s).val
    let T := (x.galRep τ).val - 1
    ιℓ.symm (T * M).trace • aeval U G y =
      ιℓ.symm (aeval F (G.map ιℓ.toRingHom) * T * M).trace • y := by sorry

end New.Patching

end TypeFrobenius
