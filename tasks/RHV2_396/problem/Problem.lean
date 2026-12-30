import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.ClassField.Grunwald

namespace New.GaloisRep

section SplitPlaceCount

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]
  {w : FinPlace E}

lemma IsSplitPrimeToDisc.isSplit_of_below (hw : IsSplitPrimeToDisc (w.below (QuadField d))) :
    w.IsSplit := by sorry

lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by sorry

lemma IsSplitPrimeToDisc.exists_place_above_ne [U : HasPrimitiveRoot5040 E]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by sorry

end SplitPlaceCount

section QuadraticStep

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Nat ZMod decompGroup QZChar
  Cohomology QuadField algebraMap

lemma exists_norm_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) := by sorry

lemma apply_sqrt_eq_or_eq_neg {E : Type*} [Field E] [EmbeddedNumberField E] (g : Gal(Ω/E)) {c : Ω}
    {x : E} (hc : c ^ 2 = algebraMap E Ω x) :
    g c = c ∨ g c = -c := by sorry

open scoped Classical in

lemma exists_qzChar_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E] {b : Ω} {x : E}
    (hb : b ^ 2 = algebraMap E Ω x) (hb0 : b ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      2 • χ = 0 ∧ ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹ := by sorry

lemma apply_sqrt_eq_self_of_mem_pow {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace}
    {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ} (hk : 4 ∉ w.asIdeal ^ k) {g : Gal(Ω/E)}
    (hg : g ∈ decompGroup Gal(Ω/E) A) {c : Ω} {x u : 𝓞 E} (hc : c ^ 2 = algebraMap E Ω x)
    (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) :
    g c = c := by sorry

lemma exists_real_twist {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    {n k D : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {α : 𝓞 E} (hα : α * star α = D)
    (hD : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E,
      t ≠ 0 ∧ star t = t ∧
      ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
        (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
        star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by sorry

lemma IsSplitPrimeToDisc.of_mem {D : ℕ} [Fact (D % 4 = 3)] {v : FinPlace (QuadField D)}
    (hv_mem : ↑((D + 1) / 4) ∈ v.asIdeal) :
    IsSplitPrimeToDisc v := by sorry

lemma inertiaGroup_le_decompGroup {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace} :
    inertiaGroup Gal(Ω/E) A ≤ decompGroup Gal(Ω/E) A := by sorry

lemma apply_eq_of_mem_inertiaGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
    g b = b := by sorry

lemma apply_eq_of_mem_decompGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    (h_split : w.IsSplit) {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) :
    g b = b := by sorry

lemma sq_eq_neg_natCast_of_sq_eq_mul {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {i α t : 𝓞 E} {D : ℕ} (hi_sq : i * i = -1) (ht : t ≠ 0) (ht_real : star t = t)
    (hα : α * star α = D) {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t))) :
    (algebraMap E Ω (i / t) * b * cmConj b) ^ 2 = algebraMap E Ω (-D : 𝓞 E) := by sorry

open scoped Classical in

lemma symmetrise_apply_eq_zero_iff {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {χ : QZChar Gal(Ω/E)} {b : Ω} {x : 𝓞 E}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹)
    (hb : b ^ 2 = algebraMap E Ω ↑x) (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑x))
    (hb0 : b ≠ 0) {c : E} (hc : c ≠ 0) (g : Gal(Ω/E)) :
    (symmetrise χ).val g = 0 ↔
      g (algebraMap E Ω c * b * cmConj b) = algebraMap E Ω c * b * cmConj b := by sorry

open scoped Classical in

lemma exists_mul_mem_ker_symmetrise_inf_ker {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {χ : QZChar Gal(Ω/E)} {b : Ω}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹) {n : ℕ} {P : FinPlace E}
    (hnP : ↑n ∉ P.asIdeal) {σ : decompGroup Gal(Ω/E) (placeOver P)}
    (hσ_inertia : σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P))
    (hσ_sym : (symmetrise χ).val σ ≠ 0) {H : Subgroup Gal(Ω/E)}
    (hH : inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ P.q} ⊆ H) (g : Gal(Ω/E)) :
    ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ := by sorry

lemma four_notMem_pow_absNorm_span_four {E : Type*} [Field E] [NumberField E] (w : FinPlace E) :
    4 ∉ w.asIdeal ^ (span {(4 : 𝓞 E)}).absNorm := by sorry

lemma exists_mem_inertiaGroup_smul_eq_neg {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {P : FinPlace E} {x : 𝓞 E} (hx_ne : (x : E) ≠ 0)
    (hP : P.valuation E ↑x = WithZero.exp (-1)) {y : Ω} (hy : y ^ 2 = algebraMap E Ω ↑x) :
    ∃ σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P), σ • y = -y := by sorry

structure IsQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (χ : QZChar Gal(Ω/E)) (D : ℕ)
    [HasQuadSubfield D (stepField χ)] : Prop where

  isStep : IsStep (stepField χ) (ideleChar χ)

  exists_mul_mem_of_inertiaAbove_subset : ∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
    inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
    ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ

  isSplitPrimeToDisc_below : ∀ u : FinPlace (stepField χ), ↑n ∈ u.asIdeal →
    IsSplitPrimeToDisc (u.below (QuadField D))

  decompGroup_le_ker_symmetrise : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ)

  inertiaGroup_le_ker_inf : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ

  decompGroup_le_ker_inf_of_isSplit : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → w.IsSplit → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ

lemma exists_isQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsQuadraticStep E n χ D := by sorry

lemma exists_isStep_hasQuadSubfield (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      let E' : IntermediateField E Ω := stepField χ
      let U : Subgroup Gal(Ω/E) := ker (symmetrise χ)
      let N : Subgroup Gal(Ω/E) := U ⊓ ker χ
      ∃ (D : ℕ) (_ : HasQuadSubfield D E'),

        IsStep E' (ideleChar χ) ∧

        (∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
          inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
          ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N) ∧

        (∀ u : FinPlace E', ↑n ∈ u.asIdeal → IsSplitPrimeToDisc (u.below (QuadField D))) ∧

        ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → ↑n ∈ w.asIdeal →
          decompGroup Gal(Ω/E) A ≤ U ∧
          inertiaGroup Gal(Ω/E) A ≤ N ∧
          (w.IsSplit → decompGroup Gal(Ω/E) A ≤ N) := by sorry

end QuadraticStep

end New.GaloisRep
