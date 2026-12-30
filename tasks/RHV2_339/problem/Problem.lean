import Lib.ClassField.Global.NormTheorems
import Lib.GaloisRep.Main.SelmerModules

namespace New.Cohomology

open NumberField InfinitePlace Complex ComplexOrder Finset QZChar IsCMField IsTotallyReal
  SplittingChar Units Algebra FinPlace Function

section CMField

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

lemma finAdeleIncl_adeleNorm_eq_mul_star (y : 𝔸f L) :
    finAdeleIncl (maximalRealSubfield L) L (adeleNorm (maximalRealSubfield L) L y) =
      y * star y := by sorry

lemma gal_maximalReal_induction {P : Gal(L/maximalRealSubfield L) → Prop} (h_one : P 1)
    (h_conj : P (complexConj L)) (σ : Gal(L/maximalRealSubfield L)) : P σ := by sorry

lemma map_finAdeleIncl_principalIdele_mul_adeleNorm (x : (maximalRealSubfield L)ˣ) (z : (𝔸f L)ˣ) :
    Units.map (finAdeleIncl (maximalRealSubfield L) L).toMonoidHom
        (principalIdele x * z.map (adeleNorm (maximalRealSubfield L) L)) =
      principalIdele (x.map (maximalRealSubfield L).subtype) * (z * star z) := by sorry

lemma exists_map_finAdeleIncl_eq_of_star_eq {t : (𝔸f L)ˣ} (ht : star t.val = t.val) :
    ∃ b : (𝔸f (maximalRealSubfield L))ˣ,
      Units.map (finAdeleIncl (maximalRealSubfield L) L).toMonoidHom b = t := by sorry

lemma exists_char_isProGalois_ker [Algebra L Ω] :
    ∃ χ : QZChar Gal(Ω/maximalRealSubfield L), IsProGalois (ker χ) L Ω := by sorry

lemma exists_abelianLift_artinAt_ne_one [Algebra L Ω] {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] {w : FinPlace L} (hw : star w = w) :
    ∃ x : (LocField (w.below (maximalRealSubfield L)))ˣ,
      abelianLift χ (artinAt Gal(Ω/maximalRealSubfield L) (w.below (maximalRealSubfield L)) x) ≠
        1 := by sorry

end CMField

section CMTypeField

variable {L : Type} [Field L] [CMType L]

lemma bijective_cmType_restrict :
    Bijective fun w : InfinitePlace L ↦ (Φ w).comp (maximalRealSubfield L).subtype := by sorry

lemma exists_maximalRealSubfield_sign_eq (r : InfinitePlace L → ℤˣ) :
    ∃ a : (maximalRealSubfield L)ˣ, ∀ φ : L →+* ℂ, 0 < r (InfinitePlace.mk φ) * φ a.val := by sorry

section Character

variable [Algebra L Ω]

lemma abelianLift_artinMap_eq_one_iff_prod_pos {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] (b : (maximalRealSubfield L)ˣ) :
    abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) (principalIdele b)) = 1 ↔
      0 < ∏ w : InfinitePlace L, Φ w (b.val : L) := by sorry

lemma exists_sign_eq_principalIdele_mul_adeleNorm {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] {b : (𝔸f (maximalRealSubfield L))ˣ} {s : InfinitePlace L → ℤˣ}
    (hs : abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) b) = 1 ↔
      ∏ w : InfinitePlace L, s w = 1) :
    ∃ (x : (maximalRealSubfield L)ˣ) (y : (𝔸f L)ˣ),
      (∀ φ : L →+* ℂ, 0 < s (mk φ) * φ x.val) ∧
        b = principalIdele x * y.map (adeleNorm (maximalRealSubfield L) L) := by sorry

end Character

lemma exists_eq_principalIdele_mul_adeleNorm (b : (𝔸f (maximalRealSubfield L))ˣ) :
    ∃ (x : (maximalRealSubfield L)ˣ) (y : (𝔸f L)ˣ),
      b = principalIdele x * y.map (adeleNorm (maximalRealSubfield L) L) := by sorry

lemma exists_eq_principalIdele_mul_mul_star_of_star_eq {t : (𝔸f L)ˣ} (ht : star t.val = t.val) :
    ∃ (x : Lˣ) (z : (𝔸f L)ˣ), t = principalIdele x * (z * star z) := by sorry

lemma exists_sign_principalIdele_mul_norm_eq_one {s : InfinitePlace L → ℤˣ}
    (hs : ∏ w : InfinitePlace L, s w = 1) :
    ∃ (x : Lˣ) (z : (𝔸f L)ˣ),
      (∀ φ : L →+* ℂ, 0 < s (mk φ) * φ x.val) ∧ principalIdele x * (z * star z) = 1 := by sorry

lemma prod_Φ_pos_of_principalIdele_mul_norm_eq_one {a : Lˣ} {z : (𝔸f L)ˣ}
    (ha : star a.val = a.val) (haz : principalIdele a * (z * star z) = 1) :
    0 < ∏ w : InfinitePlace L, Φ w a.val := by sorry

section Restriction

open ComplexConjugate

variable {E : Type} [Field E] [CMType E]

variable (E) in

def IsRealTimesNorm (x : (𝔸 E)ˣ) : Prop :=
  ∃ (a : Eˣ) (z : (𝔸 E)ˣ), star (a : E) = a ∧ x = a.map (toAdele (E := E)) * (z * star z)

open scoped Classical in
variable (E) in

noncomputable def quadraticIdeleChar (x : (𝔸 E)ˣ) : ℂ :=
  if IsRealTimesNorm E x then 1 else -1

private lemma val_fst_apply_ne_zero (x : (𝔸 E)ˣ) (w : InfinitePlace E) : (x : 𝔸 E).1 w ≠ 0 := by sorry

lemma exists_quadraticIdeleChar_eq_neg_one {w : FinPlace E} (hw : star w = w) :
    ∃ t : (𝔸f E)ˣ, star (finIdeleIncl t) = finIdeleIncl t ∧
      (∀ u : FinPlace E, u ≠ w → t.val u = 1) ∧ quadraticIdeleChar E (finIdeleIncl t) = -1 := by sorry

lemma star_eq_of_star_principalIdele_mul_norm {a : Eˣ} {z : (𝔸f E)ˣ}
    (h_star : star (principalIdele a * (z * star z)) = principalIdele a * (z * star z)) :
    star (a : E) = a := by sorry

lemma upsilon_eq_one_of_isRealTimesNorm [SplittingChar E] {x : (𝔸 E)ˣ}
    (hx : IsRealTimesNorm E x) : υ.val x = 1 := by sorry

private lemma ofReal_div_norm_eq_of_sign {t : ℝ} {s : ℤˣ} (h_sign : 0 < ((s : ℤ) : ℝ) * t) :
    (t : ℂ) / ‖(t : ℂ)‖ = ((s : ℤ) : ℂ) := by sorry

private lemma exists_signs_of_upsilon_eq_one [SplittingChar E] {r : (𝔸 E)ˣ}
    (h_real : ∀ w : InfinitePlace E, (((r : 𝔸 E).1 w).re : ℂ) = (r : 𝔸 E).1 w)
    (hr_fin : (r : 𝔸 E).2 = 1) (h_one : υ.val r = 1) :
    ∃ s : InfinitePlace E → ℤˣ, ∏ w : InfinitePlace E, s w = 1 ∧
      ∀ w : InfinitePlace E, 0 < ((s w : ℤ) : ℝ) * ((r : 𝔸 E).1 w).re := by sorry

lemma isRealTimesNorm_of_finPart_eq_one [SplittingChar E] {r : (𝔸 E)ˣ} (hr : star r = r)
    (hr_fin : (r : 𝔸 E).2 = 1) (h_one : υ.val r = 1) : IsRealTimesNorm E r := by sorry

lemma isRealTimesNorm_of_upsilon_eq_one [SplittingChar E] {x : (𝔸 E)ˣ} (hx : star x = x)
    (h_one : υ.val x = 1) : IsRealTimesNorm E x := by sorry

theorem upsilon_eq_quadraticIdeleChar [SplittingChar E] {x : (𝔸 E)ˣ} (hx : star x = x) :
    (υ.val x : ℂ) = quadraticIdeleChar E x := by sorry

theorem upsilon_locFullIdele_eq_neg_one_of_star_eq [SplittingChar E] (w : FinPlace E)
    (ϖ : (LocField w)ˣ) (hw : star w = w) (hϖ : Valued.v (ϖ : LocField w) = WithZero.exp (-1)) :
    (υ.val (locFullIdele w ϖ) : ℂ) = -1 := by sorry

lemma upsilon_atUniformizer_eq_neg_one [SplittingChar E] (w : FinPlace E) (hw : star w = w) :
    υ.atUniformizer w = -1 := by sorry

theorem υ_star_eq_inv_and_apply_eq [SplittingChar E] :
    (∀ y : (𝔸 E)ˣ, υ.val (star y) = (υ.val y)⁻¹) ∧
    (∀ y : (𝔸 E)ˣ, y.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units →
      (υ.val y : ℂ) = ∏ w : InfinitePlace E, (y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ∧
    (∀ (w : FinPlace E) (ϖ : (LocField w)ˣ), star w = w →
      Valued.v (ϖ : LocField w) = WithZero.exp (-1) → (υ.val (locFullIdele w ϖ) : ℂ) = -1) ∧
    ∀ y : (𝔸 E)ˣ, star y = y → (υ.val y : ℂ) = quadraticIdeleChar E y := by sorry

end Restriction

end CMTypeField

end New.Cohomology

section SplittingCharExists

open NumberField Units Finset Complex ComplexOrder Embeddings New.Cohomology Circle Function
  Submonoid

private lemma New.prod_div_norm_eq_one_of_mem_idelesUnitOff {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E]
    (hE : ∀ y : E, IsOfFinOrder y → ∃ δ : (𝓞 E)ˣ,
      ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ)
    {y : Eˣ} {b x : (𝔸 E)ˣ} (hx_eq : Units.map toAdele.toMonoidHom y * (b * star b) = x)
    (hx_unit : x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ idelesUnitOff ∅) :
    ∏ w : InfinitePlace E, (x : 𝔸 E).1 w / ‖(x : 𝔸 E).1 w‖ = 1 := by sorry

lemma New.nonempty_splittingChar {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    (hE : ∀ y : E, IsOfFinOrder y → ∃ δ : (𝓞 E)ˣ,
      ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ) :
    Nonempty (SplittingChar E) := by sorry

end SplittingCharExists

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

@[simp, grind =]
lemma star_mem_placesDividing {T : ℕ} : star v ∈ placesDividing E T ↔ v ∈ placesDividing E T := by sorry

noncomputable def idOrConjInv (b : Bool) (g : Gal(Ω/E)) : Gal(Ω/E) := cond b g (conjGal g)⁻¹

private lemma idOrConjInv_true : idOrConjInv true g = g := by sorry

private lemma idOrConjInv_false : idOrConjInv false g = (conjGal g)⁻¹ := by sorry

@[simp]
lemma conjGal_conjGal : conjGal (conjGal g) = g := by sorry

lemma cmConj_conjGal_smul (x : Ω) : cmConj.toRingHom (conjGal g • x) = g • cmConj.toRingHom x := by sorry

@[fun_prop]
lemma continuous_conjGal : Continuous (conjGal (E := E)) := by sorry

@[simp]
lemma cyclotomicChar_conjGal : cyclotomicChar Ω ℓ (conjGal g) = cyclotomicChar Ω ℓ g := by sorry

lemma artinMap_star {x : (𝔸f E)ˣ} (h : artinMap Gal(Ω/E) x = g) :
    artinMap Gal(Ω/E) (star x) = conjGal g := by sorry

noncomputable def conjPlace (A : ClosurePlace) : ValuationSubring Ω := A.comap cmConj.toRingHom

variable {g}

@[simp]
lemma conjPlace_conjPlace : conjPlace (conjPlace A) = A := by sorry

lemma IsPlaceOver.conjPlace_star (h : IsPlaceOver A v) : IsPlaceOver (conjPlace A) (star v) := by sorry

lemma IsFrob.conjPlace_conjGal {q : ℕ} (hg : IsFrob A q g) :
    IsFrob (conjPlace A) q (conjGal g) := by sorry

@[simp]
lemma conjGal_mem_inertiaGroup_iff :
    conjGal g ∈ inertiaGroup Gal(Ω/E) (conjPlace A) ↔ g ∈ inertiaGroup Gal(Ω/E) A := by sorry

omit [NumberField.IsCMField E] in

lemma Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg_inertia : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ) : cyclotomicChar Ω ℓ g = 1 := by sorry

variable {C : Type*} [CommMonoid C] {S I : Set (FinPlace E)} {χ : Gal(Ω/E) →* C}

lemma IsFromU1.apply_idOrConjInv (h : IsFromU1 S I χ) (g : Gal(Ω/E)) :
    χ (idOrConjInv b g) = χ g := by sorry

lemma IsFromU1.eq_one_of_mem_decompGroup (h : IsFromU1 S I χ) (hv : v ∈ S)
    (hA : IsPlaceOver A v) (hg : g ∈ decompGroup Gal(Ω/E) A) :
    χ g = 1 := by sorry

lemma IsFromU1.eq_one_of_mem_inertiaAbove (h : IsFromU1 S I χ) (g : Gal(Ω/E))
    (hg_inertia : g ∈ inertiaAbove I.conjClosureᶜ) : χ g = 1 := by sorry

end New
