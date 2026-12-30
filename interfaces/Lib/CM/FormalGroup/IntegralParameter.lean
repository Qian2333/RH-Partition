import Lib.CM.Integrality.TorsionValues

section IntegralParameter

open PowerSeries WithPiTopology

namespace New

variable {p : ℕ} [Fact p.Prime]

lemma seriesToCp_eq_map (g : (valRingCp p)⟦X⟧) :
    seriesToCp g = PowerSeries.map (valRingCp p).subtype g := by sorry

lemma coeff_seriesToCp (n : ℕ) (g : (valRingCp p)⟦X⟧) :
    coeff n (seriesToCp g) = (coeff n g : valRingCp p) := by sorry

lemma constantCoeff_seriesToCp (g : (valRingCp p)⟦X⟧) :
    constantCoeff (seriesToCp g) = (constantCoeff g : valRingCp p) := by sorry

lemma derivative_seriesToCp (g : (valRingCp p)⟦X⟧) :
    d⁄dX (seriesToCp g) = seriesToCp (d⁄dX g) := by sorry

structure IsSeriesGenerator (A : Subring ℂ_[p]⟦X⟧) (T : ℂ_[p]⟦X⟧) : Prop where

  constantCoeff_eq_zero : constantCoeff T = 0

  coeff_one : coeff 1 T = 1

  mem_iff (f : ℂ_[p]⟦X⟧) : f ∈ A ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst T (seriesToCp g)

@[simp]
lemma constantCoeff_rescale {a : ℂ_[p]} {f : ℂ_[p]⟦X⟧} :
    (rescale a f).constantCoeff = f.constantCoeff := by sorry

@[simp]
lemma rescale_smul {a c : ℂ_[p]} {f : ℂ_[p]⟦X⟧} : rescale a (c • f) = c • rescale a f := by sorry

@[simp]
lemma constantCoeff_subst_eq {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    constantCoeff (f.subst T) = f.constantCoeff := by sorry

lemma coeff_one_subst {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    coeff 1 (f.subst T) = f.coeff 1 * T.coeff 1 := by sorry

lemma rescale_subst {a : ℂ_[p]} {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    rescale a (f.subst T) = f.subst (rescale a T) := by sorry

lemma subst_seriesToCp_subst {T : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) {F : (valRingCp p)⟦X⟧}
    (hF₀ : constantCoeff F = 0) (G : (valRingCp p)⟦X⟧) :
    subst T (seriesToCp (subst F G)) = subst (subst T (seriesToCp F)) (seriesToCp G) := by sorry

@[fun_prop]
lemma continuous_subst {T : ℂ_[p]⟦X⟧} (hT : HasSubst T) :
    Continuous (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧) := by sorry

namespace IsSeriesGenerator

variable {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}

lemma exists_subst_inverse (hB : IsSeriesGenerator B T) :
    ∃ Z : ℂ_[p]⟦X⟧,
      constantCoeff Z = 0 ∧
      subst Z T = X ∧
      subst T Z = X ∧
      ∀ {f : ℂ_[p]⟦X⟧}, f ∈ B ↔ subst Z f ∈ seriesToCp.range := by sorry

lemma generator_mem (hB : IsSeriesGenerator B T) : T ∈ B := by sorry

lemma smul_mem (hB : IsSeriesGenerator B T) {c : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hc : ‖c‖ ≤ 1)
    (hf : f ∈ B) : c • f ∈ B := by sorry

lemma norm_constantCoeff_le_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) :
    ‖f.constantCoeff‖ ≤ 1 := by sorry

lemma norm_coeff_one_le_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) :
    ‖f.coeff 1‖ ≤ 1 := by sorry

lemma norm_constantCoeff_le_one_and_norm_coeff_one_le_one (hB : IsSeriesGenerator B T)
    {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) :
    ‖f.constantCoeff‖ ≤ 1 ∧ ‖f.coeff 1‖ ≤ 1 := by sorry

lemma of_mem (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) (hf₀ : f.constantCoeff = 0)
    (hf₁ : f.coeff 1 = 1) : IsSeriesGenerator B f := by sorry

lemma exists_mul_eq_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B)
    (h_norm : ‖f.constantCoeff‖ = 1) : ∃ v ∈ B, f * v = 1 := by sorry

lemma rescale_mem (hB : IsSeriesGenerator B T) {a : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hT : rescale a T ∈ B)
    (hf : f ∈ B) : rescale a f ∈ B := by sorry

end IsSeriesGenerator

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

noncomputable def integralSeriesRing : Subring ℂ_[p]⟦X⟧ :=
  ((substAlgHom (a := taylorVia ιₚ C.translatedY)
    (.of_constantCoeff_zero' (by simp))).toRingHom.comp (seriesToCp (p := p))).range

lemma mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} : f ∈ C.integralSeriesRing ↔
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) := by sorry

lemma isSeriesGenerator_translatedY :
    IsSeriesGenerator C.integralSeriesRing (taylorVia ιₚ C.translatedY) := by sorry

variable [PrimeSevenModEight d]

omit [PadicPlace p] in

lemma _root_.New.exists_isRoot_cubic_constantCoeff_eq_zero (a : valRingCp p) :
    ∃ y : (valRingCp p)⟦X⟧,
      (⟨1, 0, 1 - .C a * X, -X * X⟩ : Cubic (valRingCp p)⟦X⟧).toPoly.IsRoot y ∧
      constantCoeff y = 0 := by sorry

lemma taylorVia_translatedX_mem_integralSeriesRing :
    taylorVia ιₚ C.translatedX ∈ C.integralSeriesRing := by sorry

lemma derivative_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    d⁄dX f ∈ C.integralSeriesRing := by sorry

end CMLattice

end New

end IntegralParameter

section SeriesParts

open PowerSeries Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {m r n : ℕ} {f T : ℂ_[p]⟦X⟧}

lemma seriesToCp_injective : Function.Injective (seriesToCp : (valRingCp p)⟦X⟧ → ℂ_[p]⟦X⟧) := by sorry

noncomputable def congruencePart (m r : ℕ) (f : ℂ_[p]⟦X⟧) : ℂ_[p]⟦X⟧ :=
  mk fun n ↦ if n ≡ r [MOD m] then f.coeff n else 0

lemma coeff_congruencePart (f : ℂ_[p]⟦X⟧) :
    coeff n (congruencePart m r f) = if n ≡ r [MOD m] then coeff n f else 0 := by sorry

lemma congruencePart_congruencePart (f : ℂ_[p]⟦X⟧) :
    congruencePart m r (congruencePart m r f) = congruencePart m r f := by sorry

lemma congruencePart_rescale (a : ℂ_[p]) (f : ℂ_[p]⟦X⟧) :
    congruencePart m r (rescale a f) = rescale a (congruencePart m r f) := by sorry

lemma rescale_congruencePart_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ m = 1) (r : ℕ) (f : ℂ_[p]⟦X⟧) :
    rescale ζ (congruencePart m r f) = ζ ^ r • congruencePart m r f := by sorry

lemma congruencePart_eq_sum {m : ℕ} [NeZero m] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ m) (r : ℕ)
    (f : ℂ_[p]⟦X⟧) :
    congruencePart m r f = (m : ℂ_[p])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • rescale (ζ ^ i) f := by sorry

lemma congruencePart_subst {m : ℕ} {T : ℂ_[p]⟦X⟧} [NeZero m] (hT₀ : constantCoeff T = 0)
    (hT : congruencePart m 1 T = T) (r : ℕ) (g : ℂ_[p]⟦X⟧) :
    congruencePart m r (subst T g) = subst T (congruencePart m r g) := by sorry

lemma IsSeriesGenerator.subst_injective {T : ℂ_[p]⟦X⟧} {B : Subring ℂ_[p]⟦X⟧}
    (hT : IsSeriesGenerator B T) : (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧).Injective := by sorry

variable (p) in

def integralBelow (n : ℕ) : Subring ℂ_[p]⟦X⟧ where
  carrier := {f : ℂ_[p]⟦X⟧ | ∀ k < n, coeff k f ∈ valRingCp p}
  zero_mem' k _ := by simp
  one_mem' k _ := by simp [coeff_one, apply_ite (· ∈ valRingCp p)]
  add_mem' hf hg k hk := by simpa using add_mem (hf k hk) (hg k hk)
  neg_mem' hf k hk := by simpa using hf k hk
  mul_mem' hf hg k hk := by
    rw [coeff_mul]
    refine sum_mem fun ⟨i, j⟩ hij ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact mul_mem (hf i (by omega)) (hg j (by omega))

lemma mem_integralBelow : f ∈ integralBelow p n ↔ ∀ k < n, ‖coeff k f‖ ≤ 1 := by sorry

lemma X_mul_mem_integralBelow : X * f ∈ integralBelow p (n + 1) ↔ f ∈ integralBelow p n := by sorry

lemma subst_seriesToCp_mem_integralBelow (hT₀ : constantCoeff T = 0) (hT : T ∈ integralBelow p n)
    (g : (valRingCp p)⟦X⟧) : subst T (seriesToCp g) ∈ integralBelow p n := by sorry

lemma integralBelow_anti {k n : ℕ} (hkn : k ≤ n) : integralBelow p n ≤ integralBelow p k := by sorry

lemma norm_pow_sub_one_eq_one {π : ℂ_[p]} (hπ : ‖π‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖π ^ n - 1‖ = 1 := by sorry

lemma mem_range_seriesToCp_of_rescale_eq {π : ℂ_[p]} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) {Y : ℂ_[p]⟦X⟧}
    (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1) {G : (valRingCp p)⟦X⟧} (hG : X ^ 2 ∣ G - X)
    (h_rescale : rescale π Y = π • subst Y (seriesToCp G)) : Y ∈ seriesToCp.range := by sorry

lemma exists_rescale_eq_smul_X_sub_X_pow {m : ℕ} (hm : m ≠ 0) {π : valRingCp p} (hπ₀ : π ≠ 0)
    {g : (valRingCp p)⟦X⟧} (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * m)
    (hg₁ : coeff 1 g = π) {b₁ : (valRingCp p)ˣ} (hb₁ : coeff (1 + m) g = b₁) {ϖ : ℂ_[p]}
    (hϖ : ϖ ^ m = (π * -b₁⁻¹ : valRingCp p)) :
    ∃ E : (valRingCp p)⟦X⟧,
      X ^ 2 ∣ E ∧
      rescale ϖ (seriesToCp g) = (ϖ * π) • seriesToCp (X - X ^ (1 + m) + C π * E) := by sorry

lemma C_dvd_sub_X_of_rescale_eq {R : Type*} [CommRing R] [IsDomain R] {π : R} (hπ₀ : π ≠ 0)
    {Y W : R⟦X⟧} (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale π Y = π • W) : C π ∣ W - X := by sorry

lemma C_dvd_sub_pow_sub_X_of_rescale_eq {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ₀ : π ≠ 0) {q : ℕ} {E S : R⟦X⟧} (hS₀ : constantCoeff S = 0) (hS₁ : coeff 1 S = 1)
    (h_rescale : rescale π S = π • subst S (X - X ^ q + C π * E)) : C π ∣ S - S ^ q - X := by sorry

lemma mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow {π : valRingCp p} (hπ₀ : π ≠ 0)
    (hπ : ‖(π : ℂ_[p])‖ < 1) {q : ℕ} (hq : 1 < q) {E : (valRingCp p)⟦X⟧} (hE : X ^ 2 ∣ E)
    {Y : ℂ_[p]⟦X⟧} (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale (π : ℂ_[p]) Y = (π : ℂ_[p]) • subst Y (seriesToCp (X - X ^ q + C π * E))) :
    Y ∈ seriesToCp.range := by sorry

lemma exists_seriesToCp_eq_of_rescale_eq {π : valRingCp p} (hπ₀ : π ≠ 0) (hπ : ‖(π : ℂ_[p])‖ < 1)
    {q : ℕ} (hq : 1 < q) {E : (valRingCp p)⟦X⟧} (hE : X ^ 2 ∣ E) {Y : ℂ_[p]⟦X⟧}
    (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale (π : ℂ_[p]) Y = (π : ℂ_[p]) • subst Y (seriesToCp (X - X ^ q + C π * E))) :
    ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = Y ∧ C π ∣ S - S ^ q - X := by sorry

lemma eq_sum_pow_of_sub_pow_eq {R : Type*} [CommRing R] [CharP R p] {x s : R} {e : ℕ}
    (hs : s - s ^ p ^ e = x) (B : ℕ) : s = ∑ l ∈ range B, x ^ p ^ (e * l) + s ^ p ^ (e * B) := by sorry

open scoped Classical in

lemma coeff_eq_of_sub_pow_eq_X {R : Type*} [CommRing R] [CharP R p] {S : R⟦X⟧} {e : ℕ}
    (he : e ≠ 0) (hS₀ : constantCoeff S = 0) (hS : S - S ^ p ^ e = X) (n : ℕ) :
    coeff n S = if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 := by sorry

open scoped Classical in

lemma dvd_coeff_sub_of_C_dvd_sub_pow_sub_X {R : Type*} [CommRing R] {π : R} (hπ : ¬IsUnit π)
    (hπp : π ∣ p) {S : R⟦X⟧} {e : ℕ} (he : e ≠ 0) (hS₀ : constantCoeff S = 0)
    (hS : C π ∣ S - S ^ p ^ e - X) (n : ℕ) :
    π ∣ coeff n S - if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 := by sorry

end New

end SeriesParts
