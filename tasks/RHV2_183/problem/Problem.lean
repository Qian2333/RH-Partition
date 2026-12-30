import Lib.PadicHodge.Kisin.Charts

noncomputable section

namespace New.Lift

section ChartScalars

open Period BPlus Amax Ideal IsScalarTower Algebra Witt Variety Filter NeZero

variable {p : ℕ} [ThePrime p] (c : Chart)

lemma eq_zero_of_p_pow_amaxImage {y : BPlus} (h : ∀ n : ℕ, ∃ w ∈ amaxImage, y = p ^ n * w) :
    y = 0 := by sorry

lemma map_p_pow_mul {F : Type*} [FunLike F BPlus BPlus] [AddMonoidHomClass F BPlus BPlus] (G : F)
    (n : ℕ) (y : BPlus) :
    G (p ^ n * y) = p ^ n * G y := by sorry

lemma smul_mem_amaxImage {m : FrobGal} : ∀ y ∈ amaxImage, m • y ∈ amaxImage := by sorry

namespace Chart

abbrev ainfToBPlus : Ainf →+* BPlus := algebraMap Ainf BPlus

lemma theta_z_dvd_p : theta c.z ∣ p := by sorry

lemma theta_z_ne_zero : theta c.z ≠ 0 := by sorry

def bicommutant : Subalgebra c.S BPlus :=
  Subalgebra.comap (lmul c.S BPlus)
    (Subalgebra.centralizer c.S {G : Module.End c.S BPlus | ∀ y ∈ amaxImage, G y ∈ amaxImage})

lemma mem_bicommutant_iff {y : BPlus} :
    y ∈ c.bicommutant ↔ ∀ G : BPlus →ₗ[c.S] BPlus, (∀ w ∈ amaxImage, G w ∈ amaxImage) →
      ∀ x : BPlus, G (y * x) = y * G x := by sorry

@[simp]
lemma ainfToBPlus_mem_bicommutant {c : Chart} (s : c.S) : ainfToBPlus s ∈ c.bicommutant := by sorry

lemma exists_extendToBPlus (f : Ainf →ₗ[c.S] Ainf) :
    ∃ G : BPlus →ₗ[c.S] BPlus,
      (∀ a : Ainf, G (ainfToBPlus a) = ainfToBPlus (f a)) ∧ ∀ y ∈ amaxImage, G y ∈ amaxImage := by sorry

def extendToBPlus (f : Ainf →ₗ[c.S] Ainf) : BPlus →ₗ[c.S] BPlus := (c.exists_extendToBPlus f).choose

lemma extendToBPlus_ainfToBPlus (f : Ainf →ₗ[c.S] Ainf) (a : Ainf) :
    c.extendToBPlus f (ainfToBPlus a) = ainfToBPlus (f a) := by sorry

lemma extendToBPlus_mem_amaxImage (f : Ainf →ₗ[c.S] Ainf) :
    ∀ y ∈ amaxImage, c.extendToBPlus f y ∈ amaxImage := by sorry

lemma extendToBPlus_mul {y : BPlus} (f : Ainf →ₗ[c.S] Ainf) (hy : y ∈ c.bicommutant) (x : BPlus) :
    c.extendToBPlus f (y * x) = y * c.extendToBPlus f x := by sorry

abbrev extendedCoord (i : c.adicBasis.Index) : BPlus →ₗ[c.S] BPlus :=
  c.extendToBPlus (Algebra.linearMap c.S Ainf ∘ₗ c.adicBasis.coord i)

lemma eq_zero_of_map_ainfToBPlus_eq_zero {y : BPlus} (G : BPlus →+ BPlus)
    (hG_amax : ∀ y ∈ amaxImage, G y ∈ amaxImage) (hG_ainf : ∀ a : Ainf, G (ainfToBPlus a) = 0) :
    G y = 0 := by sorry

lemma smul_extendToBPlus_mem_bicommutant {m : FrobGal} {y : BPlus} {f : Ainf →ₗ[c.S] Ainf}
    (hf : ∀ a : Ainf, m • f a ∈ c.S) :
    m • c.extendToBPlus f y ∈ c.bicommutant := by sorry

lemma extendedCoord_mem_bicommutant (i : c.adicBasis.Index) (y : BPlus) :
    c.extendedCoord i y ∈ c.bicommutant := by sorry

lemma mem_bicommutant_of_mul {u v : BPlus} (hv : v ∈ c.bicommutant) (hv_ne : v ≠ 0)
    (hvu : v * u ∈ c.bicommutant) : u ∈ c.bicommutant := by sorry

lemma exists_bicommutant_mul_p_eq_one : ∃ u ∈ c.bicommutant, u * p = 1 := by sorry

lemma extendedCoord_oneIndex_eq_self {y : BPlus} (hy : y ∈ c.bicommutant) :
    c.extendedCoord c.oneIndex y = y := by sorry

def adjoinEDivP : Subalgebra c.S BPlus :=
  Algebra.adjoin c.S {x : BPlus | (p : BPlus) * x = ainfToBPlus c.E}

theorem adjoinEDivP_le_bicommutant : c.adjoinEDivP ≤ c.bicommutant := by sorry

def adjoinEDivPClosure : Set BPlus :=
  {y : BPlus | ∃ m : ℕ, ∀ n : ℕ, ∃ s ∈ c.adjoinEDivP, ∃ w ∈ amaxImage,
    (p : BPlus) ^ m * y = s + (p : BPlus) ^ n * w}

theorem extendedCoord_oneIndex_aeval_mem_adjoinEDivP (P : Polynomial Ainf) :
    c.extendedCoord c.oneIndex (algebraMap Amax BPlus (Polynomial.aeval Amax.xiDivP P)) ∈
      c.adjoinEDivP := by sorry

theorem adjoinEDivPClosure_eq_bicommutant : c.adjoinEDivPClosure = c.bicommutant := by sorry

lemma eventually_approx_sum_extendedCoord (y : BPlus) (m : ℕ) :
    ∀ᶠ F : Finset c.adicBasis.Index in Filter.atTop, ∃ w ∈ amaxImage,
      y - ∑ i ∈ F, c.adicBasis.b i • c.extendedCoord i y = p ^ m * w := by sorry

lemma frobEnd_mem_bicommutant {y : BPlus} (hy : y ∈ c.bicommutant) :
    frobEnd y ∈ c.bicommutant := by sorry

lemma exists_bicommutant_mul_phi_E_eq_one : ∃ u ∈ c.bicommutant, u * ainfToBPlus (c.φ c.E) = 1 := by sorry

lemma exists_pow_mul_extendedCoord_eq_add (ν : c.S) (hν : ∃ b : Ainf, ν.val ∣ xi - p * b) (b : Amax)
    (M : ℕ) :
    ∃ s : c.S, ∃ w ∈ c.bicommutant,
      p ^ M * c.extendedCoord c.oneIndex (algebraMap Amax BPlus b) =
        ainfToBPlus s + ainfToBPlus ν ^ M * w := by sorry

lemma eventually_exists_pow_mul_eq_add_z_mul {y : BPlus} (hy : y ∈ c.bicommutant) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ w : WittFq c.f, ∃ x ∈ c.bicommutant,
      p ^ m * y = ainfToBPlus (algebraMap (WittFq c.f) Ainf w) + ainfToBPlus c.z * x := by sorry

lemma z_dvd_sub {y : BPlus} {g : Gp p} (hg : FixesLambda c.f g) (hy : y ∈ c.bicommutant) :
    ainfToBPlus c.z ∣ g • y - y := by sorry

lemma eq_zero_of_z_pow_dvd {y : BPlus} (h_dvd : ∀ n : ℕ, ainfToBPlus c.z ^ n ∣ y) : y = 0 := by sorry

lemma dvd_of_dvd_E_pow_mul {y a : Ainf} {k : ℕ} (hy_p : ¬(p : Ainf) ∣ y)
    (hy_xi : ∃ b : Ainf, y ∣ xi - p * b) (hy_theta : theta y ≠ 0)
    (h_dvd : ainfToBPlus y ∣ ainfToBPlus (c.E ^ k * a)) : y ∣ a := by sorry

lemma z_dvd_of_dvd_E_pow_mul {k : ℕ} {a : Ainf}
    (h : ainfToBPlus c.z ∣ ainfToBPlus (c.E ^ k * a)) :
    c.z.val ∣ a := by sorry

end Chart

end ChartScalars

end New.Lift

end
