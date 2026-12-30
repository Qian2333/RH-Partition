import Lib.Adelic.Adeles.LocalFactors
import Lib.ClassField.Global.AlbertBrauerHasseNoether

namespace New

open NumberField Set Subgroup QZChar QZ Nat Algebra IsCyclotomicExtension Cohomology
  MulSemiringAction HeightOneSpectrum Polynomial Valuation IsAlgClosed ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

omit [TopologicalSpace Γ] in

lemma valuation_smul_div_sub_natCast_lt_one {A : ValuationSubring Ω} {s : Γ}
    (hs : s ∈ inertiaGroup Γ A) {ζ w : Ω} {a : ℕ} (hζ : ζ ≠ 1) (hζ_cong : A.valuation (ζ - 1) < 1)
    (ha : s • ζ = ζ ^ a) (hw : A.valuation w = 1) :
    A.valuation (s • ((ζ - 1) * w) / ((ζ - 1) * w) - a) < 1 := by sorry

lemma map_eq_one_iff_pos {M : Type*} [Monoid M] (F : ℚˣ →* M)
    (h_prime : ∀ p : ℕ, p.Prime → ∀ h0 : (p : ℚ) ≠ 0, F (Units.mk0 p h0) = 1) (h_neg : F (-1) ≠ 1)
    (x : ℚˣ) :
    F x = 1 ↔ 0 < x.val := by sorry

lemma abelianLift_artinAt_eq_toHom_iff_of_tame {ξ : QZChar Gal(Ω/ℚ)} {v : FinPlace ℚ}
    [Fact v.q.Prime] (hξ : ker ξ = cycloGalGroup v.q) (hq : 2 < v.q)
    (h_unif : IsUniformiser (placeOver v) (v.q : ℚ)) {ζ η : Ω} (hζ : IsPrimitiveRoot ζ v.q)
    (hζ_cong : (placeOver v).valuation (ζ - 1) < 1) (hη_unit : (placeOver v).valuation η = 1)
    (h_root : ((ζ - 1) * η) ^ (v.q - 1) = algebraMap ℚ Ω v.q) (k : ℤ) (g : Gal(Ω/ℚ)) (x : ℚˣ)
    (hu : v.valuation ℚ x = 1) (hx : x.val = k) :
    abelianLift ξ (artinAt Gal(Ω/ℚ) v (ideleAt v (principalIdele x))) = toHom ξ g ↔
      k = (cyclotomicCharMod Ω v.q g).val := by sorry

lemma artin_reciprocity_cyclotomic {q : ℕ} [P : Fact q.Prime] (hq : Fact (2 < q)) :
    ∃ χ : QZChar Γ,
      ker χ = (cyclotomicCharMod Ω q).ker ∧
      ∀ x : Kˣ, abelianLift χ (artinMap Γ (principalIdele x)) = 1 ↔ 0 < Algebra.norm ℚ x.val := by sorry

lemma abelianLift_add_eq_mul (χ ψ : QZChar Γ) :
    abelianLift (χ + ψ) = abelianLift χ * abelianLift ψ := by sorry

omit [MulSemiringAction Γ Ω] in
lemma QZChar.apply_pow (χ : QZChar Γ) (g : Γ) (n : ℕ) : χ.val (g ^ n) = n • χ.val g := by sorry

lemma exists_prime_dvd_orderOf {l a : ℕ} (hl : l.Prime) (ha : 1 < a) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ IsUnit (a : ZMod p) ∧ l ∣ orderOf (a : ZMod p) := by sorry

lemma exists_reciprocity_character {A : ClosurePlace} {v : FinPlace K} (hA : IsPlaceOver A v)
    {σ : Γ} (hσ : IsFrob A v.q σ) {l m : ℕ} (hl : l.Prime) (hm : m ≠ 0) :
    ∃ χ : QZChar Γ,
      (∀ y : Kˣ, abelianLift χ (artinMap Γ (principalIdele y)) = 1) ∧
      ∀ a : ℕ, l.Coprime a → a • m • χ.val σ ≠ 0 := by sorry

lemma finite_mulSupport_abelianLift_artinAt (χ : QZChar Γ) (x : Kˣ) :
    (Function.mulSupport fun v : FinPlace K ↦
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x)))).Finite := by sorry

lemma _root_.dvd_of_addOrderOf_dvd_of_forall_nsmul_ne_zero {M : Type*} [AddMonoid M] {c : M}
    {n i : ℕ} (h_ord : addOrderOf c ∣ i)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → ¬∃ a : ℕ, l.Coprime a ∧ a • n • c = 0) :
    n ∣ i := by sorry

lemma resH2_ker_cyclicClass_eq_zero {ξ χ : QZChar Γ} {x : Kˣ} (U : OpenSubgroup Γ)
    (hU : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0)
    {σ : FinPlace K → Γ} (hσ : ∀ v : FinPlace K, IsFrob (placeOver v) v.q (σ v))
    (hχ : ∀ (v : FinPlace K) (l : ℕ), l.Prime →
      l ∣ orderOf (abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))) →
      ¬∃ a : ℕ, l.Coprime a ∧
        a • orderOf (abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))) •
          χ.val (σ v) = 0) :
    (unitsModule Γ).resH2 (⟨ker χ, isOpen_ker χ⟩ : OpenSubgroup Γ)
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0 := by sorry

lemma abelianLift_artinAt_eq_of_cyclicClass_eq {ξ χ : QZChar Γ} {x y : Kˣ}
    (h_eq : cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x)) =
      cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (.ofMul y)))
    (v : FinPlace K) :
    abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x))) =
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele y))) := by sorry

private noncomputable def reciprocityChars (K : Type) [Field K] [EmbeddedNumberField K]
    [IsProGalois Γ K Ω] : AddSubgroup (QZChar Γ) :=
  ⨅ y : Kˣ, AddMonoidHom.ker
    (.mk' (fun χ : QZChar Γ ↦ (abelianLift χ (artinMap Γ (principalIdele y))).toAdd)
      fun χ ψ ↦ by simp [abelianLift_add_eq_mul])

private noncomputable def QZChar.coprimeOrderSubgroup (g : Γ) (n l : ℕ) : AddSubgroup (QZChar Γ) :=
  let primeToL : Submonoid ℕ :=
    { carrier := l.Coprime, mul_mem' := .mul_right, one_mem' := l.gcd_one_right }
  (Submodule.torsion' ℤ QZ primeToL).toAddSubgroup.comap
    (.mk' (fun χ : QZChar Γ ↦ n • χ.val g) (by simp))

lemma artin_reciprocity {ξ : QZChar Γ} {x : Kˣ} (U : OpenSubgroup Γ)
    (hU : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0) :
    abelianLift ξ (artinMap Γ (principalIdele x)) = 1 := by sorry

lemma abelianLift_artinMap_principalIdele_eq_one (χ : ↥(QZChar Γ)) (x : Kˣ)
    (h : ∀ c : Γ, IsComplexConj c → χ.val c = 0) :
    abelianLift χ (artinMap Γ (principalIdele x)) = 1 := by sorry

lemma artinMap_principalIdele_eq_one_of_isTotallyPositive {x : Kˣ} (h : IsTotallyPositive x.val) :
    artinMap Γ (principalIdele x) = 1 := by sorry

lemma abelianLift_artinMap_principalIdele_eq_one_iff {χ : ↥(QZChar Γ)}
    (h : ∀ c : Γ, IsComplexConj c → χ.val c ≠ 0) (b : Kˣ) :
    abelianLift χ (artinMap Γ (principalIdele b)) = 1 ↔ 0 < Algebra.norm ℚ b.val := by sorry

end New
