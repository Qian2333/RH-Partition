import Lib.General.Algebra.MultivariatePolynomials
import Lib.PadicComparison.Descent.TestCategory

namespace New.Variety

open PrimeSpectrum Polynomial CommRingCat Ideal.Quotient IsLocalization IsLocalRing
  IsAbsIntegrallyClosed Submodule
  Algebra AlgebraMonoidAlgebra Pointwise IsScalarTower Subring Set Filter algebraMap

variable {ι A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A B]
  [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D] [IsScalarTower A B D]
  (I : Ideal A) [IsScalarTower A C D] (t : B) (s : C) [Away t D] [Away s D]

lemma eventually_mem_span_closure (f : ι → D) (z : D) (hz : z ∈ span A (range f)) :
    ∀ᶠ (T : Finset ι) (S : Finset A) in atTop, z ∈ span (Subring.closure (S : Set A)) (f '' T) := by sorry

private lemma eventually_zpow_mul_mem_range (τ : Dˣ) (hτ : (t : D) = τ) (x : D) :
    ∀ᶠ j : ℤ in atTop, IsInteger B (((τ ^ j : Dˣ) : D) * x) := by sorry

private lemma mem_span_range_zpowers_of_mem_adjoin (τ : Dˣ) {x : D}
    (hx : x ∈ A[(τ : D), ((τ⁻¹ : Dˣ) : D)]) :
    x ∈ span A (range ((Units.coeHom D).comp (zpowersHom Dˣ τ))) := by sorry

private lemma exists_finset_subset_span_of_isIntegral (L : Subalgebra A D)
    (hD : ∀ x : D, IsIntegral L x) (G : Set D) [Finite G] :
    ∃ S : Finset D, insert 1 G ∪ S * S ⊆ ↑(span L (S : Set D)) := by sorry

private lemma exists_pow_le_of_mul_le {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    (M : ℤ → ℤ → Submodule S R) (k : ℤ) (h_one : (1 : R) ∈ M (-k) k)
    (h_mul : ∀ a b c d : ℤ, M a b * M c d ≤ M (a + c + -k) (b + d + k)) (n : ℕ) :
    ∃ i j : ℤ, M (-k) k ^ n ≤ M i j := by sorry

omit [Algebra B D] [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] in

private lemma exists_pow_smul_mem_range_of_pow_succ_smul_mem_range (R : Subring A)
    (F : Submodule R D) [IsNoetherian R F] (φ : B × C →ₗ[A] D) (ϖ : A) :
    ∃ k : ℕ, ∀ z : F, ϖ ^ (k + 1) • z.val ∈ φ.range.restrictScalars R →
      ϖ ^ k • z.val ∈ φ.range.restrictScalars R := by sorry

private lemma Icc_subset_Icc_union_Icc_union_Icc (i j k : ℤ) :
    Icc i j ⊆ Icc k j ∪ Icc i (-k) ∪ Icc (-k) k := by sorry

lemma exists_isNoetherian_pow_le_fg (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x) (G : Set D) [Finite G] :
    ∃ (R : Subring A) (Y : Submodule R D),

      insert 1 G ⊆ Y ∧
      IsNoetherian R Y ∧

      ∀ n : ℕ, ∃ P : Submodule R D, P ≤ (IsScalarTower.toAlgHom R B D).toLinearMap.range ∧
        ∃ Q : Submodule R D, Q ≤ (IsScalarTower.toAlgHom R C D).toLinearMap.range ∧
        ∃ M : Submodule R D, M ∈ Icc (Y ^ n) (P ⊔ Q ⊔ Y) ∧
        M.FG ∧
        P * Q ≤ M := by sorry

lemma exists_common_lift_of_isIdempotentElem (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x)
    (hA : ∀ (x : B) (y : C), (x : D) = y → (x, y) ∈ range (algebraMap A (B × C))) {x : B} {y : C}
    (hx : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A B)) x))
    (hy : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A C)) y)) {ϖ : A} (hϖ : ϖ ∈ I)
    {α β : D} (hα : (x : D) * (1 - y) = ϖ • α) (hβ : (y : D) * (1 - x) = ϖ • β) :
    ∃ k : A,
      (k : B ⧸ I.map (algebraMap A B)) = Ideal.Quotient.mk (I.map (algebraMap A B)) x ∧
      (k : C ⧸ I.map (algebraMap A C)) = Ideal.Quotient.mk (I.map (algebraMap A C)) y := by sorry

lemma exists_pow_eq_mul_of_local (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x) [IsAbsIntegrallyClosedLocal A] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : A)) {ϖ : A} (hϖ : ¬IsUnit ϖ) {w G : D} (hw : w ^ ℓ = 1 + ϖ • G) :
    ∃ (a : B) (b : C) (c : D), (w * (1 + ϖ • c)) ^ ℓ = (1 + ϖ • a : B) * (1 + ϖ • b : C) := by sorry

private lemma isPrimitiveRoot_map_of_isRoot_cyclotomic {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) {ζ : A}
    (hζ : (cyclotomic ℓ A).IsRoot ζ) {S : Type} [CommRing S] [IsDomain S] (ψ : A →+* S) :
    IsPrimitiveRoot (ψ ζ) ℓ := by sorry

private lemma exists_locallyConstant_sub_pow_mem_of_pow_eq_one {ℓ : ℕ} [NeZero ℓ]
    (hℓ : IsUnit (ℓ : A)) {ζ : A} (hζ : (cyclotomic ℓ A).IsRoot ζ) {S : Type} [CommRing S]
    [Algebra A S] {y : S} (hy : y ^ ℓ = 1) :
    ∃ e : LocallyConstant (PrimeSpectrum S) ℕ, ∀ p : PrimeSpectrum S,
      y - algebraMap A S ζ ^ e p ∈ p.asIdeal := by sorry

lemma exists_locallyConstant_eq_sub_of_pow_eq_mul [IsDomain A] [IsDomain D] {ℓ : ℕ} [ThePrime ℓ]
    (hℓ : IsUnit (ℓ : A)) [IsAbsIntegrallyClosed A] [IsAbsIntegrallyClosed B]
    [IsAbsIntegrallyClosed C] {J : Ideal B} {L : Ideal C} {K : Ideal D}
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    (h_factor : ∀ w : D ⧸ K, w ^ ℓ = 1 → ∃ (a : B) (b : C) (W : D),
      W ^ ℓ = a * b ∧ mk J a = 1 ∧ mk L b = 1 ∧ w = mk K W)
    (v : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (D ⧸ K))) :
    ∃ (a : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (B ⧸ J)))
      (b : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (C ⧸ L))),
      v = (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (J.quotientMap K (algebraMap B D) hJK)) a -
        (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (L.quotientMap K (algebraMap C D) hLK)) b := by sorry

def IsLineChartCase {R : Type} [CommRing R] (I : Ideal R) (a : R) : Prop :=
  a * (a - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : R, ε + r * ε ^ 2 = 1

omit [Away s D] in

private lemma exists_pow_eq_mul_of_away {a : A} (ha : algebraMap A B a * (1 - t) = 1)
    (ha_sub : (algebraMap A C a - 1) * (s - 1) = 1) [Away a B] (h_case : IsLineChartCase I a)
    (h_no_unit : ¬∃ i ∈ I, IsUnit (algebraMap A D i)) {ℓ : ℕ} {w G : D} {ϖ : A} (hϖ : ϖ ∈ I)
    (hG : w ^ ℓ - 1 = algebraMap A D ϖ * G) :
    ∃ (e : B) (f : C), w ^ ℓ = (1 + ϖ • e : B) * (1 + ϖ • f : C) := by sorry

lemma exists_eq_basicOpen_of_isClopen_of_preimage_eq (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x)
    (hA_onto : ∀ (x : B) (y : C), (x : D) = y → (x, y) ∈ range (algebraMap A (B × C)))
    (hI : ∀ {E : Type} [CommRing E] (ψ : A →+* E), ∀ x ∈ I.map ψ, ∃ i ∈ I, ψ i ∣ x)
    {J : Ideal B} {L : Ideal C} {K : Ideal D} (hJ : I.map (algebraMap A B) = J)
    (hL : I.map (algebraMap A C) = L) (hK : I.map (algebraMap A D) = K)
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    {x : Set (PrimeSpectrum (B ⧸ J))} {y : Set (PrimeSpectrum (C ⧸ L))}
    (hx : IsClopen x) (hy : IsClopen y)
    (h_preimage : PrimeSpectrum.comap (J.quotientMap K (algebraMap B D) hJK) ⁻¹' x =
      PrimeSpectrum.comap (L.quotientMap K (algebraMap C D) hLK) ⁻¹' y) :
    ∃ k : A, x = basicOpen (k : B ⧸ J) ∧ y = basicOpen (k : C ⧸ L) := by sorry

lemma exists_eq_locConstSpec_map_sub_map (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x)
    [IsDomain A] [IsDomain D] {ℓ : ℕ} [ThePrime ℓ] (hℓ : IsUnit (ℓ : A))
    [IsAbsIntegrallyClosed A] [IsAbsIntegrallyClosed B] [IsAbsIntegrallyClosed C]
    (h_cases : (∃ a : A, algebraMap A B a * (1 - t) = 1 ∧ (algebraMap A C a - 1) * (s - 1) = 1 ∧
      Away a B ∧ IsLineChartCase I a) ∨ IsAbsIntegrallyClosedLocal A)
    (hI : ∀ {E : Type} [CommRing E] (ψ : A →+* E), ∀ x ∈ I.map ψ, ∃ i ∈ I, ψ i ∣ x)
    {J : Ideal B} {L : Ideal C} {K : Ideal D} (hJ : I.map (algebraMap A B) = J)
    (hL : I.map (algebraMap A C) = L) (hK : I.map (algebraMap A D) = K)
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    (u : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (D ⧸ K))) :
    ∃ (a : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (B ⧸ J)))
      (b : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (C ⧸ L))),
      u = (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (J.quotientMap K (algebraMap B D) hJK)) a -
        (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (L.quotientMap K (algebraMap C D) hLK)) b := by sorry

end New.Variety
