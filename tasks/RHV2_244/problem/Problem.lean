import Lib.General.Algebra.FittingIdealsAndLengths

open IsDiscreteValuationRing Matrix Module Submodule Fintype Ideal LinearMap

lemma New.Selmer.exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι]
    [DecidableEq ι] [Ring A] [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {p : O} (hp : p ≠ 0) {b : ℕ∞}
    (hb : b < addVal O p) {Z : Submodule O (ι → d → QuotSpan p)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → QuotSpan p, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by sorry

namespace New.Selmer

variable {O : Type} [CommRing O] [DVR O]

variable (O) in

abbrev DivisibleQuot : Type := FractionRing O ⧸ (1 : Submodule O (FractionRing O))

noncomputable def divQuot (a : O) : QuotSpan a →ₗ[O] DivisibleQuot O :=
  (Ideal.span {a}).liftQ ((1 : Submodule O (FractionRing O)).mkQ ∘ₗ
      LinearMap.toSpanSingleton O (FractionRing O) (algebraMap O (FractionRing O) a)⁻¹)
    (by
      rw [Ideal.span_singleton_le_iff_mem, mem_ker, LinearMap.comp_apply]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (Submodule.Quotient.mk_eq_zero _).2 (mem_one.2 ⟨1, by simp [Algebra.smul_def, ha]⟩))

lemma divQuot_mk (a t : O) : divQuot a (Ideal.Quotient.mk _ t) =
    Submodule.Quotient.mk (t • (algebraMap O (FractionRing O) a)⁻¹) := by sorry

lemma divQuot_injective {a : O} (ha : a ≠ 0) : Function.Injective (divQuot a) := by sorry

lemma exists_divQuot_eq {a : O} (ha : a ≠ 0) {y : DivisibleQuot O} (hy : a • y = 0) :
    ∃ x : QuotSpan a, divQuot a x = y := by sorry

lemma exists_smul_eq_zero_divisibleQuot (y : DivisibleQuot O) : ∃ d : O, d ≠ 0 ∧ d • y = 0 := by sorry

lemma addVal_le_length_torsionBy {X : Type} [AddCommGroup X] [Module O X] {a : O}
    (hX : ∀ z : X, ∃ a' : O, a' ≠ 0 ∧ a' • z = 0) (h_ne : torsionBy O X a ≠ ⊤) :
    addVal O a ≤ length O (torsionBy O X a) := by sorry

lemma exists_rows_addVal_det_le_of_divisible {ι A d : Type} [Fintype ι] [DecidableEq ι] [Ring A]
    [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → DivisibleQuot O)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → DivisibleQuot O, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by sorry

end New.Selmer
