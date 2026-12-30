import Lib.Adelic.TraceFormula.Convergence
import Lib.Adelic.TraceFormula.CoprimeFactors

open MeasureTheory Matrix Polynomial Filter Topology

noncomputable section

namespace New

lemma exists_isCoprime_mul_of_not_irreducible {F : Type} [Field F] {R : F[X]} (h_monic : R.Monic)
    (h_red : ¬Irreducible R) (h_pow : ∀ (Q : F[X]) (j : ℕ), 1 < j → R ≠ Q ^ j) :
    ∃ A B : F[X], IsCoprime A B ∧ ¬IsUnit A ∧ ¬IsUnit B ∧ R = A * B := by sorry

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) {B : ℕ} {k : GInf E s → ℂ}

lemma charpoly_atPlace_conj_ratEmbed (w : FinPlace E) (γ : U V.J) (x : G E s) :
    ((x⁻¹ * V.ratEmbed γ * x).2.atPlace w).1.charpoly
      = (γ : Matrix n n E).charpoly.map (algebraMap E (LocField w)) := by sorry

lemma tsum_polyTerm_ratEmbed_mul (φ : Gf E n → ℂ) (S : Set E[X]) (δ : U V.J) (x : G E s) :
    ∑' γ : U V.J, V.polyTerm k φ S γ (V.ratEmbed δ * x) = ∑' γ : U V.J, V.polyTerm k φ S γ x := by sorry

variable [Nonempty n]

omit [Nonempty n] in

lemma measurable_tsum_polyTerm (hk : Measurable k) (φ : TestFunction (Gf E n)) (S : Set E[X]) :
    Measurable fun x : G E s ↦ ∑' γ : U V.J, V.polyTerm k φ S γ x := by sorry

lemma integrable_tsum_polyTerm (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (φ : TestFunction (Gf E n)) (S : Set E[X]) :
    Integrable (fun x : G E s ↦ ∑' γ : U V.J, V.polyTerm k φ S γ x) V.quotMeasure := by sorry

def geometricSide (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k) (S : Set E[X]) :
    TestFunction (Gf E n) →ₗ[ℂ] ℂ where
  toFun φ := ∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ S γ x ∂V.quotMeasure
  map_add' φ ψ := by
    rw [← integral_add (V.integrable_tsum_polyTerm hB he φ S)
      (V.integrable_tsum_polyTerm hB he ψ S)]
    congr with x
    rw [← (V.summable_polyTerm hB φ he.decay S x).tsum_add (V.summable_polyTerm hB ψ he.decay S x)]
    simp [kernelTerm, mul_add]
  map_smul' c φ := by
    simp [← integral_const_mul, ← tsum_mul_left, kernelTerm, mul_left_comm _ c]

lemma geometricSide_apply (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (φ : TestFunction (Gf E n)) : V.geometricSide hB he S φ =
      ∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ S γ x ∂V.quotMeasure := by sorry

lemma geometricSide_coe_finset (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (F : Finset E[X]) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he F φ = ∑ R ∈ F, V.geometricSide hB he {R} φ := by sorry

theorem hasSum_geometricSide (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (φ : TestFunction (Gf E n)) :
    HasSum (fun R : E[X] ↦ V.geometricSide hB he {R} φ) (V.geometricSide hB he .univ φ) := by sorry

lemma geometricSide_translate (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (g : Gf E n) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he S (TestFunction.translate (g, g) φ) = V.geometricSide hB he S φ := by sorry

lemma geometricSide_singleton_eq_zero_of_forall (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (he : IsCuspKernel B k) (w : FinPlace E) {R : E[X]}
    {φ : TestFunction (Gf E n)} (h_zero : ∀ y : Gf E n,
      (y.atPlace w).1.charpoly = R.map (algebraMap E (LocField w)) → φ.1 y = 0) :
    V.geometricSide hB he {R} φ = 0 := by sorry

theorem geometricSide_singleton_eq_zero (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (hk : IsCuspKernel B k) {w w' : FinPlace E} {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (h_cusp : IsCuspidalAt hw φ)
    (h_supp : ∀ g : Gf E n, φ.1 g ≠ 0 → HasSimpleZero (g.atPlace w')) {R : E[X]}
    (hR : ¬Irreducible R) : V.geometricSide hB hk {R} φ = 0 := by sorry

end Space

end New

end
