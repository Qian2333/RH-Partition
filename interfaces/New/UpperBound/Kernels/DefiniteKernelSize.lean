import New.OneLift.ComparisonOperator.DeterminantProducts
import New.UpperBound.Kernels.ThetaLiftGauge

noncomputable section

namespace New.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

lemma modKernelStdSpace_embFin_mul {a b : AutChar E} {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ)
    (hb : b.HasWeight e' ψ') (𝔪 : Modulus E) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × N × L) ℂ) (γ : U (stdSpace E L).J)
    (γ' : U (stdSpace E N).J) (g : Gf E L) (h : Gf E N) :
    modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q
        (1, (stdSpace E L).embFin γ * g) ((stdSpace E N).embFin γ' * h) =
      (∏ τ : InfinitePlace E,
          Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) *
        modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ
          (twoSidedSubst (fun τ : InfinitePlace E ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (γ : Matrix L L E).map (Φ τ)) Q) (1, g) h := by sorry

omit [WeilData E]

lemma blockSumOne_mem_integralAbove {p : ℕ} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ integralAbove L p) (hg' : g' ∈ integralAbove N p) :
    U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by sorry

lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by sorry

lemma blockSumOne_mul_mem_integralAbove {p : ℕ} {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J}
    {g : Gf E L} {g' : Gf E N} (hg : stdEmbFin γ * g ∈ integralAbove L p)
    (hg' : stdEmbFin γ' * g' ∈ integralAbove N p) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by sorry

noncomputable def modKernelScale (L N : Type) [Fintype L] [Fintype N] {P : Parameters} (D : Data P)
    (d : ℕ) : ℂ :=
  (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) *
    P.vacuumScale D.towerExp ^ card (N × L) * (D.M ^ 2 * P.d * P.jetScale D.towerExp) ^ d

variable (L N) in
omit [DecidableEq L] [DecidableEq N] in
lemma modKernelScale_ne_zero {P : Parameters} (D : Data P) (d : ℕ) :
    modKernelScale L N D d ≠ 0 := by sorry

lemma jet_jetSeries_pairWeil_vacuumDatum {P : Parameters} {D : Data P} {d : ℕ} {a b : AutChar D.E}
    {𝔪 : Modulus D.E} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ} (hQ : Q.IsHomogeneous d) (g : Gf D.E L)
    (h : Gf D.E N) (s t : ℂ) :
    jet ℂ Q (((stdSpace D.E L).hom (stdSpace D.E N)).jetSeries t
        (pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
          (s • (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val))) =
      s * t ^ d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by sorry

lemma norm_modKernelScale_mul_modKernelStdSpace_le_one {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by sorry

lemma norm_map_eval_le_of_isHomogeneous {ι : Type*} {Q : MvPolynomial ι ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {ρ B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) {t : ℝ} (ht : 0 < t)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖σ (z i)‖ ≤ t * ρ) :
    ‖σ (Q.eval z)‖ ≤ B * t ^ d := by sorry

lemma norm_map_sq_div_bigOmega_mul_le {P : Parameters} {D : Data P} {d : ℕ} (hd : d ≤ D.M)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2) ≤ (D.M ^ 4) ^ 2 := by sorry

lemma hasConjugateGrowth_of_isHomogeneous {P : Parameters} {D : Data P} {d : ℕ} {ι : Type*}
    [Fintype ι] {Q : MvPolynomial ι ℂ} (hd : d ≤ D.M) (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B) :
    HasConjugateGrowth σ Q (‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp) d 0 B := by sorry

lemma M_pow_mul_card_mul_exp_le {P : Parameters} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp D.x₁ := by sorry

lemma norm_modKernelScale_mul_modKernelStdSpace_le {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      exp D.x₁ * A * B := by sorry

variable (L N) in

structure IsModKernelScale {P : Parameters} (D : Data P) (d : ℕ) (c : ℂ) : Prop where

  norm_le_one {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1

  norm_map_le {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ exp D.x₁ * A * B

lemma exists_ne_zero_isModKernelScale (L N : Type) [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq N] {P : Parameters} (D : Data P) (d : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ IsModKernelScale L N D d c := by sorry

end New.Rows

end
