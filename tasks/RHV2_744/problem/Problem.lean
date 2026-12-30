import New.UpperBound.Divisibility.MarkedPrimes
import New.UpperBound.Kernels.ThetaLiftGauge

noncomputable section

namespace New.Data

section StandardData

open Finset Parameters Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

lemma natCast_notMem_and_star_notMem_piNPlaces_of_ne (hp : p ≠ D.N) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    ↑D.N ∉ w.asIdeal ∧ star w ∉ D.piNPlaces := by sorry

lemma mem_integralAfter_of_mem_admissibleTranslations {q : ℕ} {x : D.Translations} {j : ℕ}
    {δ : NumberField.RingOfIntegers P.K}
    {S : FinPlace (P.E D.towerExp) → Prop} (hx : x ∈ D.admissibleTranslations q)
    (hS : ∀ w : FinPlace D.E, S w → ↑q ∉ w.asIdeal ∧ (δ = D.piMBar ∨ ¬D.IsChosen (star w))) :
    x j ∈ integralAfter δ S := by sorry

lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S : Set (FinPlace (P.E D.towerExp))}
    (h_int : x j ∈ integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn (homX j) S (D.translateDatum x j).val = (D.translateDatum x j).val := by sorry

lemma exists_supported_translateDatum_eq {q : ℕ} {x : D.Translations}
    (hx : x ∈ D.admissibleTranslations q) :
    ∃ x' ∈ D.admissibleTranslations q ∩ D.supportedTranslations (D.M * q),
      D.translateDatum x = D.translateDatum x' := by sorry

variable {D} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

theorem chainCombination_eq_sum {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (φ : D.SourceForm) (g : ∀ j : ℕ, Gf D.E (D.X j)) :
    (chainCombination ϑ Ψ Φ D.m φ).val (g D.m) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ) (Φ x) φ (classPoints c g) D.m := by sorry

lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by sorry

end StandardData

section ChainValuation

open Finset Real

variable {P : Parameters} {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

lemma gaugeLe_chainCombination {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1) (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      Φ x j ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j) (chainCombination ϑ Ψ Φ D.m φ) := by sorry

lemma IsWeakChainDatum.gaugeLe_chain (h_weak : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by sorry

lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 := by sorry

end ChainValuation

end New.Data

section RestrictionGauge

open Matrix Finset Valued WithZero New IsSplitLevel Gf NeZero Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

seal Finset.sum in
open scoped Classical in

lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by sorry

lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) := by sorry

lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      Real.exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * Real.log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by sorry

end New.Data

end RestrictionGauge

section SourceValues

open Matrix

namespace New.Data

lemma weylGauge_le_one_iff_mem_span {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (g : Gf D.E (D.X 0)) (ζ : WeylIndex (D.X 0) D.columnCount → ℂ) :
    weylGauge D.columnCount (D.lastEntry 0) g ζ ≤ 1 ↔
      rowSubst (fun τ : D.Φ ↦ (g : Matrix (D.X 0) (D.X 0) (𝔸f D.E)).map
          (adeleExtension (ιₚ.comp (New.Φ τ))))
          (toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (ιₚ ∘ ζ)) ∈
        Submodule.span (valRingCp p) (multinomialMonomial ℂ_[p] ''
          {α | ∀ τ : D.Φ, ∑ b : D.X 0, α τ b = if τ ∈ D.aPlaces then D.a else 0}) := by sorry

end New.Data

end SourceValues

end
