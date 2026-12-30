import Lib.CM.FormalGroup.PrimeNotation
import Lib.GLn.Dual
import New.UpperBound.Kernels.JetConjugatesAndBounds
import New.UpperBound.Objects.Columns

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

def localPrimeSum (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0

def localPrimeSumTotal : ℝ := ∑ σ : D.Φ, D.localPrimeSum p (D.weight σ) σ

def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

abbrev IsSmallNonsplit : Prop := p < D.x₁ ∧ chiK P.d p ≠ 1

def IsPlusMinusOneModLifts : Prop := D.m ∣ p - 1 ∨ D.m ∣ p + 1

open scoped Classical in

def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

def ceilLogLifts : ℕ := p.clog D.m

def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

def IsExceptional : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped Classical in

def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

end New.Data

namespace New

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

def IsShort (B : ℝ) (φ : AlgForm n κ e) : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ) ∧
  ∀ (σ : ℂ ≃+* ℂ) (g : Gf E n), weylNormSq (σ ∘ φ.val g) ≤ B

lemma IsShort.sub_translate {B : ℝ} {k : Gf E n} {φ : AlgForm n κ e} (hφ : IsShort B φ)
    (hk : k ∈ stdLevel E n) :
    IsShort (4 * B) (φ - algFormRep κ e k φ) := by sorry

lemma norm_weylEval_le_one_of_integral {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : (Σ _ : InfinitePlace E, n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by sorry

lemma weylRep_mul_weylRep_zero {R : Type} [CommRing R] (G Z : InfinitePlace E → GL n R) :
    weylRep κ e G * weylRep κ 0 Z =
      (∏ τ : InfinitePlace E, (G τ).det ^ e τ) •
        schur κ (fun τ : InfinitePlace E ↦ (G τ).val * (Z τ).val) := by sorry

lemma norm_weylRep_mulVec_det_smul_weylEval_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {g : Gf E n} {Y₀ : GL n E} {Y : InfinitePlace E → GL n E}
    (hY₀ : IsIntMatrix (Ô E) (g⁻¹.val.val * Y₀.val.map (algebraMap E (𝔸f E))))
    (hY : ∀ τ : InfinitePlace E,
      IsIntMatrix (Ô E) ((g ^ e τ)⁻¹.val.val * (Y τ).val.map (algebraMap E (𝔸f E))))
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylRep κ e
        (fun τ : InfinitePlace E ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val) *ᵥ
      ((∏ τ : InfinitePlace E, ((Y τ).map (weightEmbedding ιₚ τ)).det) •
          weylRep κ 0 fun τ : InfinitePlace E ↦ Y₀.map (weightEmbedding ιₚ τ)) *ᵥ
        weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by sorry

lemma weylNormSq_det_smul_weylRep_mulVec_weylEval_le [Nonempty n] {R B : ℝ} {M : ℕ}
    (hn_le : Fintype.card n ≤ R)
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M)
    (hB : R ^ (6 * M) ≤ B) {Y₀ Y : InfinitePlace E → GL n ℂ}
    (hY₀ : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y₀ τ).val i j‖ ≤ R)
    (hY : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y τ).val i j‖ ≤ R)
    {y : ((_ : InfinitePlace E) × n) × ℕ → ℂ}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    weylNormSq (((∏ τ : InfinitePlace E, (Y τ).det) • weylRep κ 0 Y₀) *ᵥ
      weylEval (fun _ : InfinitePlace E ↦ n) κ y) ≤ B := by sorry

lemma isShort_deltaForm {K : Subgroup (Gf E n)} [IsLevel K]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) {B : ℝ} {x : Gf E n}
    {v : WeylIndex n κ → ℂ}
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], weylGauge (p := p) κ e x v ≤ 1)
    (h_norm : ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ v) ≤ B) :
    IsShort B (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) x v).val := by sorry

seal Finset.sum in

lemma span_isShort_eq_top {K : Subgroup (Gf E n)} [IsLevel K] [Nonempty n]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    {N M : ℕ} [NeZero N] (hN_diff : ↑N ∈ differentIdeal ℤ (𝓞 E))
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M) {B : ℝ}
    (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.val} = ⊤ := by sorry

def algFormCentralRep {J : Subgroup (Gf E n)} {χ : J →* ℂ} :
    Representation ℂ (unitary (𝔸f E)) (levelSpace (algFormRep κ e) J χ) :=
  Representation.subrepresentation ((algFormRep κ e).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ hφ ↦ map_mem_levelSpace_of_commute hφ fun k ↦
      (Seesaw.commute_scalarFin k.1).symm.map (algFormRep κ e)

lemma coe_algFormCentralRep_apply {J : Subgroup (Gf E n)} {χ : J →* ℂ} (z : unitary (𝔸f E))
    (φ : levelSpace (algFormRep κ e) J χ) :
    (algFormCentralRep z φ).val = algFormRep κ e (scalarFin n z) φ.val := by sorry

lemma sum_pow_apply_eq_zero_iff_exists_eq_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {r : ℕ} (hr : (r : ℂ) ≠ 0) (hT : T ^ r = 1) (φ : V) :
    ∑ i ∈ range r, (T ^ i) φ = 0 ↔ ∃ ψ : V, φ = ψ - T ψ := by sorry

lemma iInf_ker_sum_pow_eq_range {G V ι : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (π : Representation ℂ G V) (z : ι → G) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (hz : ∀ w : ι, π (z w) ^ r = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) =
      (π.asAlgebraHom (∏ w : ι, (1 - .of ℂ G (z w)))).range := by sorry

lemma relIndex_mul_finrank_levelSpace {K K' : Subgroup (Gf E n)} [IsLevel K] [IsLevel K']
    (h_le : K' ≤ K) (K_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (K'_free : ∀ g : Gf E n, classAut stdRatPoints K' g = ⊥) :
    (K'.relIndex K : ℝ) * Module.finrank ℂ (levelSpace (algFormRep κ e) K) =
      Module.finrank ℂ (levelSpace (algFormRep κ e) K') := by sorry

lemma span_setOf_mem_eq_top_of_eq_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {W : Submodule ℂ V} (hW : W = f.range) {S T : Set V}
    (hS : span ℂ S = ⊤) (h_maps : Set.MapsTo f S T) :
    span ℂ {φ : W | φ.val ∈ T} = ⊤ := by sorry

namespace Data

open Representation Module Valued Subgroup

lemma not_isChosen_of_N_mem {P : Parameters} (D : Data P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by sorry

lemma mem_levelX {P : Parameters} (D : Data P) {j : ℕ} {k : Gf D.E (D.X j)} :
    k ∈ D.levelX j ↔
      k ∈ D.chosenLevel ∧
      ∀ w ∈ D.piNPlaces, ∀ b : D.X j,
        v (((k.atPlace w).val - 1) (Sum.inr ()) b) ≤ WithZero.exp (-1) := by sorry

lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel := by sorry

def IsScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces) (z : unitary (𝔸f D.E)) : Prop :=
  z.val ∈ Ô D.E ∧ ∀ u : FinPlace D.E, u ≠ w.val → star u ≠ w.val → z.val u = 1

lemma exists_isScalingAt_valuation_pow_iff {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    ∃ z : unitary (𝔸f D.E),
      D.IsScalingAt w z ∧ ∀ i : ℕ, v (z.val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i := by sorry

def scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  (D.exists_isScalingAt_valuation_pow_iff w).choose

lemma isScalingAt_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.IsScalingAt w (D.scalingGenerator w) := by sorry

lemma valuation_scalingGenerator_pow_sub_one_lt_one_iff {P : Parameters} (D : Data P)
    (w : D.piNPlaces) (i : ℕ) :
    v ((D.scalingGenerator w).val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i := by sorry

lemma scalarFin_mem_maxCompactAt_of_isScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    scalarFin ι z ∈ maxCompactAt ι w := by sorry

lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w := by sorry

lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel := by sorry

lemma scalarFin_scalingGenerator_pow_mem_levelX_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (i : ℕ) :
    scalarFin (D.X j) (D.scalingGenerator w) ^ i ∈ D.levelX j ↔ D.N - 1 ∣ i := by sorry

def centralRep {P : Parameters} (D : Data P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

lemma coe_centralRep_apply {P : Parameters} (D : Data P) (z : unitary (𝔸f D.E)) (φ : D.SourceForm) :
    (D.centralRep z φ).val = algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val := by sorry

lemma algFormCentralRep_scalingGenerator_pow {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    (algFormCentralRep (D.scalingGenerator w) :
      End ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j))) ^ (D.N - 1) =
        1 := by sorry

lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 := by sorry

def ramifiedSourceForms {P : Parameters} (D : Data P) : Submodule ℂ D.SourceForm :=
  ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i)

lemma cast_N_sub_one_ne_zero {P : Parameters} (D : Data P) : (↑(D.N - 1) : ℂ) ≠ 0 := by sorry

def ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

lemma ramifiedSourceForms_eq_range {P : Parameters} (D : Data P) :
    D.ramifiedSourceForms = (D.ramifyingOp univ).range := by sorry

theorem sum_scalingGenerator_pow_eq_zero_iff_exists_eq_sub {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (φ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j)) :
    ∑ i ∈ range (D.N - 1), algFormRep D.columnCount (D.lastEntry j)
        (scalarFin (D.X j) (D.scalingGenerator w) ^ i) φ.val = 0 ↔
      ∃ ψ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j),
        φ.val = ψ.val - algFormRep D.columnCount (D.lastEntry j)
          (scalarFin (D.X j) (D.scalingGenerator w)) ψ.val := by sorry

lemma exists_eq_sub_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    ∃ ψ : D.SourceForm,
      φ.val = ψ.val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) ψ.val := by sorry

lemma sum_height_mul_columnCount_le {P : Parameters} (D : Data P) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card (D.X 0)), h * D.columnCount τ h ≤ D.a := by sorry

lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by sorry

lemma coe_mem_levelSpace_sup_zpowers {P : Parameters} (D : Data P) {z : unitary (𝔸f D.E)}
    {φ : D.SourceForm} (hφ : D.centralRep z φ = φ) :
    φ.val ∈ levelSpace (algFormRep D.columnCount (D.lastEntry 0))
      (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) z)) := by sorry

lemma finrank_ker_one_sub_scalingGenerator_le {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm := by sorry

lemma _root_.New.finrank_ker_mul_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f g : End ℂ V) : finrank ℂ (f * g).ker ≤ finrank ℂ f.ker + finrank ℂ g.ker := by sorry

lemma ramifyingOp_empty {P : Parameters} (D : Data P) : D.ramifyingOp ∅ = 1 := by sorry

lemma ramifyingOp_cons {P : Parameters} (D : Data P) (w : D.piNPlaces) {s : Finset D.piNPlaces}
    (hw : w ∉ s) :
    D.ramifyingOp (cons w s hw) = (1 - D.centralRep (D.scalingGenerator w)) * D.ramifyingOp s := by sorry

lemma finrank_ker_ramifyingOp_le {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤ #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by sorry

lemma le_finrank_ramifiedSourceForms {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by sorry

lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by sorry

lemma isShort_ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) {B : ℝ}
    {φ : D.SourceForm} (hφ : IsShort B φ.val) :
    IsShort (4 ^ #s * B) (D.ramifyingOp s φ).val := by sorry

lemma span_isShort_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsShort (D.errorUnit.exp / 4 ^ D.f) φ.val} = ⊤ := by sorry

lemma span_isShort_ramifiedSourceForms_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.ramifiedSourceForms | IsShort D.errorUnit.exp (φ : D.SourceForm).val} = ⊤ := by sorry

end Data

end New

end
