import Lib.Adelic.TraceFormula.ChangingSigns
import Lib.Adelic.TraceFormula.ReduciblePolynomials
import Lib.Weil.Periods.Grading

noncomputable section

open MeasureTheory Fintype

theorem New.Space.exists_kernel_form {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} (V : Space E n s) {e : GInf E s → ℂ} {B : ℕ} (hB : 8 * card n ^ 2 < B)
    (he : IsCuspKernel B e) (x : G E s) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    ∃ k : levelSpace (V.formRep e) K, ∀ g : G E s, starRingEnd ℂ (k.val g) =
      ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by sorry

open NumberField Measure Matrix Polynomial Module Subgroup Complex MulAction New.Variety Finset
  Equiv Real ConjAct ENNReal
open scoped Norms.L2Operator InnerProductSpace ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

abbrev FrameClass (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] : Type :=
  orbitRel.Quotient (GL n E) (MarkedTriple (U (1 : Matrix n n (𝔸f E))) Unit)

def frameClass (a : GL n (𝔸f E) × GL n E) : FrameClass E n :=
  Quotient.mk (orbitRel (GL n E) (MarkedTriple (U 1) Unit)) (⟦a.1⟧, a.2, ())

lemma frameClass_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} :
    frameClass (x, y) = frameClass (x', y') ↔
      ∃ z : GL n E, x⁻¹ * toFinGL z * x' ∈ U 1 ∧ z * y' * z⁻¹ = y := by sorry

def signedClasses (R : E[X]) (ε : InfinitePlace E → n → ℤˣ) : Set (FrameClass E n) :=
  {c : FrameClass E n | ∃ (x : GL n (𝔸f E)) (y : GL n E),
    y.1.charpoly = R ∧ HasSignType ε 1 y {1} x ∧ frameClass (x, y) = c}

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

def orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) (x : G E s) : ℂ :=
  k (x⁻¹ * V.ratEmbed γ * x).1 * φ (x⁻¹ * V.ratEmbed γ * x).2

def orbitalIntegral (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) : ℂ :=
  ∫ x : G E s, V.orbitalIntegrand k φ γ x ∂((centralizer {γ}).map V.ratEmbed).quotMeasure

def classIntegral (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (R : E[X]) (c : FrameClass E n) : ℂ :=
  ∑' γ : (fun γ : U V.J ↦ frameClass (V.xFin, (γ : GL n E))) ⁻¹' {c},
    ∫ x : G E s, V.polyTerm k φ {R} γ x ∂V.quotMeasure

lemma mem_U_one_iff_gram_eq {y : GL n (𝔸f E)} {z : GL n E} {β : Matrix n n E}
    (hy : (y : Matrix n n (𝔸f E))ᴴ * β.map (algebraMap E (𝔸f E)) * y = 1) :
    V.xFin⁻¹ * toFinGL z * y ∈ U 1 ↔ (z : Matrix n n E)ᴴ * V.J * z = β := by sorry

lemma frameClass_eq_iff_mem_orbit (γ δ : U V.J) :
    frameClass (V.xFin, (δ : GL n E)) = frameClass (V.xFin, (γ : GL n E)) ↔
      γ ∈ orbit (ConjAct (U V.J)) δ := by sorry

lemma coe_ratEmbed_fst (γ : U V.J) (w : InfinitePlace E) :
    ((V.ratEmbed γ).1 w : Matrix n n ℂ) =
      ((V.x.map (evalInf w))⁻¹ : GL n ℂ) * (γ : Matrix n n E).map (Φ w) *
        (V.x.map (evalInf w) : GL n ℂ) := by sorry

lemma polyTerm_charpoly (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    V.polyTerm k φ {(γ : Matrix n n E).charpoly} γ = V.orbitalIntegrand k φ γ := by sorry

lemma conj_ratEmbed_mul {γ t : U V.J} (ht : Commute γ t) (x : G E s) :
    (V.ratEmbed t * x)⁻¹ * V.ratEmbed γ * (V.ratEmbed t * x) = x⁻¹ * V.ratEmbed γ * x := by sorry

lemma fixesLeft_orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    ((centralizer {γ}).map V.ratEmbed).FixesLeft (V.orbitalIntegrand k φ γ) := by sorry

@[fun_prop] lemma measurable_orbitalIntegrand (hk : Measurable k) (φ : TestFunction (Gf E n))
    (γ : U V.J) : Measurable (V.orbitalIntegrand k φ γ) := by sorry

lemma exists_frameClass_eq_of_classIntegral_ne_zero {φ : Gf E n → ℂ} {R : E[X]} {c : FrameClass E n}
    (hc : V.classIntegral k φ R c ≠ 0) :
    ∃ γ : U V.J, (γ : Matrix n n E).charpoly = R ∧ frameClass (V.xFin, (γ : GL n E)) = c := by sorry

lemma inner_kernel_form {K : Subgroup (Gf E n)} [hK : IsLevel K] (he : IsCuspKernel B e)
    {g : G E s} {F : levelSpace (V.formRep e) K}
    (hF : ∀ g' : G E s, starRingEnd ℂ ((F : V.Form e).1 g') =
      ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2)
    (v : levelSpace (V.formRep e) K) :
    ⟪F, v⟫_ℂ = volume.real (K : Set (Gf E n)) * (v : V.Form e).1 g := by sorry

theorem tsum_kernel_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (g g' : G E s) :
    ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2 =
      volume.real (K : Set (Gf E n)) *
        ∑ i : ι, (b i : V.Form e).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by sorry

theorem partialKernel_convIndicator_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (a : MonoidAlgebra ℂ (Gf E n))
    (g g' : G E s) :
    V.partialKernel e (convIndicator hK.isOpen hK.isCompact a) .univ g g' =
      volume.real (K : Set (Gf E n)) * ∑ i : ι,
        ((V.formRep e).asAlgebraHom a (b i)).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by sorry

theorem volume_mul_trace_eq {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {a : MonoidAlgebra ℂ (Gf E n)}
    {T : End ℂ (levelSpace (V.formRep e) K)}
    (hT : ∀ y : levelSpace (V.formRep e) K, (T y : V.Form e) = (V.formRep e).asAlgebraHom a y) :
    volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ (levelSpace (V.formRep e) K) T =
      V.geometricSide hB he .univ (convIndicator hK.isOpen hK.isCompact a) := by sorry

lemma lintegral_tsum_polyTerm_lt_top [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    {R : E[X]} (hR : Irreducible R) :
    ∫⁻ x : G E s, ∑' γ : U V.J, ‖V.polyTerm k φ {R} γ x‖ₑ ∂V.quotMeasure < ∞ := by sorry

theorem hasSum_classIntegral [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {R : E[X]} (hR : Irreducible R) :
    HasSum (V.classIntegral k φ R)
      (∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ {R} γ x ∂V.quotMeasure) := by sorry

theorem orbitalIntegral_unfold [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {γ : U V.J} (hγ : Irreducible (γ : Matrix n n E).charpoly) :
    Integrable (V.orbitalIntegrand k φ γ) ((centralizer {γ}).map V.ratEmbed).quotMeasure ∧
    V.classIntegral k φ (γ : Matrix n n E).charpoly (frameClass (V.xFin, (γ : GL n E))) =
      V.orbitalIntegral k φ γ := by sorry

lemma row_mul_eq_smul_of_commute {A t : Matrix n n ℂ} {k : (Matrix n n ℂ)ˣ} {d : n ↪ ℂ}
    (hk : SemiconjBy (k : Matrix n n ℂ) A (diagonal d)) (ht : Commute t A) (i : n) :
    diagonal (Pi.single i 1) * (k : Matrix n n ℂ) * t =
      (k * t * (k⁻¹ : (Matrix n n ℂ)ˣ)) i i •
        (diagonal (Pi.single i 1) * (k : Matrix n n ℂ)) := by sorry

omit [CMType E] in

lemma abs_log_norm_mul_sub_le [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q ≠ 0) (w : InfinitePlace E)
    (a b : GInf E s) :
    |‖Q * ((a * b) w : Matrix n n ℂ)‖.log - ‖Q * (a w : Matrix n n ℂ)‖.log| ≤
      ‖(b w : Matrix n n ℂ)‖ := by sorry

abbrev tripleMeasure (γ : U V.J) : Measure (G E s × GInf E s × GInf E s) :=
  ((centralizer {γ}).map V.ratEmbed).quotMeasure.prod (volume.prod volume)

def tripleKernel (e : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J)
    (p : G E s × GInf E s × GInf E s) : ℂ :=
  e p.2.1 * (e p.2.2 * e (p.2.2⁻¹ * (p.2.1⁻¹ * (p.1⁻¹ * V.ratEmbed γ * p.1).1))) *
    φ (p.1⁻¹ * V.ratEmbed γ * p.1).2

def tripleRotate (γ : U V.J) (p : G E s × GInf E s × GInf E s) : G E s × GInf E s × GInf E s :=
  (p.1 * (p.2.1, 1), p.2.2, p.2.2⁻¹ * (p.2.1⁻¹ * (p.1⁻¹ * V.ratEmbed γ * p.1).1))

lemma tripleKernel_tripleRotate (φ : Gf E n → ℂ) (γ : U V.J) (p : G E s × GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.tripleRotate γ p) = V.tripleKernel e φ γ p := by sorry

lemma tripleKernel_ratEmbed_mul (φ : Gf E n → ℂ) {γ t : U V.J} (ht : Commute γ t) (x : G E s)
    (q : GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.ratEmbed t * x, q) = V.tripleKernel e φ γ (x, q) := by sorry

@[fun_prop] lemma measurable_tripleKernel (φ : TestFunction (Gf E n)) (he : Measurable e)
    (γ : U V.J) : Measurable (V.tripleKernel e φ γ) := by sorry

lemma integral_comp_tripleRotate {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf_meas : Measurable f) (hf : Integrable f (V.tripleMeasure γ))
    (hf_rotate : Integrable (fun p : G E s × GInf E s × GInf E s ↦ f (V.tripleRotate γ p))
      (V.tripleMeasure γ))
    (hf_inv : ∀ t : U V.J, Commute γ t → ∀ (x : G E s) (q : GInf E s × GInf E s),
      f (V.ratEmbed t * x, q) = f (x, q)) :
    ∫ p : G E s × GInf E s × GInf E s, f (V.tripleRotate γ p) ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ := by sorry

lemma integrable_mul_tripleKernel [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : Matrix n n E).charpoly) {a : G E s × GInf E s × GInf E s → ℝ}
    (ha_meas : Measurable a)
    (ha : ∀ (x : G E s) (y u : GInf E s), |a (x, y, u)| ≤
      (∏ w : InfinitePlace E, ‖(y w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(u w : Matrix n n ℂ)‖) :
    Integrable (fun p : G E s × GInf E s × GInf E s ↦ a p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ) := by sorry

lemma integral_tripleMeasure {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf : Integrable f (V.tripleMeasure γ)) {S : GInf E s × GInf E s → GInf E s × GInf E s}
    (hS : MeasurePreserving S (volume.prod volume) (volume.prod volume)) :
    ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ =
      ∫ x : G E s, ∫ y : GInf E s, ∫ u : GInf E s, f (x, S (y, u)) ∂volume ∂volume
        ∂((centralizer {γ}).map V.ratEmbed).quotMeasure := by sorry

lemma integral_mul_tripleKernel_mul (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e)
    {γ : U V.J} {b : G E s → GInf E s → ℝ}
    (h_mul : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p) (V.tripleMeasure γ))
    (h_fst : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 p.2.1 * V.tripleKernel e φ γ p) (V.tripleMeasure γ)) :
    ∫ p : G E s × GInf E s × GInf E s, b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, b p.1 p.2.1 * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ := by sorry

end Space

end New

end
