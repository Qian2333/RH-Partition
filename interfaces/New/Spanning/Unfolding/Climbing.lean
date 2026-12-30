import Lib.Adelic.QuotientMeasure.UnfoldingInStages
import New.Spanning.Unfolding.AmplitudeSums

noncomputable section

namespace New.Filling

open Function Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma reduction_apply_congr {k : S.latticeStabilizer} (l : S.latticeStabilizer) (i : Fin 2)
    (w : S.chosenPlaces i) {a b : 𝔰.BesselIndex}
    (h_entry : (k : S.GFin).val a b = (l : S.GFin).val a b) :
    S.reduction k i w a b = S.reduction l i w a b := by sorry

lemma exists_reduceAt_eq_and_reduceAt_star_eq
    (t t' : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField (p.snd : FinPlace E)) :
    ∃ y : Ô E, ∀ p : Σ i : Fin 2, S.chosenPlaces i,
      New.reduceAt (p.snd : FinPlace E) y = t p ∧
      New.reduceAt (p.snd : FinPlace E) (star y) = t' p := by sorry

lemma exists_reduceAboveM_eq
    (t : ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, ResField (x.1.snd : FinPlace E)) :
    ∃ y : Ô E, ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, S.reduceAboveM x y = t x := by sorry

def actionAt (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (p.1.snd : FinPlace E)) :=
  (S.idOrInvAdjoint p.2 (s p.1.fst p.1.snd)).val

abbrev FrameVector {i : Fin 2} (w : S.chosenPlaces i) : Type :=
  Bool × {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}

def vectorFixer {i : Fin 2} (w : S.chosenPlaces i) (d : S.FrameVector w) : Subgroup S.ResidueGL :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField (w : FinPlace E)))
      (inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame *ᵥ d.2.val)).comap
    (MonoidHom.mk' (fun s : S.ResidueGL ↦ S.idOrInvAdjoint d.1 (s i w)) (by simp))

lemma mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w d ↔
      S.actionAt s (⟨i, w⟩, d.1) *ᵥ frameImage 1 *ᵥ d.2.val = frameImage 1 *ᵥ d.2.val := by sorry

lemma mem_vectorFixer_false {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (false, v) ↔
      (s i w).val *ᵥ frameImage 1 *ᵥ v.val = frameImage 1 *ᵥ v.val := by sorry

lemma mem_vectorFixer_true {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (true, v) ↔
      invTransposeGL (s i w) •
          (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val =
        (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val := by sorry

lemma mulVec_frameImage_one_mulVec {R : Type*} [CommRing R]
    (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (x : Fin (𝔰.ϱ + 1) → R) :
    g *ᵥ frameImage 1 *ᵥ x = frameImage g *ᵥ x := by sorry

lemma reducedImage_besselH_le_vectorFixer {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.FrameVector w) : S.reducedImage besselH ≤ S.vectorFixer w d := by sorry

def MeetsAt (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → ResField (p.1.snd : FinPlace E),
    x ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage (S.actionAt s p) *ᵥ y

open Classical in

def meetNorm (s : S.ResidueGL) : ℕ :=
  ∏ p : (Σ i : Fin 2, S.chosenPlaces i) × Bool with S.MeetsAt s p, S.levelPrime p.1.fst

lemma meetsAt_of_mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w}
    {s : S.ResidueGL} (hs : s ∈ S.vectorFixer w d) : S.MeetsAt s (⟨i, w⟩, d.1) := by sorry

open scoped Classical in

lemma prod_le_meetNorm {s : S.ResidueGL} {A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool)}
    (hA : ∀ p ∈ A, S.MeetsAt s p) : ∏ p ∈ A, S.levelPrime p.1.fst ≤ S.meetNorm s := by sorry

lemma one_le_meetNorm (s : S.ResidueGL) : 1 ≤ S.meetNorm s := by sorry

def fixer (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : Subgroup S.ResidueGL :=
  ⨅ w ∈ places, S.vectorFixer w (vectors w)

lemma mem_fixer {places : Finset (S.chosenPlaces 0)}
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer places vectors ↔ ∀ w ∈ places, s ∈ S.vectorFixer w (vectors w) := by sorry

theorem reducedImage_besselH_le_fixer (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    S.reducedImage besselH ≤ S.fixer places vectors := by sorry

open scoped Classical in

lemma mem_fixer_insert {places : Finset (S.chosenPlaces 0)} {w : S.chosenPlaces 0} (hw : w ∉ places)
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer (insert w places) (update vectors w d) ↔
      s ∈ S.fixer places vectors ∧ s ∈ S.vectorFixer w d := by sorry

def IsOpenElement (s : S.ResidueGL) : Prop :=
  ∃ w : S.chosenPlaces 0, ∀ l : Fin 𝔰.n,
    leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram (s 0 w).val) l.castSucc ≠
      0

def InScalarCoset (ζ : Ô E) (s : S.ResidueGL) : Prop :=
  ∃ t ∈ S.reducedImage besselS, ∀ (i : Fin 2) (w : S.chosenPlaces i),
    (s i w).val = New.reduceAt (w : FinPlace E) ζ • (t i w).val

end New.Filling

namespace New.Filling

open NumberField Matrix Valued
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

lemma isIntMatrix_scaleAt_mul_iff {κ m R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {O : Subring R} {a : R} {o : κ} {l : Matrix κ m R} :
    IsIntMatrix O (scaleAt a o * l) ↔ (∀ j : m, a * l o j ∈ O) ∧ ∀ i ≠ o, ∀ j : m, l i j ∈ O := by sorry

lemma isIntMatrix_middleInclusionMatrix_mul_iff {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)} :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) l ∧ ∀ j : m, l 𝔰.k₀ j ∈ Ô E ∙ S.piN.val := by sorry

lemma isIntMatrix_middleInclusionMatrix_mul_of_scaleAt {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)}
    (hl : IsIntMatrix (Ô E) (scaleAt S.piN⁻¹.val 𝔰.k₀ * l)) :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) := by sorry

lemma inclHFin_sub_one_eq {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    (S.inclHFin k).val.val - 1 = fromBlocks 0 0 0 (fromBlocks (fromCols
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) 0)
      0 0 0) := by sorry

lemma forall_inclHFin_sub_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} (P : 𝔸f E → Prop) (hP : P 0) :
    (∀ a b : 𝔰.BesselIndex, P (((S.inclHFin k).val.val - 1) a b)) ↔
      ∀ (a : 𝔰.κ ⊕ Unit) (b : 𝔰.κ),
        P ((middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀) :
          Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) a b) := by sorry

lemma isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ)
    (hp : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ}
    (hk : k.val ∈ congruenceGL (Ô E ∙ p.val) fun () ↦ o) :
    IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by sorry

lemma isIntMatrix_scaleAt {A κ : Type*} [CommRing A] [DecidableEq κ] {O : Subring A} {a : A}
    (ha : a ∈ O) (o : κ) : IsIntMatrix O (scaleAt a o) := by sorry

lemma mem_congruenceGL_iff_isIntMatrix_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ) (hp_int : p.val ∈ Ô E)
    (hp_unit : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ} :
    k.val ∈ congruenceGL (Ô E ∙ p.val) (fun _ : Unit ↦ o) ↔
      IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by sorry

lemma mem_latticeStabilizer_iff_isIntMatrix_sub_one {x : S.GFin} :
    x ∈ S.latticeStabilizer ↔ IsIntMatrix (Ô E) (x.val.val - 1) := by sorry

lemma inclHFin_mem_latticeStabilizer_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    S.inclHFin k ∈ S.latticeStabilizer ↔
      k.val ∈ congruenceGL (Ô E ∙ S.piN.val) fun _ : Unit ↦ 𝔰.k₀ := by sorry

lemma reduction_inclHFin_eq_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))}
    (h_mem : S.inclHFin k ∈ S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 := by sorry

lemma classSum_sourceLevel_eq_sum (f : Gf E 𝔰.κ → ℝ) :
    classSum stdRatPoints S.sourceLevel f = (∑ c : S.Classes, f c.out : ℝ) := by sorry

lemma card_resField_eq_levelPrime (i : Fin 2) (w : S.chosenPlaces i) :
    Nat.card (ResField w.val) = S.levelPrime i := by sorry

end New.Filling

namespace New.Filling
open MulAction Matrix Fin Set MeasureTheory
open scoped Classical
open NumberField (InfinitePlace)

lemma tsum_indicator_smul_eq_tsum_stabilizer {H X : Type*} [Group H] [MulAction H X] {a : X → H}
    (ha : ∀ x : X, a x • x = (Quotient.mk (orbitRel H X) x).out) (f : X → H → ENNReal) (x : X) :
    ∑' u : H, {z : X | z = a z • z}.indicator 1 (u • x) * f (u • x) u =
      ∑' u : stabilizer H (a x • x), f (a x • x) (u * a x) := by sorry

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma integral_besselKernel_eq_zero_of_not_charsAgree {γ : S.G E} (side : FullOrCut)
    (hγ : ¬S.CharsAgree γ) {c c' : S.Classes} {Γ : Subgroup (InfinitePlace E → 𝔰.G₁)}
    (hΓ : Γ = (stabilizer (S.classUnipotent c) (γ : S.G E ⧸ S.classUnipotent c')).map
      (S.ratToInf.domRestrict (S.classUnipotent c))) [DiscreteTopology Γ]
    {β : (InfinitePlace E → 𝔰.G₁) → ENNReal} (hβ : IsCutoff (H := Γ) Measure.count β) :
    ∫ y : InfinitePlace E → 𝔰.G₁, (β y).toReal • S.besselKernel side γ y = 0 := by sorry

lemma amplitudeSum_eq_zero_of_not_charsAgree [HasPrimitiveRoot5040 E]
    [S.IsAdmissible] {side : FullOrCut} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_not_agree : ∀ γ ∈ T, ¬S.CharsAgree γ) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) : S.amplitudeSum side T c s c' = 0 := by sorry

end New.Filling

namespace New
open Matrix Fin

variable {F ι : Type*} [Field F] {n : ℕ} {P P' : Matrix ι (Fin (n + 1)) F}
  {x y : Fin (n + 1) → F} {μ μ' : F} {j l : Fin (n + 1)}

def PairOccursInColumnsAt (P P' : Matrix ι (Fin (n + 1)) F) (μ μ' : F) (j : Fin (n + 1)) : Prop :=
  ∃ x y : Fin (n + 1) → F, P *ᵥ x = P' *ᵥ y ∧ x j = μ ∧ y j = μ' ∧ ∀ b > j, x b = 0 ∧ y b = 0

def IsTopIndex (x y : Fin (n + 1) → F) (j : Fin (n + 1)) : Prop :=
  IsLeast {a : Fin (n + 1) | ∀ b > a, x b = 0 ∧ y b = 0} j

lemma exists_isTopIndex (x y : Fin (n + 1) → F) : ∃ j : Fin (n + 1), IsTopIndex x y j := by sorry

lemma IsTopIndex.ne_zero_or_ne_zero (h_top : IsTopIndex x y j) (hx : x ≠ 0) :
    x j ≠ 0 ∨ y j ≠ 0 := by sorry

lemma isTopIndex_of_ne_zero (h_above : ∀ b > j, x b = 0 ∧ y b = 0) (h_ne : x j ≠ 0 ∨ y j ≠ 0) :
    IsTopIndex x y j := by sorry

lemma PairOccursInColumnsAt.of_le
    (h_step : ∀ i : Fin n,
      PairOccursInColumnsAt P P' μ μ' i.castSucc → PairOccursInColumnsAt P P' μ μ' i.succ)
    (h_start : PairOccursInColumnsAt P P' μ μ' j) (hjl : j ≤ l) :
    PairOccursInColumnsAt P P' μ μ' l := by sorry

lemma pairOccursInColumnsAt_of_forall_mul_vecMul_eq [Fintype ι]
    (h_forms : ∀ m : ι → F, (∀ b < j, (m ᵥ* P) b = 0) → (∀ b < j, (m ᵥ* P') b = 0) →
      μ * (m ᵥ* P) j = μ' * (m ᵥ* P') j) : PairOccursInColumnsAt P P' μ μ' j := by sorry

lemma dotProduct_cons_zero_init {R : Type*} [CommRing R] {w x : Fin (n + 1) → R} {i : Fin n}
    (hw : ∀ b < i.succ, w b = 0) (hx : ∀ b > i.castSucc, x b = 0) :
    w ⬝ᵥ cons 0 (init x) = x i.castSucc * w i.succ := by sorry

end New

namespace New.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

lemma pairOccursAt_succ (h_agree : S.CharsAgree γ) {μ μ' : E} (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursAt γ μ μ' j.castSucc) : PairOccursAt γ μ μ' j.succ := by sorry

lemma CharsAgree.pairOccursAt_mono (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j l : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) (hjl : j ≤ l) :
    PairOccursAt γ μ μ' l := by sorry

lemma CharsAgree.mul_star_eq_of_pairOccursAt (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' := by sorry

lemma mul_star_eq_and_pairOccursAt_of_le (h_agree : S.CharsAgree γ) (j : Fin (𝔰.ϱ + 1)) (μ μ' : E)
    (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' ∧ ∀ l ≥ j, PairOccursAt γ μ μ' l := by sorry

lemma CharsAgree.mul_star_eq_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (h_top : IsTopIndex x y j) : x j * star (x j) = y j * star (y j) := by sorry

lemma CharsAgree.mul_star_ne_zero_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) : x j * star (x j) ≠ 0 := by sorry

lemma CharsAgree.exists_isTopIndex_apply_eq (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j l : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) (hjl : j ≤ l) :
    ∃ x' y' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x' = frameImage γ *ᵥ y' ∧
      IsTopIndex x' y' l ∧
      x' l = x j ∧
      y' l = y j := by sorry

lemma mul_star_eq_and_ne_zero_and_exists_isTopIndex (h_agree : S.CharsAgree γ)
    {x y : Fin (𝔰.ϱ + 1) → E} {j : Fin (𝔰.ϱ + 1)}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) (h_top : IsTopIndex x y j) :
    x j * star (x j) = y j * star (y j) ∧
    x j * star (x j) ≠ 0 ∧
    ∀ l ≥ j, ∃ x' y' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x' = frameImage γ *ᵥ y' ∧
      IsTopIndex x' y' l ∧
      x' l = x j ∧
      y' l = y j := by sorry

end New.Filling

namespace New.Filling

open Matrix Fin Nat Function intGL Units IsAdelic

section
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}

lemma actionAt_reduction (k : S.latticeStabilizer) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (S.reduction k) w =
      (intGL.map (S.reduceAboveM w) ⟨k.val.val, k.property⟩).val := by sorry

lemma actionAt_mul (s t : S.ResidueGL) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (s * t) w = S.actionAt s w * S.actionAt t w := by sorry

lemma eq_of_forall_actionAt_eq (b : Bool) {s t : S.ResidueGL}
    (h_action : ∀ q : Σ i : Fin 2, S.chosenPlaces i,
      S.actionAt s (q, b) = S.actionAt t (q, b)) : s = t := by sorry

lemma reduceAboveM_star (q : Σ i : Fin 2, S.chosenPlaces i) (b : Bool) (z : Ô E) :
    S.reduceAboveM (q, b) (star z) = S.reduceAboveM (q, !b) z := by sorry

lemma exists_lift_reduceAboveM_eq (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    ∃ lift : ResField (w.1.snd : FinPlace E) → Ô E,
      lift 0 = 0 ∧
      (∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w (lift t) = t) ∧
      ∀ w' ≠ w, ∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w' (lift t) = 0 := by sorry

end

variable {E W : Type} {𝔰 : Shape} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {S : Filling E 𝔰}

lemma exists_eichler_mem_latticeStabilizer (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧
      simpleRootSum u.val = r * (m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init x) : Ô E) ∧
      ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
        (∀ i : Fin (𝔰.ϱ + 1), S.reduceAboveM w (star (x i)) = 0) →
        (intGL.map (S.reduceAboveM w) ⟨u, u.property⟩).val =
          1 + S.reduceAboveM w r •
            vecMulVec (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) (S.reduceAboveM w ∘ m) := by sorry

lemma vecMul_frameImage_dotProduct_cons_init_eq_of_agrees {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {a : Fin (𝔰.ϱ + 1)}
    {m : 𝔰.BesselIndex → ResField (w.1.snd : FinPlace E)}
    {x y : Fin (𝔰.ϱ + 1) → ResField (w.1.snd : FinPlace E)}
    (hxy : frameImage 1 *ᵥ x = frameImage (S.actionAt (S.reduction k) w) *ᵥ y)
    (hx : ∀ c ≥ a, x c = 0) (hy : ∀ c ≥ a, y c = 0)
    (hm_frame : ∀ c < a, (m ᵥ* frameImage 1) c = 0)
    (hm_image : ∀ c < a, (m ᵥ* frameImage (S.actionAt (S.reduction k) w)) c = 0) :
    m ᵥ* frameImage 1 ⬝ᵥ cons 0 (init x) =
      m ᵥ* frameImage (S.actionAt (S.reduction k) w) ⬝ᵥ cons 0 (init y) := by sorry

lemma pairOccursInColumnsAt_succ_of_agree {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {μ μ' : ResField (w.1.snd : FinPlace E)}
    (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w))
      μ μ' j.castSucc) :
    PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
      j.succ := by sorry

lemma exists_pairOccursInColumnsAt_top_of_meetsAt {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w) :
    ∃ μ μ' : ResField (w.1.snd : FinPlace E),
      (μ ≠ 0 ∨ μ' ≠ 0) ∧
      PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
        𝔰.top := by sorry

lemma meetNorm_le_genIndex_star {s : S.ResidueGL} {δ : Ô E} (h_unit : IsUnit (star (δ : 𝔸f E)))
    (h_vanish : ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
      S.MeetsAt s w → S.reduceAboveM w δ = 0) :
    (S.meetNorm s : ℝ) ≤ genIndex (star (δ : 𝔸f E)) := by sorry

variable (𝔰) in

def lastIndices (ρ : W ≃ Unit ⊕ Unit) : W → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
  Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ

lemma reduceAboveM_det_eq_zero_of_meetsAt {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w)
    [Fintype W] [DecidableEq W] (ρ : W ≃ Unit ⊕ Unit) {T : Matrix W 𝔰.BesselIndex (Ô E)}
    {K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (hK : K.map (Ô E).subtype = (k : S.GFin).val.val)
    {Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E)}
    (hQ : Q = T * (frameImage 1).fromCols (frameImage K))
    (h_left : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0)
    (h_right : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0) :
    S.reduceAboveM w (Q.submatrix id (lastIndices 𝔰 ρ)).det = 0 := by sorry

lemma meetNorm_le_genIndex_det {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det) :
    (S.meetNorm (S.reduction k) : ℝ) ≤
      genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det := by sorry

lemma le_genIndex_det_of_le_meetNorm {k : S.latticeStabilizer} {x : ℕ}
    (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det)
    (h_le : x ≤ S.meetNorm (S.reduction k)) :
    (x : ℝ) ≤ genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det := by sorry

end New.Filling

namespace New.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

lemma CharsAgree.exists_coords_ne_zero_of_common_vector (h_agree : S.CharsAgree γ) {j : ℕ}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j) {x y : Fin (𝔰.ϱ + 1) → E}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) :
    ∃ l : Fin (𝔰.ϱ + 1), j ≤ l.val ∧ x l ≠ 0 ∧ y l ≠ 0 := by sorry

lemma CharsAgree.leadingMinor_ne_zero (h_agree : S.CharsAgree γ) {j : Fin (𝔰.ϱ + 2)}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) (hj : j.val ≤ 𝔰.ϱ) :
    leadingMinor (S.frameProducts γ) j ≠ 0 := by sorry

lemma CharsAgree.exists_hasCellRank (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) :
    ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j γ := by sorry

end New.Filling

end
