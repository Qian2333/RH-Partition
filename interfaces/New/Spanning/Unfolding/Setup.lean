import Lib.Adelic.Reduction.DefiniteClassSums
import New.Spanning.Bessel.Basic

noncomputable section

open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Valued

namespace New

structure Filling (E : Type) [Field E] [CMType E] (𝔰 : Shape) where

  N : ℕ

  levelPrime : Fin 2 → ℕ

  piN : (𝔸f E)ˣ

  deltaE : 𝓞 E

  b : ℝ

  chosenPlaces : Fin 2 → Set (FinPlace E)

  [fintypeChosen (i : Fin 2) : Fintype (chosenPlaces i)]

  sourceLevel : Subgroup (Gf E 𝔰.κ)

  classAut_eq_bot (g : Gf E 𝔰.κ) : classAut (stdSpace E 𝔰.κ).Γf sourceLevel g = ⊥

  [isLevel_sourceLevel : IsLevel sourceLevel]

  besselSystem : InfinitePlace E → BesselSystem 𝔰 b (Core.numInfPlaces E)

  piN_mul_star : piN * star piN.1 = N

  N_prime : N.Prime

  N_split (w : FinPlace E) : v (piN.1 w) = 1 ∨ w.q = N ∧ v (piN.1 (star w)) = 1

  piN_mem : ↑piN ∈ Ô E

  levelPrime_prime_and_ne (i : Fin 2) : (levelPrime i).Prime ∧ levelPrime i ≠ N

  le_levelPrime (i : Fin 2) : b ^ 10 ≤ levelPrime i

  levelPrime_le (i : Fin 2) : levelPrime i ≤ b ^ 11

  chosenPlaces_q (i : Fin 2) : ∀ w ∈ chosenPlaces i, w.q = levelPrime i

  chosenPlaces_injective : (·.2.1 : (Σ i : Fin 2, chosenPlaces i) → FinPlace E).Injective

  star_notMem_chosenPlaces {i j : Fin 2} {w : FinPlace E} :
      w ∈ chosenPlaces i → star w ∉ chosenPlaces j

  M_dvd_iff (r : Ô E) : ↑(levelPrime 0 * levelPrime 1) ∣ r ↔
      ∀ p : Σ i : Fin 2, chosenPlaces i, reduceAt p.2 r = 0 ∧ reduceAt p.2.1 (star r) = 0

  card_chosenPlaces (i : Fin 2) : Fintype.card (chosenPlaces i) = Core.numInfPlaces E

  star_deltaE : star deltaE = -deltaE

  span_deltaE : differentIdeal ℤ (𝓞 E) = Ideal.span {deltaE}

  ten_pow_five_le_varrho : 10 ^ 5 ≤ 𝔰.ϱ

  half_pow_le_inv_pow_six : 2⁻¹ ^ 𝔰.ϱ ≤ b⁻¹ ^ 6

  mul_finrank_le_pow : (𝔰.ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * 𝔰.ϱ)

  pow_le_k : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k

  thousand_mul_le_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k

  k_le_f : 𝔰.k ≤ Core.numInfPlaces E

  mul_rootDiscr_pow_le : (200 * (Core.numInfPlaces E * 𝔰.k) * rootDiscr E) ^ 1000 ≤ b

  numInfPlaces_le_div : Core.numInfPlaces E ≤ b / 1000

  k_le_b : 𝔰.k ≤ b

  rootDiscr_le_b : rootDiscr E ≤ b

  succ_le_b : ↑(𝔰.ϱ + 1) ≤ b

  thousand_le_b : 1000 ≤ b

  one_le_b : 1 ≤ b

  M_le_b_pow : ↑(levelPrime 0 * levelPrime 1) ≤ b ^ 23

  le_M : b ^ 19 ≤ ↑(levelPrime 0 * levelPrime 1)

  five_le_N : (5 : ℝ) ≤ N

  pow_chain : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

export Core (numInfPlaces)

attribute [instance] fintypeChosen isLevel_sourceLevel

attribute [scoped simp] N_prime levelPrime_prime_and_ne

abbrev M : ℕ := S.levelPrime 0 * S.levelPrime 1

abbrev ratMiddle (R : Type) [CommRing R] : 𝔰.Form R := 𝔰.middleGram (S.N : R)

abbrev latticeMiddle (R : Type) [CommRing R] : 𝔰.Form R := latticeMiddleGram 𝔰 (S.N : R)

abbrev G (R : Type) [CommRing R] [StarRing R] : Subgroup (GL 𝔰.BesselIndex R) := (S.ratMiddle R).G

abbrev GFin : Subgroup (GL 𝔰.BesselIndex (𝔸f E)) := (S.latticeMiddle (𝔸f E)).G

abbrev ResidueGL : Type := ∀ (i : Fin 2) (w : S.chosenPlaces i), GL 𝔰.BesselIndex (ResField w.val)

abbrev BesselCoord : Type := ∀ v : InfinitePlace E, (S.besselSystem v).Index

def Classes : Type := DoubleCosets (stdSpace E 𝔰.κ).Γf S.sourceLevel
  deriving Nonempty

variable (side : FullOrCut)

abbrev frameProducts (γ : S.G E) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E :=
  (S.ratMiddle E).frameGram γ

def latticeStabilizer : Subgroup S.GFin := (intGL 𝔰.BesselIndex (Ô E)).subgroupOf S.GFin

protected def reduction : S.latticeStabilizer →* S.ResidueGL :=
  MonoidHom.pi fun _ ↦ MonoidHom.pi
    (reduceAt · |> intGL.map |>.comp (S.GFin.subtype.subgroupComap (intGL 𝔰.BesselIndex (Ô E))))

def principalLevel : Subgroup S.GFin := S.reduction.ker.map S.latticeStabilizer.subtype

def reducedImage (A : Subgroup S.GFin) : Subgroup S.ResidueGL :=
  (A.subgroupOf S.latticeStabilizer).map S.reduction

def realM (v : InfinitePlace E) : ℝ := (S.M * Φ v S.deltaE.val / (2 * π * Complex.I)).re

def basisScale (v : InfinitePlace E) : 𝔰.BesselIndex → ℂ :=
  let s (a : ℕ) : ℝ := S.realM v ^ (𝔰.ϱ - a) / √S.N
  (fun a : Fin 𝔰.ϱ ↦ (s a : ℂ)) ⊕ᵥ
    ((1 ⊕ᵥ fun _ : Unit ↦ (s 𝔰.ϱ : ℂ)) ⊕ᵥ (fun a : Fin 𝔰.ϱ ↦ (s a : ℂ))⁻¹)

lemma map_splitGram_ratMiddle (R : Type) [CommRing R] {R' : Type} [CommRing R'] (f : R →+* R') :
    (S.ratMiddle R).splitGram.map f = (S.ratMiddle R').splitGram := by sorry

def selfDualChar : AddChar (𝔸f E) ℂ := (Circle.coeHom.compAddChar (ψf E)).mulShift
  ↑(-S.deltaE.val⁻¹)

@[simp high]
lemma deltaE_ne_zero : S.deltaE.val ≠ 0 := by sorry

def frameScaleSq (v : InfinitePlace E) (a : ℕ) : ℝ := S.realM v ^ (2 * (𝔰.ϱ - a)) / S.N

def frameScaleProd : ℝ :=
  ∏ v : InfinitePlace E, ∏ a : Fin (𝔰.ϱ + 1), S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a))

def unipotentCovolume : ℝ :=
  let d : ℕ := ∑ a ∈ Finset.range 𝔰.ϱ, (a + (𝔰.k + 1) + a)
  (S.M ^ (2 * d + 𝔰.ϱ) / S.N ^ 𝔰.k) ^ numInfPlaces E / volÔ E ^ d * √√|NumberField.discr E| ^ 𝔰.ϱ /
    S.frameScaleProd

def siegelConst : ℝ :=
  (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k) ^ numInfPlaces E * √√|NumberField.discr E| *
    volÔ E ^ 𝔰.k

abbrev termDisc (γ : S.G E) : E := frameDisc ↑S.N (S.frameProducts γ)

lemma basisScale_besselFrame (v : InfinitePlace E) :
    ∀ a : Fin (𝔰.ϱ + 1), S.basisScale v (𝔰.besselFrame a) = S.realM v ^ (𝔰.ϱ - a) / √S.N := by sorry

lemma coe_realM (v : InfinitePlace E) : S.realM v = S.M * Φ v S.deltaE / (2 * π * Complex.I) := by sorry

@[simp]
lemma realM_ne_zero (v : InfinitePlace E) : S.realM v ≠ 0 := by sorry

@[simp]
lemma frameScaleSq_pos (v : InfinitePlace E) (a : ℕ) : 0 < S.frameScaleSq v a := by sorry

lemma frameScaleProd_pos : 0 < S.frameScaleProd := by sorry

@[simp]
lemma basisScale_ne_zero (v : InfinitePlace E) : ∀ i : 𝔰.BesselIndex, S.basisScale v i ≠ 0 := by sorry

def basisScaleGL (v : InfinitePlace E) : GL 𝔰.BesselIndex ℂ :=
  diagGL fun i : 𝔰.BesselIndex ↦ Units.mk0 (S.basisScale v i) (S.basisScale_ne_zero v i)

lemma conjTranspose_basisScaleGL_mul_splitGram_mul (v : InfinitePlace E) :
    (S.basisScaleGL v).valᴴ * (S.ratMiddle ℂ).splitGram * (S.basisScaleGL v).val =
      (𝔰.middleGram 1).splitGram := by sorry

abbrev latticeBasis : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 S.piN

def toLatticeBasis : S.G (𝔸f E) ≃* S.GFin :=
  (U.conj (besselLatticeBasis 𝔰 S.piN) (gram_besselLatticeBasis S.piN S.N S.piN_mul_star)).symm

def ratToAdelic : S.G E →* S.G (𝔸 E) := U.map toAdele (h := map_splitGram_ratMiddle S E toAdele)

def adelicToInf : S.G (𝔸 E) →* (InfinitePlace E → 𝔰.G₁) :=
  MonoidHom.pi fun v ↦ MonoidHom.comp (U.conj (S.basisScaleGL v)
    (S.conjTranspose_basisScaleGL_mul_splitGram_mul v)).symm
    (U.map (evalInf v) (h := map_splitGram_ratMiddle S (𝔸 E) (evalInf v)))

def adelicToFin : S.G (𝔸 E) →* S.GFin :=
  MonoidHom.comp S.toLatticeBasis (U.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
    (h := map_splitGram_ratMiddle S (𝔸 E) (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))))

def ratToInf : S.G E →* InfinitePlace E → 𝔰.G₁ := S.adelicToInf.comp S.ratToAdelic

def ratToFin : S.G E →* S.GFin := S.adelicToFin.comp S.ratToAdelic

def inclHFin : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) →* S.GFin :=
  S.toLatticeBasis.toMonoidHom.comp (toBesselH 𝔰 (S.N : 𝔸f E))

instance : Fintype S.Classes :=
  haveI : Finite S.Classes := HasFiniteType.finite_classes
  ofFinite S.Classes

abbrev classRep (c : S.Classes) : S.GFin := S.inclHFin c.out

def translateByClassReps (c c' : S.Classes) (γ : S.G E) : S.GFin :=
  (S.classRep c)⁻¹ * S.ratToFin γ * S.classRep c'

def termsOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) : Set (S.G E) :=
  {γ : S.G E | ∃ k : S.latticeStabilizer, S.reduction k = s ∧ k.val = S.translateByClassReps c c' γ}

def classUnipotent (c : S.Classes) : Subgroup (S.G E) :=
  besselU ⊓ (S.principalLevel.comap ↑(MulAut.conj (S.classRep c)⁻¹)).comap S.ratToFin

def classUnipotent₀ (c : S.Classes) : Subgroup (S.G E) := S.classUnipotent c ⊓ besselU0

def frameBoxRadius : ℝ := S.b ^ (37 * 𝔰.n)

def levelMultiples : AddSubgroup (InfinitePlace E → ℂ) :=
  (AddMonoidHom.mk' (fun (x : 𝓞 E) (v : InfinitePlace E) ↦ Φ v (S.M * (x : E)))
    fun x y ↦ by simp [funext_iff, mul_add]).range

structure IsResidueDomain (D : Set (InfinitePlace E → ℂ)) : Prop where

  measurableSet : MeasurableSet D

  norm_le (w : InfinitePlace E → ℂ) (v : InfinitePlace E) : w ∈ D → ‖w v‖ ≤ S.b ^ 26

  existsUnique_add_mem (w : InfinitePlace E → ℂ) : ∃! l : S.levelMultiples, l.val + w ∈ D

def ratTriangle (y : InfinitePlace E → 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) (v : InfinitePlace E) : ℂ :=
  gramSchmidtMatrix (y v) a b * (S.basisScale v (𝔰.besselFrame a) / S.basisScale v
    (𝔰.besselFrame b))

def reducedPoints (D : Set (InfinitePlace E → ℂ)) : Set (InfinitePlace E → 𝔰.G₁) :=
  {y : InfinitePlace E → 𝔰.G₁ | ∀ a b : Fin (𝔰.ϱ + 1), a < b → S.ratTriangle y a b ∈ D}

def reducedIndicator : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
  (S.reducedPoints (Classical.epsilon S.IsResidueDomain)).indicator 1

structure IsBoxPartitionOfUnity (c : S.Classes) (ω : (InfinitePlace E → 𝔰.G₁) → ENNReal) :
  Prop where

  measurable : Measurable ω

  mem_frameBox_besselLength (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E) :
    ω y ≠ 0 → y v ∈ frameBox (S.b ^ 27 * besselLength (y v))

  tsum_mul_eq_one (y : InfinitePlace E → 𝔰.G₁) (a : S.classUnipotent c → ENNReal) :
    (∀ γ : S.classUnipotent c, ∑' u : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c),
      a (u.1 * γ) = 1) →
      ∑' γ : S.classUnipotent c, a γ * ω (S.ratToInf γ * y) = 1

  le_one (y : InfinitePlace E → 𝔰.G₁) : ω y ≤ 1

  besselFixer_invariant (s y : InfinitePlace E → 𝔰.G₁) :
    (∀ v : InfinitePlace E, s v ∈ besselFixer) → ω (s * y) = ω y

def besselFn (y : InfinitePlace E → 𝔰.G₁) (i : S.BesselCoord) : ℂ :=
  ∏ v : InfinitePlace E, (S.besselSystem v).besselFn side (y v) (i v)

def besselKernel (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  WithLp.toLp 2 fun i ↦ S.besselFn side y i.1 * star (S.besselFn side ((S.ratToInf γ)⁻¹ * y) i.2)

def sourceDim : ℕ := Fintype.card S.Classes * Fintype.card S.BesselCoord

def besselDegree : ℝ := ∏ v : InfinitePlace E, (S.besselSystem v).deg

lemma besselDegree_pos : 0 < S.besselDegree := by sorry

def mainSecondMoment : ℝ := S.sourceDim ^ 2 / (S.besselDegree * mass E 𝔰.r)

abbrev unipotentOrder : ℕ := S.M ^ (numInfPlaces E * (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)))

def scaledSiegelConst : ℝ :=
  Nat.card (S.reducedImage besselS) * S.unipotentOrder * Fintype.card S.Classes * S.siegelConst

def identitySecondMoment : ℝ := Nat.card (S.reducedImage besselS) * S.sourceDim

def tailScale : ℝ := S.b ^ (𝔰.k * numInfPlaces E / 4 : ℝ)

class IsAdmissible : Prop where

  sourceLevel_eq : S.sourceLevel = S.principalLevel.comap S.inclHFin

  reduction_surjective : Function.Surjective S.reduction

  norm_deltaE_le (v : InfinitePlace E) : ‖Φ v S.deltaE.val‖ ≤ S.b

  one_le_abs_realM (v : InfinitePlace E) : 1 ≤ |S.realM v|

  abs_realM_le (v : InfinitePlace E) : |S.realM v| ≤ S.b ^ 23

  N_le : S.N ≤ S.b ^ (60 * 𝔰.n)

  mul_identitySecondMoment_le : S.b ^ (11 * (𝔰.k * numInfPlaces E)) * S.identitySecondMoment ≤
    S.mainSecondMoment

  mainSecondMoment_le : S.mainSecondMoment ≤ (S.M / S.b ^ 6) ^ (𝔰.k * numInfPlaces E) *
    S.identitySecondMoment

  card_besselCoord_le : Fintype.card S.BesselCoord ≤ S.b ^ (2 * 𝔰.k * numInfPlaces E)

  le_relIndex :
      (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (S.latticeStabilizer.comap S.inclHFin).relIndex
        (stdLevel E 𝔰.κ)

  scaledSiegelConst_le :
      S.scaledSiegelConst ≤
        (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E /
          volÔ E ^ 𝔰.n * (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2

lemma adelicToInf_apply (γ : S.G (𝔸 E)) (v : InfinitePlace E) (i j : 𝔰.BesselIndex) :
    (S.adelicToInf γ v).val i j = (γ.val i j).1 v * (S.basisScale v j / S.basisScale v i) := by sorry

@[simp]
lemma ratToInf_apply (γ : S.G E) (v : InfinitePlace E) (i j : 𝔰.BesselIndex) :
    (S.ratToInf γ v).val i j = Φ v (γ.val i j) * (S.basisScale v j / S.basisScale v i) := by sorry

lemma coe_ratToFin (γ : S.G E) :
    (S.ratToFin γ : GL 𝔰.BesselIndex (𝔸f E)) =
      S.latticeBasis⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ * S.latticeBasis := by sorry

instance : Countable (S.G E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.Unfolding.Setup.2565999988._hygCtx._hyg.3", "inst._@.New.Spanning.Unfolding.Setup.2565999988._hygCtx._hyg.6", "𝔰", "S"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma finite_classUnipotent_inter_compact (c : S.Classes) {m : Type*} [Finite m]
    (f : m → 𝔰.BesselIndex) {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (u : S.classUnipotent c) (v : InfinitePlace E) ↦
      (S.ratToInf u v).val.val.submatrix f f).Finite := by sorry

lemma discreteTopology_map_ratToInf {c : S.Classes} (K : Subgroup (S.classUnipotent c)) :
    DiscreteTopology (Subgroup.map (S.ratToInf.domRestrict (S.classUnipotent c)) K) := by sorry

lemma exists_cutoff_classUnipotent {c : S.Classes} (K : Subgroup (S.classUnipotent c)) :
    let Γ := Subgroup.map (S.ratToInf.domRestrict (S.classUnipotent c)) K
    ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      Measurable β ∧
      (∀ y : InfinitePlace E → 𝔰.G₁, ∑' u : K, β (S.ratToInf u * y) = 1) ∧
      DiscreteTopology Γ ∧
      IsCutoff (H := Γ) Measure.count β := by sorry

@[irreducible]
def classCutoff (c : S.Classes) : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
  (S.exists_cutoff_classUnipotent ((S.classUnipotent₀ c).subgroupOf (S.classUnipotent c))).choose *
    S.reducedIndicator

lemma exists_classCutoff_eq_mul (c : S.Classes) :
    ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      S.classCutoff c = β * S.reducedIndicator ∧
      Measurable β ∧
      ∀ y : InfinitePlace E → 𝔰.G₁,
        ∑' u : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c), β (S.ratToInf u * y) = 1 := by sorry

def amplitude (c c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∫ y : InfinitePlace E → 𝔰.G₁,
    (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal • S.besselKernel side γ y

def amplitudeMajorant (c c' : S.Classes) (γ : S.G E) : ENNReal :=
  ∫⁻ y : InfinitePlace E → 𝔰.G₁,
    S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel side γ y‖ₑ

def amplitudeSum (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' γ : ↥(T ∩ S.termsOver c s c'), S.amplitude side c c' γ

lemma abs_realM_eq (v : InfinitePlace E) : |S.realM v| = S.M * ‖Φ v S.deltaE‖ / (2 * π) := by sorry

@[simp]
lemma realFrameGram_ratToInf (γ : S.G E) (v : InfinitePlace E) :
    ∀ a b : Fin (𝔰.ϱ + 1),
      realFrameGram (S.ratToInf γ v) a b =
        ↑(S.realM v ^ (𝔰.ϱ - a) * S.realM v ^ (𝔰.ϱ - b) / S.N) * Φ v (S.frameProducts γ a b) := by sorry

lemma det_submatrix_realFrameGram_ratToInf (γ : S.G E) (v : InfinitePlace E) {n : Type*}
    [Fintype n] [DecidableEq n] (e : n → Fin (𝔰.ϱ + 1)) :
    ((realFrameGram (S.ratToInf γ v)).submatrix e e).det =
      (∏ a : n, S.realM v ^ (2 * (𝔰.ϱ - e a)) / S.N : ℝ) *
        Φ v ((S.frameProducts γ).submatrix e e).det := by sorry

lemma unipotentCovolume_pos : 0 < S.unipotentCovolume := by sorry

def ideleM : (𝔸f E)ˣ :=
  Units.map (algebraMap E (𝔸f E)).1 (Units.mk0 S.M (by simp [Nat.Prime.ne_zero]))

def unipotentChar (u : S.GFin) : ℂ := S.selfDualChar (S.ideleM⁻¹.val * simpleRootSum u)

def Agrees (s : S.ResidueGL) : Prop :=
  ∀ u u' : S.latticeStabilizer, u.val ∈ besselU → u'.val ∈ besselU →
    S.reduction u * s = s * S.reduction u' → S.unipotentChar u = S.unipotentChar u'

def IsStable (T : Set (S.G E)) : Prop :=
  ∀ᵉ (u ∈ besselU) (u' ∈ besselU) (γ : S.G E), u⁻¹ * γ * u' ∈ T ↔ γ ∈ T

def termsOfLink (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) : Set (S.G E) :=
  {γ : S.G E | S.termDisc γ ≠ 0 ∧ link γ = Λ}

export IsAdmissible (one_le_abs_realM abs_realM_le N_le)

end Filling

end New

end
