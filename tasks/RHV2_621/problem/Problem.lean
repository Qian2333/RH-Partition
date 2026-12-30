import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.General.LinearAlgebra.TensorChains
import New.Spanning.Frames.FiniteShells
import New.Spanning.MainTerm.FillingLevel
import New.Spanning.Unfolding.Climbing

namespace New.Filling

open NumberField Matrix Finset Fintype MeasureTheory Valued Floors ENNReal Subgroup Pi
  IntegralPlace

section OnePlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

open scoped Classical in

noncomputable def chosenPlacesAndConj (S : Filling E 𝔰) : Finset (FinPlace E) :=
  univ.biUnion fun p : Σ i : Fin 2, S.chosenPlaces i ↦
    {(p.2 : FinPlace E), star (p.2 : FinPlace E)}

theorem mem_chosenPlacesAndConj {S : Filling E 𝔰} {w : FinPlace E} :
    w ∈ S.chosenPlacesAndConj ↔
      ∃ (i : Fin 2) (s : FinPlace E), s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) := by sorry

theorem b_pow_ten_le_q {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) {w : FinPlace E} (hw : w ∈ T) :
    S.b ^ 10 ≤ w.q := by sorry

theorem card_le_b_of_subset_chosenPlacesAndConj {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) :
    (#T : ℝ) ≤ S.b := by sorry

theorem volume_integers_diff_intUnits_le [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
    {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
    (hT : T ⊆ S.chosenPlacesAndConj) :
    2 ≤ ENNReal.ofReal (S.b ^ 9) ∧
    volume (P.integers \ P.intUnits : Set (LocProd T)) ≤ (ENNReal.ofReal (S.b ^ 9))⁻¹ := by sorry

theorem add_inv_pow_mul_mul_pow_le {B z k : ℝ≥0∞} {t : ℕ} (hB : 2 ≤ B) (hz : B ^ (t + 1) * z ≤ k) :
    (z + B⁻¹ ^ (t + 1) * k) * B ^ t ≤ k := by sorry

theorem range_toPlaces_latticeStabilizer [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    [fT : T.StarStable] [P : IntegralPlace (LocProd T)] :
    ((S.toPlaces T).comp S.latticeStabilizer.subtype).range =
      unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram := by sorry

section Reduction

variable {S : Filling E 𝔰}

theorem v_ideleM_lt_one {i : Fin 2} (w : S.chosenPlaces i) : v (S.ideleM.val w) < 1 := by sorry

theorem reduceAt_eq_zero_of_inv_ideleM_smul {i : Fin 2} (w : S.chosenPlaces i) {r : Ô E}
    (hr : v ((S.ideleM⁻¹ • (r : 𝔸f E)) w) ≤ 1) :
    New.reduceAt w r = 0 := by sorry

theorem mem_of_inv_ideleM_mem_integralOff {T₀ : Finset (FinPlace E)}
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T₀) {i : Fin 2} (w : S.chosenPlaces i) :
    (w : FinPlace E) ∈ T₀ := by sorry

theorem IsFillingData.reduction_eq_one {T : Finset (FinPlace E)} [fT : T.StarStable]
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (h : S.IsFillingData T F) {i : Fin 2}
    {w : S.chosenPlaces i} (hw : (w : FinPlace E) ∈ T) {k : S.latticeStabilizer}
    (hk : S.toPlaces T k ∈ F.congruenceSubgroup) :
    S.reduction k i w = 1 := by sorry

theorem index_comap_vectorFixer [S.IsAdmissible] {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.FrameVector w) :
    ((S.vectorFixer w d).comap S.reduction).index = S.levelPrime i ^ 𝔰.r - 1 := by sorry

theorem exists_exponent_le_k (S : Filling E 𝔰) :
    ∃ t : ℕ, t + 1 + 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k ∧ 6 * 𝔰.k ≤ 9 * t ∧ t + 1 < 𝔰.r := by sorry

end Reduction

variable [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
  {T T₀ : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

theorem IsFillingData.massIntegral_mul_le_of_relIndex_eq (h : S.IsFillingData T F)
    (hT : T ⊆ S.chosenPlacesAndConj) (Z : F.IntermediateGroup)
    (h_index : Z.val.relIndex (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) =
      S.levelPrime 0 ^ 𝔰.r - 1) :
    F.massIntegral Z *
          F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ≤
      F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        F.groupMeasure Z := by sorry

theorem IsFillingData.exists_intermediateGroup_one_place (h : S.IsFillingData T F)
    (Sg : Finset (S.chosenPlaces 0)) (o : Option Sg)
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T₀)
    (h_places : ∀ w ∈ o, ∀ j : FinPlace E, j ∈ T ↔ j ∈ T₀ ∧ (j = w ∨ star j = w)) :
    ∃ Z : F.IntermediateGroup,

      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧

      F.massIntegral Z *
            F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          o.elim 1 (fun _ : Sg ↦ ENNReal.ofReal (S.b ^ (6 * 𝔰.k))) ≤
        F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          F.groupMeasure Z := by sorry

end OnePlace

section Rings

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

abbrev placeFiber (T : Finset (FinPlace E)) {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι)
    (i : ι) : Finset (FinPlace E) :=
  {w ∈ T | blk w = i}

noncomputable def evalFiber (T : Finset (FinPlace E)) {ι : Type} [DecidableEq ι]
    (blk : FinPlace E → ι) (i : ι) : LocProd T →+* LocProd (placeFiber T blk i) :=
  RingHom.pi fun w : placeFiber T blk i ↦
    evalRingHom _ (⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ : T)

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} {ι : Type} [DecidableEq ι]
  (blk : FinPlace E → ι)

lemma evalFiber_apply (i : ι) (x : LocProd T) (w : placeFiber T blk i) :
    evalFiber T blk i x w = x ⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ := by sorry

lemma forall_placeFiber {E : Type} [Field E] {T : Finset (FinPlace E)} {ι : Type} [DecidableEq ι]
    (blk : FinPlace E → ι) {p : T → Prop} :
    (∀ w : T, p w) ↔
      ∀ (i : ι) (w : placeFiber T blk i), p ⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ := by sorry

lemma eq_iff_evalFiber_eq {x y : LocProd T} :
    x = y ↔ ∀ i : ι, evalFiber T blk i x = evalFiber T blk i y := by sorry

lemma mem_O_iff_evalFiber_mem {x : LocProd T} :
    x ∈ SemilocalField.O ↔ ∀ i : ι, evalFiber T blk i x ∈ SemilocalField.O := by sorry

theorem charOnPlaces_eq_prod_fibers [Fintype ι] (x : LocProd T) :
    S.charOnPlaces T x = ∏ i : ι, S.charOnPlaces (placeFiber T blk i) (evalFiber T blk i x) := by sorry

end Rings

section Groups

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

noncomputable def toFibers (S : Filling E 𝔰) (T : Finset (FinPlace E)) [fT : T.StarStable]
    {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι)
    [∀ i : ι, (placeFiber T blk i).StarStable] :
    U (S.latticeMiddle (LocProd T)).splitGram →*
      ∀ i : ι, U (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram :=
  MonoidHom.pi fun i : ι ↦
    U.map (evalFiber T blk i) (fun _ ↦ rfl) (S.map_splitGram_latticeMiddle (evalFiber T blk i))

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [fT : T.StarStable]
  {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι) [∀ i : ι, (placeFiber T blk i).StarStable]

lemma toFibers_apply (x : U (S.latticeMiddle (LocProd T)).splitGram) (i : ι) (a b : 𝔰.BesselIndex) :
    (S.toFibers T blk x i).val a b = evalFiber T blk i (x.val a b) := by sorry

lemma toFibers_toPlaces (x : U (S.latticeMiddle (𝔸f E)).splitGram) (i : ι) :
    S.toFibers T blk (S.toPlaces T x) i = S.toPlaces (placeFiber T blk i) x := by sorry

lemma toFibers_surjective : Function.Surjective (S.toFibers T blk) := by sorry

lemma mem_unitaryLevel_iff_toFibers {u : (LocProd T)ˣ}
    {x : U (S.latticeMiddle (LocProd T)).splitGram} :
    x ∈ unitaryLevel SemilocalField.O u (S.latticeMiddle (LocProd T)).splitGram ↔
      ∀ i : ι, S.toFibers T blk x i ∈ unitaryLevel SemilocalField.O (u.map (evalFiber T blk i))
        (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram := by sorry

lemma unitaryLevel_eq_comap_toFibers {u : (LocProd T)ˣ} :
    unitaryLevel SemilocalField.O u (S.latticeMiddle (LocProd T)).splitGram =
      (Subgroup.pi Set.univ fun i : ι ↦ unitaryLevel SemilocalField.O (u.map (evalFiber T blk i))
        (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram).comap (S.toFibers T blk) := by sorry

lemma mem_besselU_iff_toFibers {x : U (S.latticeMiddle (LocProd T)).splitGram} :
    x ∈ besselU ↔ ∀ i : ι, S.toFibers T blk x i ∈ besselU := by sorry

end Groups

section Measures

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}
  {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι) [∀ i : ι, (placeFiber T blk i).StarStable]
  [Fintype ι] [P' : ∀ i : ι, IntegralPlace (LocProd (placeFiber T blk i))]

lemma measurableEmbedding_toFibers : MeasurableEmbedding (S.toFibers T blk) := by sorry

lemma extendedBesselChar_eq_prod_toFibers (hψ : P.ψ = S.charOnPlaces T)
    (hψ' : ∀ i : ι, (P' i).ψ = S.charOnPlaces (placeFiber T blk i))
    (a : (LocProd T)ˣ) (x : U (S.latticeMiddle (LocProd T)).splitGram) :
    extendedBesselChar a x = ∏ i : ι, extendedBesselChar (a.map (evalFiber T blk i))
      (S.toFibers T blk x i) := by sorry

variable {F' : ∀ i : ι, PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latticeMiddle (LocProd (placeFiber T blk i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

omit [Fintype ι] in

lemma IsFillingData.levelUnit_eq_map_evalFiber (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i)) (i : ι) :
    (F' i).levelUnit = F.levelUnit.map (evalFiber T blk i) := by sorry

lemma IsFillingData.exists_massIntegral_pi_eq (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i)) :
    ∃ t : ℝ≥0∞, ∀ Y : ∀ i : ι, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G,
      F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) =
        ‖t.toReal‖ₑ ^ 2 * t * ∏ i : ι, (F' i).massIntegral (Y i) ∧
      F.groupMeasure ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) =
        t * ∏ i : ι, (F' i).groupMeasure (Y i) := by sorry

lemma IsFillingData.massIntegral_pi_mul_le (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i))
    {Y W : ∀ i : ι, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G} {c : ι → ℝ≥0∞}
    (h_le : ∀ i : ι, (F' i).massIntegral (Y i) * (F' i).groupMeasure (W i) * c i ≤
      (F' i).massIntegral (W i) * (F' i).groupMeasure (Y i)) :
    F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) *
          F.groupMeasure ((Subgroup.pi .univ W).comap (S.toFibers T blk)) * ∏ i : ι, c i ≤
      F.massIntegral ((Subgroup.pi .univ W).comap (S.toFibers T blk)) *
        F.groupMeasure ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) := by sorry

end Measures

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

theorem exists_option_eq_some_iff {S : Filling E 𝔰} (Sg : Finset (S.chosenPlaces 0))
    (w : FinPlace E) :
    ∃ o : Option Sg, ∀ s : Sg, o = some s ↔ w = s ∨ star w = s := by sorry

theorem IsFillingData.exists_intermediateGroup_places [WeilData E] {S : Filling E 𝔰}
    [S.IsAdmissible] {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (h : S.IsFillingData T F)
    (Sg : Finset (S.chosenPlaces 0)) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T) :
    ∃ Z : F.IntermediateGroup,

      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧

      F.massIntegral Z *
            F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤
        F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          F.groupMeasure Z := by sorry

end New.Filling
