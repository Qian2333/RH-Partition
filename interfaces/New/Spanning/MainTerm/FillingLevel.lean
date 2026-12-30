import New.Spanning.Frames.StandardLevel
import New.Spanning.MainTerm.GlobalSieve

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

section

variable (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

abbrev IsIntegralOff (x : S.GFin) : Prop := x.val ∈ intGL 𝔰.BesselIndex (integralOff T)

noncomputable def cosetAmplitude (side : FullOrCut) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU,
    (S.termsOver c s c').indicator (S.amplitude side c c') (x.1.val * γ * x.2.val⁻¹)

def boundedNonzeroIntegers : Set E :=
  {δ : E | δ ≠ 0 ∧ IsIntegral ℤ δ ∧ ∀ v : InfinitePlace E, ‖Φ v δ‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2)}

lemma finite_boundedNonzeroIntegers : S.boundedNonzeroIntegers.Finite := by sorry

lemma finite_quotient_boundedNonzeroIntegers :
    {t : Eˣ | ∃ δ ∈ S.boundedNonzeroIntegers, ∃ δ' ∈ S.boundedNonzeroIntegers, δ / δ' = t}.Finite := by sorry

noncomputable def entrySet : Finset Eˣ := S.finite_quotient_boundedNonzeroIntegers.toFinset

noncomputable def toPlaces :
    U (S.latticeMiddle (𝔸f E)).splitGram →* U (S.latticeMiddle (LocProd T)).splitGram :=
  U.map (evalPlaces T) (fun x ↦ (star_evalPlaces T x).symm)
    (S.map_splitGram_latticeMiddle (evalPlaces T))

class IsFillingData [P : IntegralPlace (LocProd T)]
    (F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
      (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) :
    Prop extends P.IsLargeLatticeData F where

  psi_eq : P.ψ = S.charOnPlaces T

  levelUnit_eq : F.levelUnit = S.ideleM.map (evalPlaces T)

lemma eventually_mem_integralOff (a : 𝔸f E) :
    ∀ᶠ T : Finset (FinPlace E) in Filter.atTop, a ∈ integralOff T := by sorry

theorem exists_places_integralOff (T₀ : Finset Eˣ) :
    ∃ T : Finset (FinPlace E),
      T.StarStable ∧
      (∀ t ∈ T₀, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T) ∧
      Fact (S.ideleM⁻¹.val ∈ integralOff T) ∧
      S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T) ∧
      (S.N : E)⁻¹ ∈ ratIntegralOff T := by sorry

end

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

lemma ratToInf_weylElem (p : ℕ → Eˣ) (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) := by sorry

lemma ratToInf_weylElem_mul {σ : S.G E} {p : ℕ → Eˣ} (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p * σ) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v := by sorry

theorem exists_isIntegralOff_toPlaces_eq (y : U (S.latticeMiddle (LocProd T)).splitGram) :
    ∃ x : U (S.latticeMiddle (𝔸f E)).splitGram,
      S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
      (y ∈ besselU → x ∈ besselU) ∧
      (y ∈ besselH → x ∈ besselH) := by sorry

theorem mem_unitaryLevel_iff {u : (𝔸f E)ˣ} (hu : u⁻¹.val ∈ integralOff T) :
    x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by sorry

lemma mem_latticeStabilizer_iff :
    x ∈ S.latticeStabilizer ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram := by sorry

end

lemma exists_isAddHaarMeasure_skewAdjoint {i τ : LocProd T} (hi : i ∈ O) (hτ : τ ∈ O)
    (h_sq : -i * i = 1) (h_skew : star i = -i) (h_tr : τ + star τ = 1) :
    ∃ ν : Measure (skewAdjoint (LocProd T)),
      ν.IsAddHaarMeasure ∧
      ν {b : skewAdjoint (LocProd T) | b.val ∈ O} = 1 ∧
      MeasurePreserving
        (fun p : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) ↦ τ * i * p.1.val + p.2.val)
        (ν.prod ν) := by sorry

lemma exists_plancherel_kernel {ψ : AddChar (LocProd T) ℂ}
    (h_dual : ∀ a : LocProd T, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) :
    ∃ G : LocProd T → ℝ,
      Continuous G ∧ Integrable G ∧ 0 ≤ G ∧ G 0 = 1 ∧
      ∫⁻ z : LocProd T, ‖∫ v : LocProd T, G v * ψ (star v * z)‖ₑ ≤ 1 := by sorry

section

omit [WeilData E] [T.StarStable]

lemma forall_charOnPlaces_mul_eq_one_iff (a : LocProd T) :
    (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O := by sorry

open Valued in

lemma locallyIntegrable_prod_one_add_sqrt :
    LocallyIntegrable fun x : LocProd T ↦ ∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) := by sorry

open Valued in

lemma ofReal_genIndex_le_enorm_prod_sq (x : LocProd T) :
    ENNReal.ofReal (genIndex x) ≤ ‖∏ w : T, (1 + √(‖x w‖⁻¹ - 1))‖ₑ ^ 2 := by sorry

end

variable (S T) in
open Valued Finset in

theorem exists_integralPlace : ∃ P : IntegralPlace (LocProd T), P.ψ = S.charOnPlaces T := by sorry

seal Finset.sum in
variable (S T) in

theorem isMulLeftInvariant_haar_inv [P : IntegralPlace (LocProd T)] :
    (haar (G := (S.latticeMiddle (LocProd T)).G)).inv.IsMulLeftInvariant := by sorry

section

omit [WeilData E]

lemma star_neg_inv_deltaE :
    star ((-S.deltaE.val⁻¹ : E) : 𝔸f E) = -((-S.deltaE.val⁻¹ : E) : 𝔸f E) := by sorry

omit [T.StarStable] in

lemma charOnPlaces_apply_eq_ψf (x : LocProd T) :
    S.charOnPlaces T x = (ψf E ((-S.deltaE.val⁻¹ : E) * adeleOfLocal T x) : ℂ) := by sorry

lemma charOnPlaces_add_star (x : LocProd T) : S.charOnPlaces T (x + star x) = 1 := by sorry

end

variable (T) in
open Valued Finset in

theorem exists_isFillingData :
    ∃ _ : IntegralPlace (LocProd T),
      ∃ F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
      S.IsFillingData T F := by sorry

end New.Filling
