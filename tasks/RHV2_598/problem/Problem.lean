import New.Spanning.Frames.TopCorrelation
import New.Spanning.MainTerm.FillingLevel
import New.Spanning.MainTerm.KloostermanSum
import New.Spanning.Unfolding.AmplitudeSums

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

lemma translateByClassReps_inv_mul_mul (c c' : S.Classes) (u γ u' : S.G E) :
    S.translateByClassReps c c' (u⁻¹ * γ * u') =
      (S.translateByClassReps c c u)⁻¹ * S.translateByClassReps c c' γ *
        S.translateByClassReps c' c' u' := by sorry

lemma translateByClassReps_mem_floorGroup {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (c c' : S.Classes) :
    S.translateByClassReps c c' σ ∈ floorGroup 𝔰.ϱ := by sorry

lemma orbitPoint_top_translateByClassReps_inv {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (c c' : S.Classes) :
    orbitPoint 𝔰.top (S.translateByClassReps c c' σ)⁻¹ =
      vectorOfLastEntry S.piN (algebraMap E (𝔸f E) (S.frameProducts σ 𝔰.top 𝔰.top))
        (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) := by sorry

lemma mul_star_dotProduct_eq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    S.N * star (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) ⬝ᵥ
        (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) =
      S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 := by sorry

lemma translateByClassReps_weylElem_mul (c c' : S.Classes) (p : ℕ → Eˣ) (σ : S.G E) :
    S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ) =
      weylElem 𝔰.ϱ (Units.map (algebraMap E (𝔸f E)) ∘ p) * S.translateByClassReps c c' σ := by sorry

end

lemma leadingMinor_mem_boundedNonzeroIntegers [WeilData E]
    [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (h_amp : S.amplitude .cut c c' γ ≠ 0) {l : Fin (𝔰.n + 1)}
    (h_ne : leadingMinor (S.frameProducts γ) l ≠ 0) :
    leadingMinor (S.frameProducts γ) l ∈ S.boundedNonzeroIntegers := by sorry

lemma entry_mem_entrySet [WeilData E]
    [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top = p 𝔰.ϱ)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0)
    {a : ℕ} (ha : a ≤ 𝔰.ϱ) : p a ∈ S.entrySet := by sorry

instance isStarStable_integralOff : IsStarStable (integralOff T) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.New.Spanning.MainTerm.GlobalToLocal.2675334571._hygCtx._hyg.3", "inst._@.New.Spanning.MainTerm.GlobalToLocal.2675334571._hygCtx._hyg.6", "T", "inst._@.New.Spanning.MainTerm.GlobalToLocal.2675334571._hygCtx._hyg.18"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

section

lemma isIntegralOff_of_mem_termsOver {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c') :
    S.IsIntegralOff T (S.translateByClassReps c c u) ∧
      S.IsIntegralOff T (S.translateByClassReps c c' σ) := by sorry

lemma isIntegralOff_weylElem_mul {c c' : S.Classes} {σ : S.G E} {p : ℕ → Eˣ}
    (hp : ∀ a < 𝔰.ϱ, (p a).val ∈ ratIntegralOff T ∧ (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' σ)) :
    S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) := by sorry

variable (S T) in

structure NamesLink (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) (t : Eˣ) (σ : S.G E)
    (k : S.latticeStabilizer) : Prop where

  mem_floorGroup : σ ∈ floorGroup 𝔰.ϱ

  frameProducts_top_top : S.frameProducts σ 𝔰.top 𝔰.top = t

  sq_lt_norm_sq (v : InfinitePlace E) : S.N ^ 2 < ‖Φ v t.1‖ ^ 2

  reduction_eq : S.reduction k = s

  link_eq : Λ = link (weylElem 𝔰.ϱ 1 * σ)

  mem_entrySet : t ∈ S.entrySet

  isIntegralOff : S.IsIntegralOff T (S.translateByClassReps c c' σ)

lemma sq_lt_norm_sq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (v : InfinitePlace E) :
    S.N ^ 2 < ‖Φ v (S.frameProducts σ 𝔰.top 𝔰.top)‖ ^ 2 := by sorry

lemma injective_bigCellTerm {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (t : Eˣ) :
    Injective fun i : (Fin 𝔰.ϱ → S.entrySet) × (S.ratMiddle E).besselU × (S.ratMiddle E).besselU ↦
      i.2.1.val * (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (i.1 a).val) t) * σ) * i.2.2.val⁻¹ := by sorry

lemma weylElem_padTuple (p : ℕ → Eˣ) (t : Eˣ) :
    (weylElem 𝔰.ϱ p : S.G E) = weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ p a) t) := by sorry

end

lemma head_and_last_mem_entrySet [WeilData E] [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL}
    {u u' σ : S.G E} {p : ℕ → Eˣ} {t : Eˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (ht : S.frameProducts σ 𝔰.top 𝔰.top = t) (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0) :
    (∀ a : Fin 𝔰.ϱ, p a ∈ S.entrySet) ∧ t ∈ S.entrySet := by sorry

lemma mem_termsOfLink_bigCell {σ : S.G E} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (hΛ : Λ = link (weylElem 𝔰.ϱ 1 * σ)) (p : ℕ → Eˣ) {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    u * (weylElem 𝔰.ϱ p * σ) * u'⁻¹ ∈ S.termsOfLink Λ := by sorry

lemma exists_amplitudeSum_eq_sum_cosetAmplitude [WeilData E] [S.IsAdmissible] {c c' : S.Classes}
    {s : S.ResidueGL} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (h_entry_units : ∀ t ∈ S.entrySet, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T)
    (h_sum_ne : S.amplitudeSum .cut (S.termsOfLink Λ) c s c' ≠ 0)
    (h_minors : ∀ γ ∈ S.termsOver c s c', ∀ l : Fin 𝔰.n,
      leadingMinor (S.frameProducts γ) l.castSucc ≠ 0) :
    ∃ (t : Eˣ) (σ : S.G E) (k : S.latticeStabilizer), S.NamesLink T c s c' Λ t σ k ∧
      S.amplitudeSum .cut (S.termsOfLink Λ) c s c' = ∑ p : Fin 𝔰.ϱ → S.entrySet,
        S.cosetAmplitude .cut c s c'
          (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t) * σ) := by sorry

theorem vectorOfLastEntry_evalPlaces (t : 𝔸f E) (x : 𝔰.κ → 𝔸f E) :
    vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t) (evalPlaces T ∘ x) =
      evalPlaces T ∘ vectorOfLastEntry S.piN t x := by sorry

lemma toPlaces_translateByClassReps_weylElem_mul {σ : (S.ratMiddle E).G} {p : ℕ → Eˣ}
    (c c' : S.Classes) :
    S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) =
      weylElem 𝔰.ϱ (Units.map (ratToPlaces T) ∘ p) *
        S.toPlaces T (S.translateByClassReps c c' σ) := by sorry

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

theorem _root_.New.Floors.IntegralPlace.modulus_evalPlaces_rpow_half {x : Eˣ}
    (hx : x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T) :
    P.modulus (evalPlaces T x.val) ^ (2⁻¹ : ℝ) = (∏ v : InfinitePlace E, ‖Φ v x.val‖ₑ)⁻¹ := by sorry

theorem IsFillingData.mem_principalLevel_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈ F.congruenceSubgroup := by sorry

theorem IsFillingData.reduction_eq_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (k l : S.latticeStabilizer) :
    S.reduction k = S.reduction l ↔ (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congruenceSubgroup := by sorry

theorem IsFillingData.psi_simpleRootSum_eq_unipotentChar [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (h_off : S.IsIntegralOff T x) :
    P.ψ (F.levelUnit⁻¹.val * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x := by sorry

theorem IsFillingData.modulus_levelUnit [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    P.modulus F.levelUnit = (S.M ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by sorry

theorem IsFillingData.unipotentOrder_mul_unipotentMass_eq_one [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    S.unipotentOrder * F.unipotentMass = 1 := by sorry

theorem IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] {B : Subgroup S.GFin}
    {μ : Measure (U (S.latticeMiddle (LocProd T)).splitGram)} [SFinite μ]
    (h_supp : ∀ᵐ z : U (S.latticeMiddle (LocProd T)).splitGram ∂μ,
      ∃ x ∈ B, S.toPlaces T x = z ∧ S.IsIntegralOff T x)
    (h_inv : ∀ x ∈ B, μ ∗ₘ Measure.dirac (S.toPlaces T x) = μ) :
    Nat.card (S.reducedImage B) * μ F.congruenceSubgroup =
      μ (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) := by sorry

omit P in

lemma hasSum_besselOrbitalIntegral_cosetAmplitude [WeilData E]
    [S.IsAdmissible] {side : FullOrCut} {σ : S.G E}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (p : ℕ → Eˣ) {c c' : S.Classes} {s : S.ResidueGL} {ι ι' : Type}
    {r : ι → S.G E} {r' : ι' → S.G E} (hr : ∀ w : ι, r w ∈ besselU) (hr' : ∀ w : ι', r' w ∈ besselU)
    (r_inj : Injective r) (r'_inj : Injective r')
    (h_rep : ∀ u ∈ besselU, ∀ u' ∈ besselU,
      u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c' →
        (∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r) ∧
        ∃! v' : S.classUnipotent c', u' * v'.val⁻¹ ∈ range r') :
    HasSum
      (fun w : ι × ι' ↦ (S.termsOver c s c').indicator
        (fun δ : S.G E ↦ besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf δ))
        ((r w.1)⁻¹ * (weylElem 𝔰.ϱ p * σ) * r' w.2))
      (S.cosetAmplitude side c s c' (weylElem 𝔰.ϱ p * σ)) := by sorry

lemma IsFillingData.mem_termsOver_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c c' : S.Classes} {γ : S.G E} (k : S.latticeStabilizer)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ)) :
    γ ∈ S.termsOver c (S.reduction k) c' ↔
      (S.toPlaces T k)⁻¹ * S.toPlaces T (S.translateByClassReps c c' γ) ∈ F.congruenceSubgroup := by sorry

lemma IsFillingData.exists_injective_mem_besselU_and_isIntegralOff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] (c : S.Classes) :
    ∃ r : F.UnipotentCosets → S.G E,
      Injective r ∧
      (∀ w : F.UnipotentCosets, r w ∈ besselU) ∧
      (∀ w : F.UnipotentCosets, S.IsIntegralOff T (S.translateByClassReps c c (r w))) ∧
      (∀ w : F.UnipotentCosets,
        w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c c (r w)) ∈ F.congruenceSubgroup) ∧
      ∀ u ∈ besselU, S.IsIntegralOff T (S.translateByClassReps c c u) →
        ∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r := by sorry

lemma IsFillingData.extendedBesselChar_toPlaces_translateByClassReps [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c : S.Classes} {u : S.G E} (hu : u ∈ besselU)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c u)) :
    P.extendedBesselChar F.levelUnit (S.toPlaces T (S.translateByClassReps c c u)) = S.unipotentChar
      (S.ratToFin u) := by sorry

omit P in

lemma besselOrbitalIntegral_ratToInf_besselU_mul {side : FullOrCut} {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) (γ : S.G E) :
    besselOrbitalIntegral volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
      WithLp.toLp 2 (S.besselFn side y))
        (S.ratToInf (u⁻¹ * γ * u')) =
      (S.unipotentChar (S.ratToFin u) * star (S.unipotentChar (S.ratToFin u'))) •
        besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) := by sorry

variable [WeilData E]

theorem IsFillingData.cosetAmplitude_eq_kloostermanSum_smul [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} (k : S.latticeStabilizer) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) :
    S.cosetAmplitude side c (S.reduction k) c' (weylElem 𝔰.ϱ p * σ) =
      F.kloostermanSum (S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)))
        (S.toPlaces T k) •
        besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y))
          (S.ratToInf (weylElem 𝔰.ϱ p * σ)) := by sorry

theorem IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} {Z : F.IntermediateGroup} {k : S.latticeStabilizer}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) {a b : Z.Cosets}
    (hab : (S.toPlaces T k)⁻¹ * a.out.val * b.out.val⁻¹ ∈ F.congruenceSubgroup) :
    let q : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ p
    let γ : S.G E := weylElem 𝔰.ϱ p * σ
    F.scaledOrbitalIntegral Z q (S.toPlaces T (S.translateByClassReps c c' σ))⁻¹ (a, b) •
        besselOrbitalIntegral volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
          WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) =
      (F.headDensity 𝔰.ϱ q 1).toReal • F.groupMeasure.real F.congruenceSubgroup •
        S.cosetAmplitude side c (S.reduction k) c' γ := by sorry

end New.Filling
