import Lib.Weil.DualPair.ThetaLiftConvergence
import Lib.Weil.Periods.ConstantTerm

noncomputable section

lemma New.exists_equiv_quotient_prod_block {Λ Y : Type*} [Group Λ] [MulAction Λ Y] {S : Subgroup Λ}
    {C D : Set Y} (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) :
    ∃ e : (Λ ⧸ S) × C ≃ D, ∀ (q : Λ ⧸ S) (y : C), (e (q, y) : Y) = q.out • (y : Y) := by sorry

namespace New.Grading

open Subgroup MeasureTheory Set MulAction ProbabilityTheory Space QuotientAddGroup Subtype ENNReal
  ContinuousLinearMap

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} (Y' : Grading V' N X' (s - 1)) [WeilData E]
  (α : ∀ (n : Type) [Fintype n], AutChar E) (Φ : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ} {d : ι' → ℤ}

noncomputable def ratSubst (p : Y.ratBessel × V'.ratParabolic d) :
    ratMatrices E ι' ι →+ ratMatrices E ι' ι :=
  .mk' (fun w ↦ ⟨V'.ratCoordMatrix p.2 * (w.1 * V.ratCoordMatrix p⁻¹.1),
    mul_mem_ratMatrices p⁻¹.1.2.1 p.2.2.1 w.2⟩) (by simp [Matrix.add_mul, Matrix.mul_add])

section

omit [WeilData E]

lemma nonnegMaps_le_comap_ratSubst (p : Y.ratBessel × V'.ratParabolic d) :
    Y.nonnegMaps d ≤ (Y.nonnegMaps d).comap (ratSubst p) := by sorry

noncomputable instance :
    MulAction (Y.ratBessel × V'.ratParabolic d) (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) where
  smul p := map _ _ (ratSubst p) (nonnegMaps_le_comap_ratSubst p)
  one_smul := by simp [forall_mk, HSMul.hSMul, ratSubst]
  mul_smul := by simp [forall_mk, HSMul.hSMul, ratSubst, Matrix.mul_assoc]

lemma mk_out_smul (p : Y.ratBessel × V'.ratParabolic d) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    ((p • w).out : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = ratSubst p w.out := by sorry

omit [Fintype X'] in

lemma agreesWithStringMap_out_smul (hd_le : d ≤ Y'.gradeOf ⊔ 0)
    (p : Y.ratBessel × V'.ratParabolic d) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    Y.AgreesWithStringMap Y' (p • w).out ↔
      Y.AgreesWithStringMap Y' (V'.ratCoordMatrix p.2 * (w.out.1 * V.ratCoordMatrix p⁻¹.1)) := by sorry

end

variable (W) in

noncomputable def classTerm (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) (h : G E ε')
    (r : Y.besselGroup) : ℂ :=
  W r * Y.constTerm d (twistedPairWeil α (r.1, h) Φ) w.out

lemma continuous_classTerm (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    Continuous ↿(classTerm α Φ W w) := by sorry

lemma classTerm_smul (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (γ : Y.ratBessel) (δ : V'.ratParabolic d)
    (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) (h : G E ε') (r : Y.besselGroup) :
    classTerm α Φ W ((γ, δ) • w) (δ * h) (Subgroup.inclusion inf_le_right γ * r) =
      classTerm α Φ W w h r := by sorry

lemma exists_tsum_enorm_classTerm_le (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ a : NNReal, ∀ (h : G E ε') (δ : V'.ratParabolic d)
      (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) (r : Y.besselGroup),
      ∑' w : S, ‖classTerm α Φ W w.1 h r‖ₑ ≤ ‖pairWeil V V' (α ι) (α ι') (1, δ * h)‖ₑ * a := by sorry

lemma lintegral_tsum_enorm_classTerm_lt_top (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) :
    ∫⁻ r : Y.besselGroup, ∑' w : S, ‖classTerm α Φ W w.1 h r‖ₑ ∂Y.besselMeasure < ∞ := by sorry

lemma hasSum_integral_classTerm (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) :
    HasSum (fun w : S ↦ ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure)
      (∫ r : Y.besselGroup, ∑' w : S, classTerm α Φ W w.1 h r ∂Y.besselMeasure) := by sorry

lemma exists_classTerm_mul_eq_of_not_survives (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d} (h_killed : ¬Y.Survives Y' d w.out) :
    ∃ (u : Y.besselGroup) (c : ℂ), ‖c‖ = 1 ∧ c ≠ 1 ∧
      ∀ r : Y.besselGroup, classTerm α Φ W w h (u * r) = c • classTerm α Φ W w h r := by sorry

lemma integral_tsum_classTerm_eq_zero (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)} (h_killed : ∀ w ∈ S, ¬Y.Survives Y' d w.out)
    (h_stable : ∀ w ∈ S, ∀ γ : Y.ratBessel, (γ, (1 : V'.ratParabolic d)) • w ∈ S) :
    ∫ r : Y.besselGroup, ∑' w : S, classTerm α Φ W w.1 h r ∂Y.besselMeasure = 0 := by sorry

lemma tsum_integral_eq_of_not_survives (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {A B : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)} (hAB : A ⊆ B)
    (h_killed : ∀ w ∈ B \ A, ¬Y.Survives Y' d w.out)
    (h_stable : ∀ w ∈ B \ A, ∀ γ : Y.ratBessel, (γ, (1 : V'.ratParabolic d)) • w ∈ B \ A) :
    ∑' w : A, ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      ∫ r : Y.besselGroup, ∑' w : B, classTerm α Φ W w.1 h r ∂Y.besselMeasure := by sorry

variable (Y) in

def agreeingTranslates : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) :=
  {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0 |
    ∃ δ : V'.ratParabolic 0, ((1 : Y.ratBessel), δ) • w ∈ Y.agreeingClasses Y' 0}

omit [WeilData E] in

lemma smul_mem_agreeingClasses_iff (hd_le : d ≤ Y'.gradeOf ⊔ 0)
    (p : Y.ratBessel × V'.ratParabolic d) {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d}
    (hw : w ∈ Y.agreeingClasses Y' d) :
    p • w ∈ Y.agreeingClasses Y' d ↔ (p.2 : G E ε') ∈ Y'.besselGroup := by sorry

include Y' in

lemma tsum_classTerm (h : G E ε') (r : Y.besselGroup) :
    ∑' w : (univ : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0)), classTerm α Φ W w.1 h r =
      W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) := by sorry

lemma tsum_agreeingTranslates (hW : Y.IsEquivariant W) (h : G E ε') :
    ∑' w : Y.agreeingTranslates Y', ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      ∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) ∂Y.besselMeasure := by sorry

lemma tsum_integral_classTerm_agreeingClasses (hW : Y.IsEquivariant W) (h : G E ε') :
    ∑' w : Y.agreeingClasses Y' 0, ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      Y.unfoldStep Y' α Φ W h := by sorry

lemma exists_equiv_agreeingTranslates (hW : Y.IsEquivariant W) :
    ∃ e : (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) × Y.agreeingClasses Y' 0 ≃ Y.agreeingTranslates Y',
      ∀ (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (w : Y.agreeingClasses Y' 0) (h : G E ε'),
        classTerm α Φ W (e (q, w)).1 h = classTerm α Φ W w.1 ((q.out : G E ε')⁻¹ * h) := by sorry

lemma hasSum_unfoldStep (hW : Y.IsEquivariant W) (h : G E ε') :
    HasSum (fun q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ ↦
        Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h))
      (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) := by sorry

include Y' in

lemma exists_tsum_enorm_classTerm_mul_le (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy_rapid : V'.IsRapid y) :
    ∃ c : NNReal, ∀ (h : G E ε') (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0))
      (r : Y.besselGroup), ∑' w : S, ‖classTerm α Φ W w.1 h r * y h‖ₑ ≤ c := by sorry

lemma exists_tsum_enorm_unfoldStep_mul_le (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy_rapid : V'.IsRapid y) :
    ∃ c : NNReal, ∀ h : G E ε', ∑' q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ,
      ‖Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h) * y h‖ₑ ≤ c * Y.besselMeasure univ := by sorry

lemma integral_besselGroup_unfold (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy : V'.IsAutomorphic y) (hy_rapid : V'.IsRapid y) :
    Integrable (fun h : G E ε' ↦ Y.unfoldStep Y' α Φ W h * y h) Y'.ratBessel.quotMeasure ∧
    ∫ r : Y.besselGroup, W r * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h ∂V'.quotMeasure ∂Y.besselMeasure =
      ∫ h : G E ε', Y.unfoldStep Y' α Φ W h * y h ∂Y'.ratBessel.quotMeasure := by sorry

end New.Grading

end
