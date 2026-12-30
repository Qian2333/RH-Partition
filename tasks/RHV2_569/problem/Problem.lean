import Lib.Adelic.AutomorphicForms.BlockPeriods
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.Weil.DualPair.MixedModel
import Lib.Weil.Periods.BesselIntegral
import Lib.Weil.Periods.Equivariant

noncomputable section

lemma New.Seesaw.x_inv_mulVec_matrixToVec {E ι ι' : Type} [Field E] [CMType E] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} (w : Matrix ι' ι (𝔸 E)) :
    (V.hom V').x⁻¹.val.mulVec (matrixToVec w) = V.homAtPoint V' w := by sorry

namespace New.Seesaw

open Matrix Kronecker Space Splitting Subtype WeilData

variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] {t : n → ℤˣ} {t₀ : n₀ → ℤˣ} {m : Type*} {g : G E t} {g₀ : G E t₀}
  {u : unitary (𝔸 E)} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}

@[simp]
lemma ratCoordMatrix_onHom :
    (U.hom V₀).ratCoordMatrix (G.onHom (g, g₀)) =
      V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by sorry

lemma pairWeil_homHeisenbergOp [WeilData E]
    (a b : AutChar E) (w : Matrix n₀ n (𝔸 E)) (f : 𝒮 (U.hom V₀)) :
    pairWeil U V₀ a b (g, g₀) (homHeisenbergOp w f) =
      homHeisenbergOp (V₀.ratCoordMatrix g₀ * w * U.ratCoordMatrix g⁻¹)
        (pairWeil U V₀ a b (g, g₀) f) := by sorry

lemma det_ratCoordMatrix (g : G E t) : (U.ratCoordMatrix g).det = g.det := by sorry

lemma det_eq_one_of_hasDegreeGe_one (h_deg : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
    g.det = 1 := by sorry

lemma det_inclX {g : G E (1 : n₀ → ℤˣ)} {N : E} {s : ℕ} {U : Space E n t}
    (Y : Grading U N n₀ s) : (Y.inclX g).det = g.det := by sorry

lemma kAdelic_mul_submatrix (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val) (B : Matrix n m (𝔸 E)) (h : HasDegreeGe wt 0 1 B) :
    D.kAdelic * B.submatrix val id = U.x⁻¹.val * B := by sorry

lemma kAdelic_mulVec (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)
    {y : n → 𝔸 E} (h : ∀ i : n, ¬0 < wt i → y i = 0) :
    D.kAdelic *ᵥ y ∘ val = ↑U.x⁻¹ *ᵥ y := by sorry

lemma actsOnFrame_submatrix_ratCoordMatrix (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val)
    (h : ∀ i l : n, wt i < 1 → 0 < wt l → U.ratCoordMatrix g i l = 0) :
    D.ActsOnFrame g (submatrix (U.ratCoordMatrix g) val val) := by sorry

lemma zeroTerm_omega_of_inclMatrix [WeilData E] (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val) {C : Matrix n n (𝔸 E)}
    (hC : HasDegreeGe 0 wt 0 (U.ratCoordMatrix g - C)) (h_uni : HasDegreeGe wt (0 ⊓ wt) 1 (C - 1))
    (hu : C.det = u.val)
    (h_rows : HasDegreeGe wt 0 1
      (U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀))
    (f : 𝒮 U) :
    D.zeroTerm (U.ω g f) = (upsilonU1.val u).val⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by sorry

end New.Seesaw

namespace New

open Matrix Seesaw QuotientAddGroup Subtype WeilData Function Space Splitting Circle Set Heisenberg
  MeasureTheory

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {N : E}
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

omit [WeilData E] in
lemma Space.ratCoordMatrix_mem_ratMatrices {γ : G E ε} (hγ : γ ∈ V.Γ) :
    V.ratCoordMatrix γ ∈ ratMatrices E ι ι := by sorry

omit [WeilData E] in

lemma Space.mul_mem_ratMatrices {γ : G E ε} {δ : G E ε'} {w : Matrix ι' ι (𝔸 E)}
    (hγ : γ ∈ V.Γ) (hδ : δ ∈ V'.Γ) (hw : w ∈ ratMatrices E ι' ι) :
    V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) ∈ ratMatrices E ι' ι := by sorry

def Space.ratParabolic (V : Space E ι' ε') : Subgroup (G E ε') :=
  V.Γ ⊓ (parabolic fun b ↦ -d b).comap V.ratCoordMatrix.toHomUnits

namespace Grading

def constTerm (w : Matrix ι' ι (𝔸 E)) : ℂ :=
  quotMean (ratVectors E (ι' × ι)) fun v : ι' × ι → 𝔸 E ↦
    homHeisenbergOp w f
      (V.homAtPoint V' (vecToMatrix fun r : ι' × ι ↦ if 0 < Y.mapDegree d r then v r else 0))

abbrev constTermAtStringMap (g : G E ε) (h : G E ε') : ℂ :=
  Y.constTerm Y'.gradeOf (twistedPairWeil α (g, h) f) (Y.stringMap Y')

def unfoldStep (W : Y.besselGroup → ℂ) (h : G E ε') : ℂ :=
  ∫ r : Y.besselGroup, W r * Y.constTermAtStringMap Y' α f r h ∂Y.besselMeasure

variable {d α f Y} {W : Y.besselGroup → ℂ} {Y' : Grading V' N X' (s - 1)}

instance : Countable (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "ι", "ι'", "X", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.7", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.10", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.13", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.16", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.19", "inst._@.Lib.Weil.Periods.ConstantTerm.65219437._hygCtx._hyg.28", "s", "N", "ε", "V", "Y", "d"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [WeilData E] in

lemma gradedGram_apply_eq_zero (Y : Grading V N X s) (M : E) {i k : ι}
    (hik : Y.stringReversal i ≠ k) : gradedGram Y.indexEquiv M i k = 0 := by sorry

omit [WeilData E] in

lemma hom_J_eq_zero_of_mapDegree_ne_neg (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (a b : ι' × ι) (hab : Y.mapDegree d a ≠ -Y.mapDegree d b) : (V.hom V').J a b = 0 := by sorry

lemma exists_splitting_k_eq_inclMatrix (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
      (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}), D.k = inclMatrix E val := by sorry

section Splitting

variable {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ} {U : Space E n₀ t₀}

omit [WeilData E] in

lemma J_inv_mul_k_mul_eq_diagonal (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}) (hD : D.k = inclMatrix E val) :
    (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
      diagonal fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0 := by sorry

omit [Fintype X] in

lemma constTerm_eq_theta_zeroTerm (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r})
    (hD : D.k = inclMatrix E val) (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by sorry

end Splitting

lemma exists_splitting_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
        (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}),

      D.k = inclMatrix E val ∧

      (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
        diagonal (fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0) ∧

      ∀ (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
        Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by sorry

lemma constTerm_congr_rat (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (w w' : ratMatrices E ι' ι) (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.constTerm d f w = Y.constTerm d f w' := by sorry

lemma constTerm_out (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (w : ratMatrices E ι' ι) :
    Y.constTerm d f (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d).out = Y.constTerm d f w := by sorry

omit [WeilData E] [Fintype X] [Fintype X'] in

lemma agreesWithStringMap_congr_rat (hd_le : d ≤ Y'.gradeOf ⊔ 0) {w w' : ratMatrices E ι' ι}
    (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.AgreesWithStringMap Y' w ↔ Y.AgreesWithStringMap Y' w' := by sorry

lemma constTerm_eq_homBicharacter_mul (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (w w' : Matrix ι' ι (𝔸 E)) (h_deg : HasDegreeGe d Y.gradeOf 1 (w - w')) :
    Y.constTerm d f w' = V.homBicharacter V' w w' * Y.constTerm d f w := by sorry

lemma exists_equiv_constTerm_eq_theta_slice (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ} {U : Space E n₀ t₀}
    (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}) (hD : D.k = inclMatrix E val) :
    ∃ e : ({r // 0 < Y.mapDegree d r} → E) ≃ (ratMatrices E ι' ι ⧸ Y.nonnegMaps d),
      ∀ (f : 𝒮 (V.hom V')) (a : {r // 0 < Y.mapDegree d r} → E),
        Y.constTerm d f (e a).out = U.θ (D.slice (toAdele ∘ a) f) := by sorry

lemma hasSum_constTerm_out (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    HasSum (fun x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d ↦ Y.constTerm d f x.out) (f 0) := by sorry

lemma exists_tsum_enorm_constTerm_le (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ M : NNReal, ∀ f : 𝒮 (V.hom V'),
      ∑' x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖Y.constTerm d f x.out‖ₑ ≤ M * ‖f‖ₑ := by sorry

lemma hasSum_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :

    HasSum (fun x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d ↦ Y.constTerm d f x.out) (f 0) ∧

    ∃ M : NNReal, ∀ f : 𝒮 (V.hom V'),
      ∑' x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖Y.constTerm d f x.out‖ₑ ≤ M * ‖f‖ₑ := by sorry

variable (Y) in

def agreeingClasses (Y' : Grading V' N X' (s - 1)) (d : ι' → ℤ) :
    Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :=
  {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d | Y.AgreesWithStringMap Y' w.out}

lemma tsum_constTerm_agreesWithStringMap (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (hd_le : d ≤ Y'.gradeOf ⊔ 0) :
    ∑' x : Y.agreeingClasses Y' d,
        Y.constTerm d f (x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d).out =
      quotMean (ratMatrices E ι ι') fun v : Matrix ι ι' (𝔸 E) ↦
        let y : Matrix ι ι' (𝔸 E) :=
          of fun (a : ι) (b : ι') ↦ if 0 ⊔ Y'.gradeOf b < Y.gradeOf a then v a b else 0
        homHeisenbergOp (V'.formAdjoint V y) f 0 /
          stdAddChar E (toAdele j * (y * Y.stringMap Y').trace) := by sorry

omit [Fintype X] in

lemma constTerm_mul_of_zeroTerm_eq {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ}
    {U : Space E n₀ t₀} (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r})
    (hD : D.k = inclMatrix E val) {γ : G E ε} {δ : G E ε'}
    (h_zero : ∀ Ψ : 𝒮 (V.hom V'), D.zeroTerm (twistedPairWeil α (γ, δ) Ψ) 0 = D.zeroTerm Ψ 0)
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by sorry

lemma constTerm_mul_of_mem_ratBessel (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.ratBessel) (hδ : δ ∈ V'.ratParabolic d)
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by sorry

omit [Fintype X] [WeilData E] in

lemma hasDegreeGe_ratCoordMatrix_onHom_sub_one {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.unipotent)
    (hδ : HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1)) :
    HasDegreeGe (Y.mapDegree d) (Y.mapDegree d) 1
      ((V.hom V').ratCoordMatrix (G.onHom (γ, δ)) - 1) := by sorry

lemma constTerm_mul_of_mem_unipotent (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.unipotent)
    (hδ : HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1))
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by sorry

lemma constTerm_mul (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) {γ : G E ε} {δ : G E ε'}
    (h_rat_or_unip : (γ ∈ Y.ratBessel ∧ δ ∈ V'.ratParabolic d) ∨
      (γ ∈ Y.unipotent ∧ HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1)))
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by sorry

lemma IsEquivariant.unipotent_mul_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (hW : Y.IsEquivariant W) {u : Y.besselGroup} {w : Matrix ι' ι (𝔸 E)}
    (hu_deg : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hw_deg : HasDegreeGe d Y.gradeOf 1 (w * (V.ratCoordMatrix u - 1)))
    (r : Y.besselGroup) (h : G E ε') :
    W (u * r) * Y.constTerm d (twistedPairWeil α (u.1 * r.1, h) f) w =
      V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') /
        V.homBicharacter V' (w * V.ratCoordMatrix u) w *
          (W r * Y.constTerm d (twistedPairWeil α (r.1, h) f) w) := by sorry

lemma constTermAtStringMap_rat_mul (γ : Y.ratBessel) (δ : Y'.ratBessel) (g : G E ε) (h : G E ε') :
    Y.constTermAtStringMap Y' α f (γ * g) (δ * h) = Y.constTermAtStringMap Y' α f g h := by sorry

lemma continuous_unfoldStep (hW : Y.IsEquivariant W) : Continuous (Y.unfoldStep Y' α f W) := by sorry

lemma unfoldStep_rat_mul : Y'.ratBessel.FixesLeft (Y.unfoldStep Y' α f W) := by sorry

lemma isEquivariant_unfoldStep (hW : Y.IsEquivariant W) (hc : Y'.genericConst = Y.genericConst)
    (h : G E ε') :
    Y'.IsEquivariant fun γ : Y'.besselGroup ↦ Y.unfoldStep Y' α f W (γ * h) := by sorry

end Grading

end New

end
