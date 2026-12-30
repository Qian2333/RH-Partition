import New.Determinant.AuxiliaryForms.GridFirstColumns
import New.Determinant.AuxiliaryForms.RegularParameters

noncomputable section

namespace New.Exchange

open Matrix Finset Fintype «GL» Space Seesaw Real
open NumberField (InfinitePlace)

section Interlacing

variable {Φ : Type} [Fintype Φ] {κ κ₀ : Φ → ℕ → ℕ} {e e₀ : Φ → ℤ}

lemma diagramWeight_eq_add_succ {N i : ℕ} (τ : Φ) (hi : i + 1 < N) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) =
      κ τ (i + 1) + diagramWeight (fun _ : Φ ↦ N) κ (τ, i + 1) := by sorry

lemma diagramWeight_eq_zero_of_le_succ {N i : ℕ} (τ : Φ) (hi : N ≤ i + 1) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) = 0 := by sorry

lemma add_diagramWeight_mem_Icc_of_interlace {n n' : Type} [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {l : Φ → n → ℤ} {l' : Φ → n' → ℤ}
    (hn : card n' = card n + 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ₀ e₀ l)
    (h_interlace : ∀ (w : Φ) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : Φ) {q : ℕ} (hq : q < card n) :
    (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
      Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
        (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q)) := by sorry

lemma boxes_le_boxes_of_interlace {n n' : Type} [Fintype n] [Fintype n'] (hn : card n' = card n + 1)
    (h_interlace : ∀ w : Φ, ∀ q < card n,
      (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q))) :
    boxes κ₀ (card n) ≤ boxes κ (card n') := by sorry

lemma exists_add_eq_of_interlace {N : ℕ} (hN : 0 < N)
    (h_interlace : ∀ w : Φ, ∀ q < N,
      (e₀ w + diagramWeight (fun _ : Φ ↦ N) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q))) :
    ∃ γ κ₁ : Φ → ℕ → ℕ,
      γ + κ₁ = κ ∧
      (∀ τ : Φ, ∀ q ∈ Ioo 0 N, κ₀ τ q = κ₁ τ q + γ τ (q + 1)) ∧
      ∀ τ : Φ, e₀ τ = e τ + κ₁ τ N := by sorry

end Interlacing

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}

lemma norm_dotProduct_mulVec_le_of_isDualPairing [DecidableEq n] {l : InfinitePlace E → n → ℤ}
    {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ} (hA : IsDualPairing κ κ' e e' l A)
    (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n κ → ℂ) :
    ‖v' ⬝ᵥ A.map (↑) *ᵥ v‖ ≤ √(weylNormSq v' * weylNormSq v) := by sorry

structure IsBranchingPairing [DecidableEq n'] [DecidableEq n]
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (e e' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ) : Prop where

  exists_equivariant : ∃ N : InfinitePlace E → ℤ,
    (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R]
        (f : InfinitePlace E → S →+* R) (g : U (1 : Matrix n n S)) (u : U (1 : Matrix Unit Unit S))
        (v' : WeylIndex n κ' → R) (v : WeylIndex n' κ → R),
      weylRep κ' e' (fun τ : InfinitePlace E ↦ g.val.map (f τ)) *ᵥ v' ⬝ᵥ
          B.map (↑) *ᵥ
            weylRep κ e (fun τ : InfinitePlace E ↦ (U.block σ (g, u)).val.map (f τ)) *ᵥ v =
        (∏ τ : InfinitePlace E, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ B.map (↑) *ᵥ v) ∧
    ∀ τ : InfinitePlace E, (N τ).natAbs ≤ boxes κ (Fintype.card n') + (e τ).natAbs

  norm_le : ∀ M : ℕ, boxes κ (Fintype.card n') ≤ M →
    ∀ (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n' κ → ℂ),
      ‖v' ⬝ᵥ B.map (↑) *ᵥ v‖ ≤ ((M ^ M) ^ 3 : ℕ) * √(New.weylNormSq v') * √(New.weylNormSq v)

  exists_integral_eq : ∀ g : GInf E t, ∃ c : ℂ,
    ∀ (V : Space E n s) [V.IsStd] (η : AlgForm n κ' e') (φ : AlgForm n' κ e) (u : Gf E Unit)
      (K : Subgroup (Gf E n)) [IsLevel K],
    ∫ x : G E s, ofAlgForm (-l) s η x *
        ofAlgForm l' t φ (G.reindex σ hσ (G.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure =
      c / stdLevelIndex K *
        classIntegral stdRatPoints K fun h : Gf E n ↦
          η.val h ⬝ᵥ B.map (↑) *ᵥ φ.val (U.block σ (h, u))

lemma exists_isBranchingPairing [DecidableEq n'] [DecidableEq n] [Nonempty n]
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (ht : t = 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ' e' (-l))
    (h_interlace : ∀ (w : InfinitePlace E) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1) :
    ∃ B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ, IsBranchingPairing hσ e e' l l' B := by sorry

omit [CMType E] in

lemma le_div_two_add_of_paramsCorrespond {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond (n := n) (n' := n') γ γ' l l' 1 1)
    (h_lt : card n < card n') (w : InfinitePlace E) (i : n) :
    γ' w ≤ l w i / 2 + card n / 2 := by sorry

end New.Exchange

namespace New.Data

section LastPathDefs

open Fintype Subgroup Exchange Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

abbrev LastPathIndex : Type := D.GridIndex z j D.m

theorem exists_isLiftWeight_isHCParam :
    ∃ (κ : D.Φ → ℕ → ℕ) (e : ℕ → D.Φ → ℤ),
      (∀ i : ℕ, IsLiftWeight (D.LastPathIndex z i) (D.LastPathIndex z (i + 1)) κ
        (D.gridWeight z i (D.LastPathIndex z (i + 1))) (e i)) ∧
      (∀ i : ℕ, D.gridWeight z i (D.LastPathIndex z i) = e (i + 1)) ∧
      ∀ i ≤ D.m, IsHCParam κ (e i) (-D.gridParam z 0 i D.m) := by sorry

def lastPathColumns : D.Φ → ℕ → ℕ := (D.exists_isLiftWeight_isHCParam z).choose

def lastPathDetExp : ℕ → D.Φ → ℤ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose

lemma isLiftWeight_lastPathColumns :
    IsLiftWeight (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
      (D.gridWeight z j (D.LastPathIndex z (j + 1))) (D.lastPathDetExp z j) := by sorry

lemma gridWeight_eq_lastPathDetExp :
    D.gridWeight z j (D.LastPathIndex z j) = D.lastPathDetExp z (j + 1) := by sorry

lemma isHCParam_lastPathColumns {j : ℕ} (hj : j ≤ D.m) :
    IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z j) (-D.gridParam z 0 j D.m) := by sorry

abbrev LastPathVector : Type := WeylIndex (D.LastPathIndex z j) (D.lastPathColumns z) → ℂ

abbrev LastPathForm : Type := AlgForm (D.LastPathIndex z j) (D.lastPathColumns z)
  (D.lastPathDetExp z j)

abbrev LastPathFiniteDatum : Type :=
  ((stdSpace D.E (D.LastPathIndex z j)).hom (stdSpace D.E (D.LastPathIndex z (j + 1)))).finitePart

def lastPathBranching : Matrix (WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false))
    (WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true)) ℤ :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose

lemma isBranchingPairing_lastPathBranching :
    IsBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.lastPathDetExp true D.m)
      (D.lastPathDetExp false D.m)
      (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m) D.lastPathBranching := by sorry

abbrev lastPathPairing : D.LastPathVector false D.m →ₗ[ℂ] D.LastPathVector true D.m →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ (D.lastPathBranching.map (↑)).mulVecLin

lemma exists_lastPathBranching_equivariant :
    ∃ N : D.Φ → ℤ,
      (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R] (f : D.Φ → S →+* R)
          (g : U (1 : Matrix (D.LastPathIndex false D.m) (D.LastPathIndex false D.m) S))
          (u : U (1 : Matrix Unit Unit S))
          (v' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → R)
          (v : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → R),
        weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m)
          (fun τ : D.Φ ↦ g.val.map (f τ)) *ᵥ
            v' ⬝ᵥ
            D.lastPathBranching.map (↑) *ᵥ weylRep (D.lastPathColumns true)
              (D.lastPathDetExp true D.m)
              (fun τ : D.Φ ↦ (U.block (D.gridDiagEquiv D.m) (g, u)).val.map (f τ)) *ᵥ v =
          (∏ τ : D.Φ, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v) ∧
      ∀ τ : D.Φ, (N τ).natAbs ≤ boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) +
        (D.lastPathDetExp true D.m τ).natAbs := by sorry

lemma norm_dotProduct_lastPathBranching_mulVec_le {M : ℕ}
    (hM : boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) ≤ M)
    (v' : D.LastPathVector false D.m) (v : D.LastPathVector true D.m) :
    ‖v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v‖ ≤
      ((M ^ M) ^ 3 : ℕ) * √(weylNormSq v') * √(weylNormSq v) := by sorry

lemma exists_integral_eq_lastPathPairing (g : GInf D.E (D.gridSigns true 0 D.m D.m)) :
    ∃ c : ℂ,
      ∀ (V : Space D.E (D.LastPathIndex false D.m) (D.gridSigns false 0 D.m D.m)) [V.IsStd]
        (η : D.LastPathForm false D.m) (φ : D.LastPathForm true D.m) (u : Gf D.E Unit)
        (K : Subgroup (Gf D.E (D.LastPathIndex false D.m))) [IsLevel K],
      ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ofAlgForm (-D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) η x *
          ofAlgForm (-D.gridParam true 0 D.m D.m) (D.gridSigns true 0 D.m D.m) φ
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (G.sum (x, 1, u)) *
              (g, 1)) ∂V.quotMeasure =
        c / stdLevelIndex K *
          classIntegral stdRatPoints K fun h : Gf D.E (D.LastPathIndex false D.m) ↦
            D.lastPathPairing (η.val h) (φ.val (U.block (D.gridDiagEquiv D.m) (h, u))) := by sorry

instance isStd_gridSpace_last {D : Data P} {z : Bool} {i : ℕ} :
    (D.gridSpace 0 z i D.m).IsStd := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "z", "i"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def lastPathToAlgForm : D.GridForm z 0 D.m ≃ₗ[ℂ] D.LastPathForm z 0 :=
  (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le)

variable {D}

lemma card_lastPathIndex_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    card (D.LastPathIndex z j) ≤ 2 * D.n D.m := by sorry

lemma natAbs_lastPathDetExp_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) (τ : D.Φ) :
    (D.lastPathDetExp z j τ).natAbs ≤ ⌈20 * D.b⌉₊ := by sorry

lemma boxes_lastPathColumns_le_natB_mul (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    boxes (D.lastPathColumns z) (card (D.LastPathIndex z j)) ≤ D.natB * D.r ^ 4 := by sorry

section Twist

variable (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ)

def lastPathLevel : Subgroup (Gf D.E (D.LastPathIndex z j)) :=
  (gridModulus ϑ).levelOfSubgroup (n := D.LastPathIndex z j) (nodeLevel ϑ (z, j, D.m))
  deriving IsLevel

theorem lastPathLevel_le_principalLevel (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ) :
    lastPathLevel ϑ z j ≤ principalLevel (D.LastPathIndex z j) D.gridLevelGen := by sorry

lemma gridChar_hasWeight_lastPathDetExp :
    (gridChar ϑ z j (D.LastPathIndex z j)).HasWeight (D.lastPathDetExp z (j + 1))
      (gridTamePart ϑ z j) := by sorry

def lastPathKernel : Kernel (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
  (D.lastPathDetExp z j)
    (D.lastPathDetExp z (j + 1)) (lastPathLevel ϑ z j) (D.LastPathFiniteDatum z j) :=
  thetaKernel (D.isLiftWeight_lastPathColumns z j) (1 * P.jetScale D.towerExp)
    (gridChar_hasWeight_lastPathDetExp ϑ z j) (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1)))
    (lastPathLevel ϑ z j)

def lastPathBlockPoint (h : Gf D.E (D.LastPathIndex false D.m)) :
    Gf D.E (D.LastPathIndex true D.m) :=
  U.block (D.gridDiagEquiv D.m) (h, (gridModulus ϑ).flipScalar ^ D.m)

abbrev FixedByOuterLevels (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∀ z : Bool, D.lastPathToAlgForm z (y z) ∈
    levelSpace (algFormRep (D.lastPathColumns z) (D.lastPathDetExp z 0)) (lastPathLevel ϑ z 0)

end Twist

variable {ϑ : D.MFoldTwist}

def lastPathEdgeDatum (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) : D.LastPathFiniteDatum z j :=
  P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j) •
    vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
      (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)

abbrev lastPathChain (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (F : D.GridForm z 0 D.m) :
    D.LastPathForm z j :=
  chain (lastPathKernel ϑ z) (lastPathEdgeDatum S z) j (D.lastPathToAlgForm z F)

def lastPathPeriod (Ψ : EdgeTuple ϑ → ℂ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : ℂ :=
  ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
    classIntegral stdRatPoints (lastPathLevel ϑ false D.m)
      fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))

end LastPathDefs

section LastPathPairingTerms

open Finset Subgroup Pointwise Exchange Rows Matrix TensorChain

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}

lemma edges_last : (TwoGridPath.last D.m).edges =
    (range D.m).image (fun j : ℕ ↦ rowEdge false j D.m) ∪
      (range D.m).image fun j : ℕ ↦ rowEdge true j D.m := by sorry

lemma edgeCharProd_last (g : NodeFamily ϑ) : edgeCharProd g (TwoGridPath.last D.m).edges =
    ∏ z : Bool, ∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m} := by sorry

lemma lastPathKernel_omega_lastPathEdgeDatum {g : NodeFamily ϑ} {z : Bool} {j : ℕ}
    {u : stdLevel D.E (D.LastPathIndex z j)} {u' : stdLevel D.E (D.LastPathIndex z (j + 1))}
    (hu : g (z, j, D.m) = (gridModulus ϑ).reductionGL u)
    (hu' : g (z, j + 1, D.m) = (gridModulus ϑ).reductionGL u') (S : EdgeTuple ϑ) :
    (lastPathKernel ϑ z j).ω (u.val, u'.val) (lastPathEdgeDatum (tupleAction g S) z j) =
      edgeCharProd g {rowEdge z j D.m} • lastPathEdgeDatum S z j := by sorry

lemma IsPathDatum.sum_lastPathPairing_omega_invariant
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j)
    (ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    (β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (fun j : ℕ ↦ (lastPathKernel ϑ false j).ω ((a false j).val, (a false (j + 1)).val)
          (lastPathEdgeDatum S false j)) D.m))
        (β' (pure (fun j : ℕ ↦ (lastPathKernel ϑ true j).ω ((a true j).val, (a true (j + 1)).val)
          (lastPathEdgeDatum S true j)) D.m)) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (lastPathEdgeDatum S false) D.m)) (β' (pure (lastPathEdgeDatum S true) D.m)) := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma lastPathPairing_lastPathChain_mem_smoothInvariants (S : EdgeTuple ϑ)
    (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    (fun h : Gf D.E (D.LastPathIndex false D.m) ↦
      D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
        ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))) ∈
      smoothInvariants stdRatPoints := by sorry

lemma IsPathDatum.sum_lastPathPairing_mul_level (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    {u : stdLevel D.E (D.LastPathIndex false D.m)}
    (hu : (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (false, D.m, D.m))
    (g : Gf D.E (D.LastPathIndex false D.m)) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val (g * u.val))
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ (g * u.val))) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) := by sorry

seal Finset.univ in

theorem exists_lastPathPeriod_mem_smul_norm_le {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (lastPathBlockPoint ϑ g) v →
      ‖σ (M * D.lastPathPairing v' v)‖ ≤ R) :
    ∃ L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m), lastPathPeriod Ψ y ∈
      (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (lastPathLevel ϑ z j))) • {a : ℂ | ‖σ (M * a)‖ ≤ R} := by sorry

end LastPathPairingTerms

section LastPathPeriods

open Space Fintype Modulus

variable {P : Parameters} (D : Data P)

theorem exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain (D : Data P) (z : Bool) {j : ℕ}
    (hj : j ≤ D.m) :
    ∃ c : ℂ, ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
      ((GridPath.row D.m j).formMap S z F).val =
        ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m)
          ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F) := by sorry

theorem isProportional_lastPathPeriod (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) :
    IsProportional (.last D.m) Ψ fun ((ϑ, y, φ) : D.PeriodTriple) ↦
      lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m := by sorry

end LastPathPeriods

end New.Data

end
