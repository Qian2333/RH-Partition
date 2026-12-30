import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.Shimura.HeckeTower.HeckeData
import Lib.Weil.CompactLift.ThetaKernelDefs
import New.Reduction.Data.Sizes
import New.UpperBound.Objects.LabelsAndIndexTypes
import New.UpperBound.Objects.LiftLawsModuloN

noncomputable section

namespace New

open Finset Pointwise TensorProduct TensorChain Kernel

variable {E : Type} {M : Type*} [Field E] [CMType E] [AddCommGroup M] [Module ℚ M]
  [Module ℂ M] {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ} {K : (j : ℕ) → Subgroup (Gf E (n j))}
  (k : ∀ j : ℕ, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)) [∀ j, IsLevel (K j)]

def chain (Φ : (j : ℕ) → S j) : ∀ j : ℕ, AlgForm (n 0) κ (e 0) →ₗ[ℂ] AlgForm (n j) κ (e j) :=
  compUpTo fun j ↦ (k j).lift (Φ j)

theorem TensorChain.lift_kernelLift_map_omega [WeilData E] (a : ∀ j : ℕ, Gf E (n j))
    (φ : AlgForm (n 0) κ (e 0)) (m : ℕ) (t : TensorChain S m) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) m
        (map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) m t) =
      algFormRep κ (e m) (a m) (lift (fun i : ℕ ↦ (k i).lift) φ m t) := by sorry

theorem TensorChain.lift_algFormRep_of_map_eq [WeilData E] {z : ∀ i : ℕ, Gf E (n i)}
    (hz : ∀ i : ℕ, (k i).ω (z i, z (i + 1)) = 1) {m j : ℕ} (hj : j < m) {t : TensorChain S m}
    (h_fix : map (fun i : ℕ ↦ if i = j then (k i).ω (1, z (i + 1)) else 1) m t = t)
    (φ : AlgForm (n 0) κ (e 0)) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (z 0) φ) m t =
      lift (fun i : ℕ ↦ (k i).lift) φ m t := by sorry

lemma chain_equivariant [WeilData E] {φ : AlgForm (n 0) κ (e 0)}
    (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0)) (a : ∀ j : ℕ, K j)
    (Φ : (j : ℕ) → S j) (j : ℕ) :
    chain k (fun i : ℕ ↦ (k i).ω (a i, (a (i + 1)).val) (Φ i)) j φ =
      algFormRep κ (e j) (a j).val (chain k Φ j φ) := by sorry

def doubleLiftChain (Φ : (j : ℕ) → S (2 * j) ⊗[ℂ] S (2 * j + 1)) :
    ∀ p : ℕ, AlgForm (n (2 * 0)) κ (e (2 * 0)) →ₗ[ℂ] AlgForm (n (2 * p)) κ (e (2 * p)) :=
  compUpTo fun i ↦ liftInPairs (fun j ↦ (k j).lift) i (Φ i)

def twoKernelAction (a : ∀ j : ℕ, Gf E (n j)) (i : ℕ) :
    S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] S (2 * i) ⊗[ℂ] S (2 * i + 1) :=
  map ((k (2 * i)).ω (a (2 * i), a (2 * i + 1)))
    ((k (2 * i + 1)).ω (a (2 * i + 1), a (2 * i + 1 + 1)))

lemma exists_linearMap_chain_eq_apply_pure (j : ℕ) (φ : AlgForm (n 0) κ (e 0)) (g : Gf E (n j)) :
    ∃ β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ, ∀ Φ : (j : ℕ) → S j,
      (chain k Φ j φ).val g = β (TensorChain.pure Φ j) := by sorry

def IsJointlyInvariant {X : Type*} (m : ℕ) (s : Finset X) (L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M)
    (Φ : X → ∀ j : ℕ, S j) : Prop :=
  ∀ a : ∀ j : ℕ, K j, (∀ j ≥ m, a j = 1) → ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
    ∑ x ∈ s, L x (β (TensorChain.pure (fun j : ℕ ↦ (k j).ω (a j, a (j + 1)) (Φ x j)) m)) =
      ∑ x ∈ s, L x (β (TensorChain.pure (Φ x) m))

def classPoints {m : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j)) (j : ℕ) :
    Gf E (n j) :=
  if h : j < m then (c ⟨j, h⟩).out else g j

omit [∀ j, IsLevel (K j)] in
lemma classPoints_of_le {m j : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j))
    (h_le : m ≤ j) : classPoints c g j = g j := by sorry

def kernelProduct (Φ : (j : ℕ) → S j) (φ : AlgForm (n 0) κ (e 0)) (g : ∀ j : ℕ, Gf E (n j))
    (m : ℕ) : WeylIndex (n m) κ → ℂ :=
  compUpTo (fun j ↦ (k j).jetMap ((k j).ω (g j, g (j + 1)) (Φ j))) m (φ.val (g 0))

omit [∀ j, IsLevel (K j)] in

lemma kernelProduct_succ (Φ : ∀ j : ℕ, S j) (φ : AlgForm (n 0) κ (e 0))
    (g : ∀ j : ℕ, Gf E (n j)) (m : ℕ) :
    kernelProduct k Φ φ g (m + 1) =
      (k m).jetMap ((k m).ω (g m, g (m + 1)) (Φ m)) (kernelProduct k Φ φ g m) := by sorry

omit [Module ℚ M] [Module ℂ M] in

lemma sum_classPoints_succ (m : ℕ) (F : (∀ j : ℕ, Gf E (n j)) → M) (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ c : ∀ j : Fin (m + 1), StdClasses (K j), F (classPoints c g) =
      ∑ r : StdClasses (K m), ∑ c : ∀ j : Fin m, StdClasses (K j),
        F (classPoints c (Function.update g m r.out)) := by sorry

theorem IsJointlyInvariant.sum_chain_eq_sum_kernelProduct [WeilData E]
    {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val (g m)) =
      ∑ c : ∀ j : Fin m, StdClasses (K j), ∑ x ∈ s,
        L x (kernelProduct k (Φ x) φ (classPoints c g) m) := by sorry

omit [∀ j, IsLevel (K j)] in

lemma kernelProduct_induction (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v))
    {φ : AlgForm (n 0) κ (e 0)} (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g))
    (g : ∀ j : ℕ, Gf E (n j)) :
    P m (g m) (kernelProduct k Φ φ g m) := by sorry

omit [∀ j, IsLevel (K j)] in

lemma apply_kernelProduct_le_prod_mul (size : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → ℝ)
    {r : ℕ → ℝ} (hr : ∀ j : ℕ, 0 ≤ r j) {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      size (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v) ≤ r j * size j g v)
    {φ : AlgForm (n 0) κ (e 0)} {B : ℝ} (h_base : ∀ g : Gf E (n 0), size 0 g (φ.val g) ≤ B)
    (g : ∀ j : ℕ, Gf E (n j)) :
    size m (g m) (kernelProduct k Φ φ g m) ≤ (∏ j ∈ range m, r j) * B := by sorry

lemma IsJointlyInvariant.sum_chain_mem_nsmul [WeilData E] {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    (h_step : ∀ x ∈ s, ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1)))
      (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ x j)) v))
    (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g)) {p : Gf E (n m)} {A : Set M}
    (hA : ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
      let v (x : X) : WeylIndex (n m) κ → ℂ := β (pure (Φ x) m)
      (∀ x ∈ s, P m p (v x)) → ∑ x ∈ s, L x (v x) ∈ A) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val p) ∈
      (∏ j ∈ range m, Nat.card (StdClasses (K j))) • A := by sorry

end New

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

lemma nonempty_infinitePlace_equiv_chosenPlace (i : Fin 2) : Nonempty (D.Φ ≃ D.ChosenPlace i) := by sorry

def chosenEquiv : D.Φ ≃ D.ChosenPlace i := (nonempty_infinitePlace_equiv_chosenPlace i).some

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f := by sorry

lemma v_N_eq_exp_neg_one (hN_mem : ↑D.N ∈ w.asIdeal) :
    Valued.v (D.N : LocField w) = WithZero.exp (-1) := by sorry

lemma piN_mul_star_eq_N_mul_one : D.piN * star D.piN = D.N * (1 : ℕ) := by sorry

lemma intValuation_piN (hπ_mem : D.piN ∈ w.asIdeal) : w.intValuation D.piN = WithZero.exp (-1) := by sorry

lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) := by sorry

def chosenGroupOrder : ℕ :=
  Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin (D.r * D.t)) (ResField (D.chosenPlace x)))
  deriving NeZero

lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  (D.chosenPlace x).q = D.M ^ D.f := by sorry

lemma card_GL_resField_eq_card_GL_zmod (w : D.ChosenPlace i) (l : ℕ) :
    Nat.card (GL (Fin l) (ResField w.val)) = Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) := by sorry

variable (D) in

lemma card_pi_GL_chosenPlace (l : ℕ) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x))) =
      ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f := by sorry

abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) D.chosenPlace ⊥

variable {K : Subgroup (Gf D.E n)}

lemma isChosen_star_iff {i : Fin 2} {w : FinPlace D.E} (hw : ↑(D.levelPrime i) ∈ w.asIdeal) :
    D.IsChosen (star w) ↔ ¬D.IsChosen w := by sorry

lemma card_GL_dvd_chosenGroupOrder (hn : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x))) ∣
      D.chosenGroupOrder := by sorry

instance isConjApart_chosenPlace : IsConjApart D.chosenPlace := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma range_chosenPlace : Set.range D.chosenPlace = {w : FinPlace D.E | D.IsChosen w} := by sorry

lemma principalLevel_le_chosenLevel {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    principalLevel n a ≤ D.chosenLevel := by sorry

theorem classAut_eq_bot_of_le_levelOf_chosenPlace (i : Fin 2)
    (hK : K ≤ levelOf (n := n) (fun w : D.ChosenPlace i ↦ w.1) ⊥)
    (hn : Fintype.card n ≤ 4 * D.n D.m) (g : Gf D.E n) : classAut stdRatPoints K g = ⊥ := by sorry

lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel)
    (hn : Fintype.card n ≤ 2 * D.n D.m) : ∀ g : Gf D.E n, classAut stdRatPoints K g = ⊥ := by sorry

lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by sorry

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) := by sorry

lemma chiMLocal_zpow_ne_one_iff_isChosen (n : ℤ) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ 8 * D.m)
    (w : FinPlace D.E) : (D.chiMLocal ^ n) w ≠ 1 ↔ D.IsChosen w := by sorry

instance : D.HasLogUpper (P.q₂ D.towerExp) (D.logB / 9) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (D) in

lemma log_chosenGroupOrder_le : log D.chosenGroupOrder ≤ D.x ^ 32 := by sorry

instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Data

end
