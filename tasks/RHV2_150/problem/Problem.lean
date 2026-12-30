import Lib.Cohomology.ProperBaseChange.LineCharts

section SubringSplitting

namespace New.Variety

open CategoryTheory CommRingCat Subring Ideal.Quotient IsLocalization Away PrimeSpectrum Fact
  LocallyConstant IsLocalRing Ideal LocalSubring

variable {ℓ : ℕ} {K : Type} [ThePrime ℓ] [Field K] {S T U : Subring K}
  [h : Fact (S ≤ T)] {D : CommRingCat} (J : Ideal D) (γ : D →+* K)

def absIntegrallyClosedSubrings : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsIntegrallyClosed B}

lemma absIntegrallyClosedSubrings.range_le {γ : D →+* K} (B : absIntegrallyClosedSubrings γ) :
  γ.range ≤ B.val := by sorry

lemma absIntegrallyClosedSubrings.isAbsIntegrallyClosed {γ : D →+* K}
    (B : absIntegrallyClosedSubrings γ) : IsAbsIntegrallyClosed B.val := by sorry

def absIntegrallyClosedSubrings.toRingHom {γ : D →+* K} (B : absIntegrallyClosedSubrings γ) :
    D →+* B.val :=
  γ.codRestrict B.val fun d ↦ B.prop.1 ⟨d, rfl⟩

abbrev absIntegrallyClosedSubrings.extendedIdeal (B : absIntegrallyClosedSubrings γ) :
    Ideal B.val :=
  J.map (γ.codRestrict B.val fun d ↦ B.prop.1 ⟨d, rfl⟩)

lemma absIntegrallyClosedSubrings.extendedIdeal_eq_map_toRingHom
    (B : absIntegrallyClosedSubrings γ) : extendedIdeal J γ B = J.map (toRingHom B) := by sorry

def absIntegrallyClosedSubrings.quotientFunctor : absIntegrallyClosedSubrings γ ⥤ CommRingCat where
  obj B := of (B.val ⧸ extendedIdeal J γ B)
  map {B B'} l :=
    ofHom (quotientMap (extendedIdeal J γ B') (inclusion l.le) (map_le_of_le_comap le_comap_map))

lemma absIntegrallyClosedSubrings.quotientFunctor_map_mk {B B' : absIntegrallyClosedSubrings γ}
    (l : B ⟶ B') (x : B.val) :
    ((quotientFunctor J γ).map l).hom (Ideal.Quotient.mk (extendedIdeal J γ B) x) =
      Ideal.Quotient.mk (extendedIdeal J γ B') (inclusion l.le x) := by sorry

lemma absIntegrallyClosedSubrings.map_extendedIdeal {B B' : absIntegrallyClosedSubrings γ}
    (h_le : B ≤ B') : (extendedIdeal J γ B).map (inclusion h_le) = extendedIdeal J γ B' := by sorry

lemma absIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd [PreValuationRing D]
    (B : absIntegrallyClosedSubrings γ) {E : Type} [CommRing E] (ψ : B.val →+* E) (x : E)
    (hx : x ∈ (extendedIdeal J γ B).map ψ) : ∃ i ∈ extendedIdeal J γ B, ψ i ∣ x := by sorry

lemma absIntegrallyClosedSubrings.isUnit_natCast_of_isUnit {γ : D →+* K} {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : D)) (B : absIntegrallyClosedSubrings γ) : IsUnit (ℓ : B.val) := by sorry

instance : Algebra S T := (inclusion h.out).toAlgebra

instance [Fact (T ≤ U)] [Fact (S ≤ U)] : IsScalarTower S T U := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.Cohomology.ProperBaseChange.SubringSplitting.3962102026._hygCtx._hyg.9", "S", "T", "U", "h", "inst._@.Lib.Cohomology.ProperBaseChange.SubringSplitting.3962102026._hygCtx._hyg.34", "inst._@.Lib.Cohomology.ProperBaseChange.SubringSplitting.3962102026._hygCtx._hyg.43"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [IsAlgClosed K] in

local instance [a : IsAbsIntegrallyClosed S] : IsIntegrallyClosedIn S K := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["K", "inst._@.Lib.Cohomology.ProperBaseChange.SubringSplitting.466694109._hygCtx._hyg.9", "S", "inst._@.Lib.Cohomology.ProperBaseChange.SubringSplitting.466694109._hygCtx._hyg.34", "a"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma IsAbsIntegrallyClosed.isLocalization_away {S T : Subring K} [h : Fact (S ≤ T)]
    (hS : IsAbsIntegrallyClosed S) (x : S) {y : K} (hy : y ∈ T) (h_inv : (x : K) * y = 1)
    (h_min : ∀ {U : Subring K}, IsAbsIntegrallyClosed U → S ≤ U → y ∈ U → T ≤ U) :
    IsLocalization.Away x T := by sorry

lemma _root_.Subring.isUnit_of_inv_mem {F : Type*} [Field F] {S : Subring F} (a : S)
    (ha : (a : F) ≠ 0) (h_mem : (a : F)⁻¹ ∈ S) : IsUnit a := by sorry

lemma _root_.Subring.exists_notMem_and_inv_notMem_of_not_isUnit {F : Type*} [Field F]
    {S : Subring F} (b : S) (hb : ¬IsUnit b) (h_one_sub : ¬IsUnit (1 - b)) :
    ∃ t : F, t ∉ S ∧ t⁻¹ ∉ S ∧ b * (1 - t) = 1 := by sorry

lemma IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem [IsAlgClosed K]
    (hS : IsAbsIntegrallyClosed S) (I : Ideal S) (h_not_val : ¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧
      ((∃ b : S, b * (1 - t) = 1 ∧ IsLineChartCase I b) ∨ IsAbsIntegrallyClosedLocal S) := by sorry

def integralClosureAdjoin (S : Subring K) (s : K) : Subring K :=
  (integralClosure ↥(S ⊔ closure {s}) K).toSubring

lemma integralClosureAdjoin_le_iff {s : K} [IsIntegrallyClosedIn U K] :
    integralClosureAdjoin S s ≤ U ↔ S ≤ U ∧ s ∈ U := by sorry

lemma isAbsIntegrallyClosed_integralClosureAdjoin [IsAlgClosed K] (S : Subring K) (s : K) :
    IsAbsIntegrallyClosed (integralClosureAdjoin S s) := by sorry

lemma le_integralClosureAdjoin [IsAlgClosed K]
    (S : Subring K) (s : K) : S ≤ integralClosureAdjoin S s := by sorry

lemma mem_integralClosureAdjoin [IsAlgClosed K]
    (S : Subring K) (s : K) : s ∈ integralClosureAdjoin S s := by sorry

lemma IsAbsIntegrallyClosed.isLocalization_away_integralClosureAdjoin [IsAlgClosed K]
    {S : Subring K}
    (hS : IsAbsIntegrallyClosed S) {t : K} [h : Fact (S ≤ integralClosureAdjoin S t)] (b : S)
    (hb : b * (1 - t) = 1) : IsLocalization.Away b (integralClosureAdjoin S t) := by sorry

lemma isIntegral_adjoin_pair_of_le_sup {S T : Subring K} [h : Fact (S ≤ T)] (s t : T)
    (hT : T ≤ integralClosureAdjoin S s ⊔ integralClosureAdjoin S t) (x : T) :
    IsIntegral (Algebra.adjoin S {s, t}) x := by sorry

lemma mem_range_algebraMap_prod_of_inf_eq {S S₁ S₂ T : Subring K} [Fact (S ≤ S₁)] [Fact (S ≤ S₂)]
    [Fact (S₁ ≤ T)] [Fact (S₂ ≤ T)] (h_inf : S₁ ⊓ S₂ = S) (x : S₁) (y : S₂)
    (hxy : algebraMap S₁ T x = algebraMap S₂ T y) :
    (x, y) ∈ Set.range (algebraMap S (S₁ × S₂)) := by sorry

lemma exists_locallyConstant_of_fibers {X X₁ X₂ Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {f₁ : X₁ → X} {f₂ : X₂ → X}
    (h_cover : ∀ p : X, p ∈ Set.range f₁ ∨ p ∈ Set.range f₂)
    (x : LocallyConstant X₁ Z) (y : LocallyConstant X₂ Z)
    (h_fiber : ∀ c : Z, ∃ W : Set X, IsOpen W ∧ x ⁻¹' {c} = f₁ ⁻¹' W ∧ y ⁻¹' {c} = f₂ ⁻¹' W) :
    ∃ f : LocallyConstant X Z, (∀ p : X₁, f (f₁ p) = x p) ∧ ∀ p : X₂, f (f₂ p) = y p := by sorry

structure IsMayerVietorisExact {P : Type*} [Preorder P] (F : P ⥤ Ab) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where

  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0

  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y

  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

lemma absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap
    (B : absIntegrallyClosedSubrings γ) (p : PrimeSpectrum ((quotientFunctor J γ).obj B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : absIntegrallyClosedSubrings γ) (l : B ≤ B'), B'.val ≤ V.toSubring →
        p ∈ Set.range (PrimeSpectrum.comap ((quotientFunctor J γ).map l.hom).hom) := by sorry

section Splitting

variable {γ} {B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ}

structure absIntegrallyClosedSubrings.IsSplitting (B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ) :
    Prop where

  lt_left : B < B₁

  lt_right : B < B₂

  eq_sup : B₃.val = B₁.val ⊔ B₂.val

  le_or_le (V : ValuationSubring K) (hV : B.val ≤ V.toSubring) :
    B₁.val ≤ V.toSubring ∨ B₂.val ≤ V.toSubring

lemma absIntegrallyClosedSubrings.IsSplitting.left_le (h_split : IsSplitting B B₁ B₂ B₃) :
    B₁ ≤ B₃ := by sorry

lemma absIntegrallyClosedSubrings.IsSplitting.right_le (h_split : IsSplitting B B₁ B₂ B₃) :
    B₂ ≤ B₃ := by sorry

lemma absIntegrallyClosedSubrings.IsSplitting.inf_eq [IsAlgClosed K]
    (h_split : IsSplitting B B₁ B₂ B₃) :
    B₁.val ⊓ B₂.val = B.val := by sorry

lemma absIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or (h_split : IsSplitting B B₁ B₂ B₃)
    (p : PrimeSpectrum ((quotientFunctor J γ).obj B)) :
    p ∈ Set.range (PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_left.le.hom).hom) ∨
      p ∈ Set.range
        (PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_right.le.hom).hom) := by sorry

lemma absIntegrallyClosedSubrings.isSplitting_of_integralClosureAdjoin [IsAlgClosed K]
    {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) (hB₁ : B₁.val = integralClosureAdjoin B.val t)
    (hB₂ : B₂.val = integralClosureAdjoin B.val t⁻¹) (hB₃ : B₃.val = B₁.val ⊔ B₂.val) :
    IsSplitting B B₁ B₂ B₃ := by sorry

lemma absIntegrallyClosedSubrings.IsSplitting.eq_zero_of_map_eq_zero
    (h_split : IsSplitting B B₁ B₂ B₃) (f : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B)
    (hf₁ : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_left.le.hom f = 0)
    (hf₂ : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_right.le.hom f = 0) :
    f = 0 := by sorry

lemma absIntegrallyClosedSubrings.IsSplitting.exists_map_eq_and_map_eq
    (h_split : IsSplitting B B₁ B₂ B₃)
    (h_clopen : ∀ (X₁ : Set (PrimeSpectrum ((quotientFunctor J γ).obj B₁)))
      (X₂ : Set (PrimeSpectrum ((quotientFunctor J γ).obj B₂))), IsClopen X₁ → IsClopen X₂ →
      PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.left_le.hom).hom ⁻¹' X₁ =
        PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.right_le.hom).hom ⁻¹' X₂ →
      ∃ W : Set (PrimeSpectrum ((quotientFunctor J γ).obj B)), IsOpen W ∧
        X₁ = PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_left.le.hom).hom ⁻¹' W ∧
        X₂ = PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_right.le.hom).hom ⁻¹' W)
    (x : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B₁)
    (y : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B₂)
    (hxy : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.left_le.hom x =
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.right_le.hom y) :
    ∃ f : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B,
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_left.le.hom f = x ∧
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_right.le.hom f = y := by sorry

end Splitting

lemma absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K]
    [PreValuationRing D] (hℓ : IsUnit (ℓ : D)) (B : absIntegrallyClosedSubrings γ)
    (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : absIntegrallyClosedSubrings γ) (h_split : IsSplitting B B₁ B₂ B₃),
      IsMayerVietorisExact (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩)
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by sorry

end New.Variety

end SubringSplitting
