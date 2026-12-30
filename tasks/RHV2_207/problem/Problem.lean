import Lib.Adelic.Unitary.ComponentsAndBlockSums

noncomputable section

lemma New.exists_congruenceGL_subset {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n]
    [DecidableEq n] {s : Set (GL n (𝔸f E))} (hs : s ∈ nhds 1) :
    ∃ M : ℕ, M ≠ 0 ∧
      ∀ g : GL n (𝔸f E), g ∈ congruenceGL (Ô E ∙ (M : 𝔸f E)) (id : n → n) → g ∈ s := by sorry

namespace New

section Levels

open Function Matrix NumberField IsLocalRing Subgroup stdLevel Gf Ideal Valued algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {w : FinPlace E} {a b : 𝓞 E}

lemma GL_map_surjective (f : R →+* S) [IsLocalHom f] (hf : Surjective f) :
    Surjective (GeneralLinearGroup.map (n := n) f) := by sorry

def reduceGL : intGL n (Valued.v (R := LocField w)).integer →* GL n (ResField w) :=
  intGL.map (n := n) (O := v.integer) (S := ResField w) (residue (LocInt w))

lemma reduceGL_surjective : Surjective (reduceGL (n := n) (w := w)) := by sorry

lemma isUnit_algebraMap_finAdele (ha_ne : a ≠ 0) : IsUnit (a : 𝔸f E) := by sorry

lemma mem_span_iff_valuation_le {y : 𝔸f E} :
    y ∈ Ô E ∙ (a : 𝔸f E) ↔ y ∈ Ô E ∧ ∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      a ∈ u.asIdeal → v (y u) ≤ u.intValuation a := by sorry

variable [IsCMField E] (n a) {f : Ô E →+* S}

@[simp]
lemma stdLevel.map_apply (g : stdLevel E n) (i j : n) :
    map n f g i j = f ⟨g.val.val.val i j, mem_stdLevel.mp g.2 i j⟩ := by sorry

lemma stdLevel.map_eq_one {g : stdLevel E n} :
    map n f g = 1 ↔ ∀ i j : n,
      f (⟨(g.val.val : Matrix n n (𝔸f E)) i j, mem_stdLevel.mp g.2 i j⟩ -
        ⟨(1 : Matrix n n (𝔸f E)) i j, mem_stdLevel.mp (one_mem (stdLevel E n)) i j⟩) = 0 := by sorry

def principalLevel : Subgroup (Gf E n) :=
  Subgroup.copy ((congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a) id).subgroupOf (U 1))
    {g ∈ stdLevel E n | ∀ i j : n, ∃ y ∈ Ô E,
      ((g.val : Matrix n n (𝔸f E)) - 1) i j = algebraMap (𝓞 E) (𝔸f E) a * y}
    (by aesop (add simp congruenceGL))

variable {n a}

lemma mem_principalLevel {g : Gf E n} :
    g ∈ principalLevel n a ↔ g ∈ stdLevel E n ∧ ∀ i j : n, ∃ y ∈ Ô E,
      ((g.val : Matrix n n (𝔸f E)) - 1) i j = algebraMap (𝓞 E) (𝔸f E) a * y := by sorry

lemma map_eq_one_of_mem_principalLevel {k : Gf E n} (hk : k ∈ principalLevel n a) (ha : f a = 0) :
    stdLevel.map n f ⟨k, hk.1⟩ = 1 := by sorry

omit [IsCMField E] in

lemma Variety.isOpen_congruenceGL_span (ha_ne : a ≠ 0) :
    (congruenceGL (Ô E ∙ (a : 𝔸f E)) (id : n → n)).IsOpen := by sorry

lemma isOpen_principalLevel (ha_ne : a ≠ 0) : (principalLevel n a).IsOpen := by sorry

lemma principalLevel_le_stdLevel : principalLevel n a ≤ stdLevel E n := by sorry

instance [Fact (a ≠ 0)] : IsLevel (principalLevel n a) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "E", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.7", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.19", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.22", "a", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.37", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.3207398865._hygCtx._hyg.46"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma principalLevel_le_of_dvd (hab : a ∣ b) : principalLevel n b ≤ principalLevel n a := by sorry

lemma exists_principalLevel_subset {s : Set (Gf E n)} (hs : s ∈ nhds 1) :
    ∃ M : ℕ, M ≠ 0 ∧ (principalLevel n (M : 𝓞 E) : Set (Gf E n)) ⊆ s := by sorry

instance : NonarchimedeanGroup (Gf E n) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "E", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.1152533652._hygCtx._hyg.7", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.1152533652._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.1152533652._hygCtx._hyg.19", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.1152533652._hygCtx._hyg.22", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.1152533652._hygCtx._hyg.37"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma stdLevel.reduceAt_eq_of_atPlace {k : stdLevel E n} {t : GL n (LocInt w)}
    (h_atPlace : k.val.atPlace w = GeneralLinearGroup.map (LocInt w).subtype t) :
    reduceAt w k = GeneralLinearGroup.map (residue (LocInt w)) t := by sorry

lemma stdLevel.reduceAt_eq_one_of_atPlace {k : stdLevel E n} (h_atPlace : k.val.atPlace w = 1) :
    reduceAt w k = 1 := by sorry

end Levels

section LevelsAtPlaces

open Function NumberField IsLocalRing Subgroup stdLevel Gf Ideal algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] {a : 𝓞 E}
  [IsCMField E]
variable {w : ι → FinPlace E} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))}

class IsConjApart (w : ι → FinPlace E) : Prop where

  injective : w.Injective

  star_ne (i j : ι) : star (w i) ≠ w j

def stdLevel.reduceFamily (w : ι → FinPlace E) : stdLevel E n →* ∀ i : ι, GL n (ResField (w i)) :=
  MonoidHom.pi fun i ↦ reduceAt (w i)

def levelOf (w : ι → FinPlace E) (H : Subgroup (∀ i : ι, GL n (ResField (w i)))) :
    Subgroup (Gf E n) :=
  (H.comap (reduceFamily w)).map (stdLevel E n).subtype

lemma levelOf_le_stdLevel : levelOf w H ≤ stdLevel E n := by sorry

lemma mem_levelOf {g : Gf E n} :
    g ∈ levelOf w H ↔ ∃ h : g ∈ stdLevel E n, reduceFamily w ⟨g, h⟩ ∈ H := by sorry

def levelOf.reduction (w : ι → FinPlace E) (H : Subgroup (∀ i : ι, GL n (ResField (w i)))) :
    levelOf w H →* H :=
  ((reduceFamily w).comp (inclusion levelOf_le_stdLevel)).codRestrict H fun g ↦
    (mem_levelOf.1 g.2).2

lemma inf_trivialOn_le_levelOf : stdLevel E n ⊓ trivialOn n (Set.range w) ≤ levelOf w H := by sorry

lemma principalLevel_le_levelOf (ha_mem : ∀ i : ι, a ∈ (w i).asIdeal) :
    principalLevel n a ≤ levelOf w H := by sorry

lemma isOpen_levelOf [Finite ι] : (levelOf w H).IsOpen := by sorry

instance instIsLevelLevelOf [Finite ι] : IsLevel (levelOf w H) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "ι", "E", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.7", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.10", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.13", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.16", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.24", "w", "H", "inst._@.Lib.Adelic.Unitary.CongruenceLevels.2660797199._hygCtx._hyg.51"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
lemma relIndex_ne_zero_of_isLevel (K : Subgroup (Gf E n)) [IsLevel K] :
    K.relIndex (stdLevel E n) ≠ 0 := by sorry

lemma reduceFamily_ofSplitPlace [Finite ι] [IsConjApart w] [DecidableEq ι] (i : ι)
    (k : localIntGL n (w i)) :
    reduceFamily w ⟨ofSplitPlace (IsConjApart.star_ne (w := w) i i) k, by simp⟩ =
      Pi.mulSingle i (reduceGL k) := by sorry

lemma exists_reduceFamily_eq [Finite ι] [IsConjApart w] (s : ∀ i : ι, GL n (ResField (w i))) :
    ∃ k : stdLevel E n, k.val ∈ supportedOn n (Set.range w) ∧ reduceFamily w k = s := by sorry

lemma relIndex_levelOf [Finite ι] [h : IsConjApart w] :
    (levelOf w H).relIndex (stdLevel E n) = H.index := by sorry

end LevelsAtPlaces

section CongruenceLevel

open Nat Circle NumberField Ideal Quotient RingOfIntegers Subgroup stdLevel algebraMap

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  {a b : 𝓞 E} {ι : Type*} [Fintype ι] {w : ι → FinPlace E}

lemma char_eventually_eq_one {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    (χ : G →* Circle) (hχ : Continuous χ) : ∀ᶠ k : G in nhds 1, χ k = 1 := by sorry

lemma card_GL_le (R : Type*) [CommRing R] [Finite R] :
    Nat.card (GL n R) ≤ Nat.card R ^ Fintype.card n ^ 2 := by sorry

lemma dvd_iff_reduceAt_eq_zero
    (h_val : ∀ {v : FinPlace E}, a ∈ v.asIdeal → v.intValuation a = WithZero.exp (-1)) (y : Ô E) :
    (a : Ô E) ∣ y ↔ ∀ w : FinPlace E, a ∈ w.asIdeal → reduceAt w y = 0 := by sorry

lemma mem_prod_finPlace_iff (hw : w.Injective) {x : 𝓞 E} :
    x ∈ ∏ i : ι, (w i).asIdeal ↔ ∀ i : ι, x ∈ (w i).asIdeal := by sorry

lemma dvd_iff_Ô (ha_ne : a ≠ 0) : (a : Ô E) ∣ b ↔ a ∣ b := by sorry

lemma bijective_quot_Ô (ha_ne : a ≠ 0) {I : Ideal (Ô E)} {J : Ideal (𝓞 E)}
    (hJ : Ideal.comap (algebraMap (𝓞 E) (Ô E)) I = J) (ha : a ∈ J) :
    Function.Bijective (quotientMap I (algebraMap (𝓞 E) (Ô E)) hJ.ge) := by sorry

lemma map_under_Ô (ha_ne : a ≠ 0) {I : Ideal (Ô E)} (hI : algebraMap (𝓞 E) (Ô E) a ∈ I) :
    (under (𝓞 E) I).map (algebraMap (𝓞 E) (Ô E)) = I := by sorry

lemma card_Ô_quot_span (ha_ne : a ≠ 0) :
    Nat.card (Ô E ⧸ span {(a : Ô E)}) = absNorm (span {a}) := by sorry

lemma principalLevel_subgroupOf_stdLevel_eq_ker [IsCMField E] :
    (principalLevel n a).subgroupOf (stdLevel E n) =
      (stdLevel.map n (Ideal.Quotient.mk (span {algebraMap (𝓞 E) (Ô E) a}))).ker := by sorry

lemma relIndex_principalLevel_le (ha_ne : a ≠ 0) [IsCMField E] :
    (principalLevel n a).relIndex (stdLevel E n) ≤ absNorm (span {a}) ^ Fintype.card n ^ 2 := by sorry

end CongruenceLevel

section FiniteGroupAction

variable {n ι A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  [NumberField.IsCMField E] {w : ι → FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (Gf E n) W} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))} {χ : H →* A}

lemma levelSpace_levelOf_apply {v : W}
    (hv : v ∈ levelSpace π (levelOf w H) (χ.comp (levelOf.reduction w H))) (k : stdLevel E n)
    (x : H) (hk : stdLevel.reduceFamily w k = x.val) :
    π k v = χ x • v := by sorry

variable [Finite ι] [IsConjApart w] (s : ∀ i : ι, GL n (ResField (w i)))

@[local grind]
noncomputable def liftResidue : stdLevel E n := (exists_reduceFamily_eq s).choose

lemma liftResidue_mem_supportedOn : (liftResidue s).val ∈ Gf.supportedOn n (Set.range w) := by sorry

@[local simp]
lemma reduceFamily_liftResidue : stdLevel.reduceFamily w (liftResidue s) = s := by sorry

lemma apply_liftResidue_eq (v : levelSpace π (levelOf w H) (χ.comp (levelOf.reduction w H)))
    (k : stdLevel E n) {s : ∀ i : ι, GL n (ResField (w i))} (hk : stdLevel.reduceFamily w k = s) :
    π (liftResidue s).val v = π k v := by sorry

lemma map_liftResidue_mem_levelSpace {s : ∀ i : ι, GL n (ResField (w i))}
    (h_norm : ∀ x : H, ∃ hx : s⁻¹ * x * s ∈ H, χ ⟨s⁻¹ * x * s, hx⟩ = χ x) {v : W}
    (hv : v ∈ levelSpace π (levelOf w H) (χ.comp (levelOf.reduction w H))) :
    π (liftResidue s).val v ∈ levelSpace π (levelOf w H) (χ.comp (levelOf.reduction w H)) := by sorry

variable (π χ) in

noncomputable def levelRep {S : Type*} [Group S] (φ : S →* (i : ι) → GL n (ResField (w i)))
    (h : ∀ (s : S) (x : H), ∃ hx : (φ s)⁻¹ * x * φ s ∈ H, χ ⟨(φ s)⁻¹ * x * φ s, hx⟩ = χ x) :
    Representation A S (levelSpace π (levelOf w H) (χ.comp (levelOf.reduction w H))) where
  toFun s :=
    (π (liftResidue (φ s))).restrict fun _ hv ↦ map_liftResidue_mem_levelSpace (h s) hv
  map_one' := by
    ext
    simp [apply_liftResidue_eq _ 1]
  map_mul' s t := by

    ext v
    change π (liftResidue (φ (s * t))).val v.1 =
      π (liftResidue (φ s)).val (π (liftResidue (φ t)).val v.1)
    simp [apply_liftResidue_eq v (liftResidue (φ s) * liftResidue (φ t))]

end FiniteGroupAction

end New

end
