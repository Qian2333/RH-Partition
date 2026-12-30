import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.Deformation.TangentCount

noncomputable section

namespace New.Variety

section DrinfeldLifting

open CategoryTheory AlgebraicGeometry CommRingCat Over Spec Ideal.Quotient Scheme DualNumber
  NumberField ThetaObject Obj IsGroupBaseChange

variable {E k : Type} [Field E] [CMBase E] {D : PEL E} [Field k]
  {Z : Scheme} {σ : Z ⟶ Spec (of (𝓞 E))} {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y (Spec (of k))}
  {x x' : ThetaObject Y (Spec (of (TrivSqZeroExt k k)))}
  (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
  (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x')

@[local simp]
def AgreeModEps (T : Over (Spec (of (TrivSqZeroExt k k)))) (y : T ⟶ x.groupScheme)
    (y' : T ⟶ x'.groupScheme) : Prop :=
  ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (of k))
      (t : Over.map (sqZeroReduction k k) (Over.mk b) ⟶ T),
    x.isGroupBaseChange.pointEquiv (t ≫ y) =
      homMk (𝟙 (Spec B)) ≫ x'.isGroupBaseChange.pointEquiv (t ≫ y')

structure IsReductionModEps {C B : CommRingCat} (s : Spec C ⟶ Spec (of (TrivSqZeroExt k k)))
    (ψ : C ⟶ B) (b : Spec B ⟶ Spec (of k)) : Prop where

  comp_eq : Spec.map ψ ≫ s = b ≫ sqZeroReduction k k

  isSqZeroExt : IsSqZeroExt ψ

  eq_zero_iff_dvd : ∀ a : C, ψ a = 0 ↔ preimage s ε ∣ a

  exists_factor : ∀ {B' : CommRingCat} {t : Spec B' ⟶ Spec C} {b' : Spec B' ⟶ Spec (of k)},
    t ≫ s = b' ≫ sqZeroReduction k k → ∃ l : Spec B' ⟶ Spec B, l ≫ Spec.map ψ = t

lemma exists_isReductionModEps {C : CommRingCat} (s : Spec C ⟶ Spec (of (TrivSqZeroExt k k))) :
    ∃ (B : CommRingCat) (ψ : C ⟶ B) (b : Spec B ⟶ Spec (of k)), IsReductionModEps s ψ b := by sorry

lemma AgreeModEps.ringChar_smul_and_smul_eq_zero (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
    {T : Over (Spec (of (TrivSqZeroExt k k)))}
    {y : T ⟶ x.groupScheme} (h_agree : AgreeModEps hq hq T y 0) :
    ringChar k • y = 0 ∧
    ∀ {ψ : k →+* TrivSqZeroExt k k},
      x.baseHom = RingHom.comp ψ x₀.baseHom →
      ∀ ⦃b : ℤ⦄ ⦃c : 𝓞 E⦄, x₀.baseHom (D.β - b) = 0 → x₀.baseHom c = 0 →
        ((Star.star D.β - b) * c) • y = 0 := by sorry

lemma drinfeld_lift (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
    (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x') {c : 𝓞 E}
    (hc : ∀ (T : Over (Spec (of (TrivSqZeroExt k k)))) (y : T ⟶ x'.groupScheme),
      AgreeModEps hq' hq' T y 0 → c • y = 0) :
    ∃ F : x.groupScheme ⟶ x'.groupScheme,
      IsAdditive F ∧
      hq.schemeMap ≫ F = c • hq'.schemeMap ∧
      ∀ (T : Over (Spec (of (TrivSqZeroExt k k)))) (y' : T ⟶ x'.groupScheme)
        (y : T ⟶ x.groupScheme),
        AgreeModEps hq' hq T y' y → y ≫ F = c • y' := by sorry

end DrinfeldLifting

section LiftedIsogenies

open CategoryTheory Over AlgebraicGeometry NumberField Category ThetaObject Obj Spec DualNumber
  IsGroupBaseChange Algebra MorphismProperty IsArtinianRing IsClosedImmersion

variable {E k : Type} [Field E] [CMBase E]
  {D : PEL E} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {Y : ThetaFamily D Z σ}
  {x₀ : ThetaObject Y (Spec (CommRingCat.of k))}
  {x x' : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x}
  {hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x'}
  (f : x.groupScheme ⟶ x'.groupScheme) [IsAdditive f] {a : 𝓞 E}
  (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

instance : Module.Finite k k[ε] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.Shimura.Deformation.TangentBound.4063790864._hygCtx._hyg.12"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

include hf

lemma isLinear_and_pairing_eq_of_reduction :
    IsLinear f ∧
    (∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme),
      y ≫ f = 0 → AgreeModEps hq hq T (a • y) 0) ∧
    ∀ {s : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ Spec (CommRingCat.of k)},
      x.IsPullbackAlong s x₀ →
      ∀ ⦃T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))⦄ (y z : T ⟶ x.groupScheme),
      x'.lineBundle.picClass.pairing (y ≫ f) (z ≫ f) =
        x.lineBundle.picClass.pairing (y ≫ (a • 𝟙 x.groupScheme)) (z ≫ (a • 𝟙 x.groupScheme)) := by sorry

lemma exists_isAdditive_schemeMap_comp_eq_smul (ha : a ≠ 0)
    {x₁ : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    (hq₁ : IsPullbackAlong (sqZeroReduction k k) x₀ x₁) (F : x.groupScheme ⟶ x₁.groupScheme)
    [IsAdditive F] (c : 𝓞 E) (hF : hq.schemeMap ≫ F = (c * a) • hq₁.schemeMap)
    (h_ker :
      ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k[ε] S] [Module.Finite k[ε] S]
          [IsNoetherianRing S] (y : specOver (TrivSqZeroExt k k) S ⟶ x.groupScheme),
        y ≫ f = 0 → a • a • y = 0 →
        y ≫ F = 0) :
    ∃ μ : x'.groupScheme ⟶ x₁.groupScheme,
      IsAdditive μ ∧ hq'.schemeMap ≫ μ = c • hq₁.schemeMap := by sorry

end LiftedIsogenies

end New.Variety

namespace New.Variety.TangentBound

open CategoryTheory AlgebraicGeometry TrivSqZeroExt ThetaObject Obj IsGroupBaseChange CommRingCat
  DualNumber Module Dual Spec Over OverMorphism RingHom Algebra

variable {E k M : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z : Scheme}
  {σ : Z ⟶ Spec (of (NumberField.RingOfIntegers E))} [AddCommGroup M] [Module k M]
  {X : ThetaFamily D Z σ} {x₀ : ThetaObject X (Spec (of k))}
  {x : ThetaObject X (Spec (of (TrivSqZeroExt k (M →ₗ[k] k))))}
  (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k] k)) x₀ x) ⦃C : Type⦄ {C' : Type _} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

instance : CommRing (TrivSqZeroExt C (M →ₗ[k] C)) := inferInstance

instance : IsLocalRing (TrivSqZeroExt k (M →ₗ[k] k)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "M", "inst._@.Lib.Shimura.Deformation.TangentBound.2623722974._hygCtx._hyg.13", "inst._@.Lib.Shimura.Deformation.TangentBound.2623722974._hygCtx._hyg.29", "inst._@.Lib.Shimura.Deformation.TangentBound.2623722974._hygCtx._hyg.32"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simps]
def sqZeroMap : TrivSqZeroExt C (M →ₗ[k] C) →+* TrivSqZeroExt C' (M →ₗ[k] C') where
  toFun x := inl (φ x.fst) + inr (φ ∘ₗ x.snd)
  map_one' := by aesop
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

def toSqZeroSpec (C : Type) [CommRing C] [Algebra k C] :
    Over.map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶
      Over.mk (specMap (sqZeroMap (ofId k C))) :=
  homMk (sqZeroReduction C (M →ₗ[k] C)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

lemma exists_point_lift [IsLocalRing C] (y : specOver k C ⟶ x₀.groupScheme) :
    ∃ Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme,
      toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y := by sorry

def sqZeroSpecMap :
    Over.mk (specMap (sqZeroMap (ofId k C'))) ⟶ Over.mk (specMap (sqZeroMap (M := M) (ofId k C))) :=
  homMk (specMap (sqZeroMap φ)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

lemma sqZeroSpecMap_point_lift {y : specOver k C ⟶ x₀.groupScheme}
    {Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme}
    (hZ : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
    toSqZeroSpec C' ≫ sqZeroSpecMap φ ≫ Z =
      hp.isGroupBaseChange.pointEquiv (specOver.map φ ≫ y) := by sorry

lemma isInfinitesimal_of_comp_eq_zero
    (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme) :
    toSqZeroSpec C ≫ Z = 0 → IsInfinitesimal (ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) Z := by sorry

open NumberField in

lemma eq_of_lift_star_sub [IsAlgClosed k] [Fact (ringChar k).Prime] (h_rig : x₀.HasSpanningCoords)
    {z z₀ : ThetaObject X (Spec (of (TrivSqZeroExt k k)))}
    (hq : IsPullbackAlong (sqZeroReduction k k) x₀ z)
    (hq₀ : IsPullbackAlong (sqZeroReduction k k) x₀ z₀)
    (hz₀ : IsPullbackAlong (specMap (algebraMap k k[ε])) z₀ x₀)
    (hρ : z.baseHom = (algebraMap k k[ε]).comp x₀.baseHom) {b : ℤ} (hb : x₀.baseHom (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (Star.star D.β - b))
    (h_level :
      Ideal.span {D.level} ⊔ ker x₀.baseHom * Ideal.span {↑(ringChar k), Star.star D.β - b} = ⊤)
    (f : z₀.groupScheme ⟶ z.groupScheme) [IsAdditive f]
    (hf : hq₀.schemeMap ≫ f = (Star.star D.β - b) • hq.schemeMap) :
    z₀ = z := by sorry

open scoped Pointwise in
open NumberField in

private structure TangentBoundData where

  generator : 𝓞 E

  map_generator : x₀.baseHom generator = 0

  generator_ne_zero : generator ≠ 0

  localizer : 𝓞 E

  sub_one_mem : localizer - 1 ∈ ker x₀.baseHom

  smul_ker_le_span : localizer • ker x₀.baseHom ≤ Ideal.span {generator}

  residueInt : ℤ

  map_β_sub_int : x₀.baseHom (D.β - residueInt) = 0

  isCoprime : IsCoprime (D.β - residueInt) (star D.β - residueInt)

  level_eq_top : Ideal.span {D.level} ⊔
    ker x₀.baseHom * Ideal.span {↑(ringChar k), star D.β - residueInt} = ⊤

  logarithm : ∀ ⦃C : CommRingCat⦄ ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄,
    (Over.mk s ⟶ x.groupScheme) → C

  logarithm_smul : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ a : 𝓞 E, logarithm (a • z) = preimage s (inl (x₀.baseHom a)) * logarithm z

  smul_eq_zero_of_logarithm : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    logarithm z = 0 → (star D.β - residueInt) • z = 0

  map_logarithm_eq_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z → ψ (logarithm z) = 0

  logarithm_comp : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃s₁ : Spec C₁ ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄
      (a : Over.mk s₁ ⟶ Over.mk s),
      a.left = Spec.map χ → logarithm (a ≫ z) = χ (logarithm z)

  liftPoint : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C],
    (specOver k C ⟶ x₀.groupScheme) →
      (Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme)

  comp_liftPoint_eq : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : specOver k C ⟶ x₀.groupScheme),
    toSqZeroSpec C ≫ liftPoint y = hp.isGroupBaseChange.pointEquiv y

  logarithm_smul_liftPoint_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : placeTorsion x₀ C) (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme),
    toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y →
      logarithm (generator • liftPoint y.val) = logarithm (generator • Z)

private lemma eq_zero_of_forall_snd_logarithm_eq_zero [IsAlgClosed k] [Fact (ringChar k).Prime]
    (h_rig : x₀.HasSpanningCoords)
    (hρ : x.baseHom = (algebraMap k (TrivSqZeroExt k (M →ₗ[k] k))).comp x₀.baseHom)
    (S : TangentBoundData hp) {l : M}
    (h_const : specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ x =
      specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ → l = 0)
    (hl : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
      (y : placeTorsion x₀ C), snd (S.logarithm (S.generator • S.liftPoint y.val)) l = 0) :
    l = 0 := by sorry

include hp in

lemma _root_.New.Variety.finrank_tangent_le_card_index_sub_one [IsAlgClosed k]
    (hw : D.IsGoodAt (ker x₀.baseHom))
    {V : ValuationSubring ℂ} {w : ThetaObject X (Spec (of V))} (h_full : FullLevelStructure w)
    (h_rig : x₀.HasSpanningCoords) {χ : V →+* k} (h_spec : x₀.IsPullbackAlong (specMap χ) w)
    (hρ : x.baseHom = (algebraMap k (TrivSqZeroExt k (M →ₗ[k] k))).comp x₀.baseHom)
    (h_const : ∀ l : M,
      specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ x =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ →
      l = 0) :
    Module.finrank k M ≤ Fintype.card D.Index - 1 := by sorry

end New.Variety.TangentBound

end
