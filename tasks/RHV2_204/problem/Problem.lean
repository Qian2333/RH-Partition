import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.Shimura.ThetaGroup
import Lib.Shimura.ThetaModuli.PELThetaTori

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField Variety Over LineBundle
  OverMorphism Matrix Spec Pic

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

structure ThetaFamily (S : Scheme) (τ : S ⟶ Spec ⟨𝓞 E⟩) where

  total : Over S

  [isAbelianScheme : IsAbelianScheme total]

  [moduleObj : ModuleObj (𝓞 E) total]

  lineBundle : LineBundle total.left D.dualTorsion

  embeds : lineBundle.IsProjEmbedding total.hom

  levelPoints : D.levelTorsion →ₗ[𝓞 E] 𝟙_ (Over S) ⟶ total

  theta_law {B : Type} [CommRing B] [IsLocalRing B] (t : Spec ⟨B⟩ ⟶ S) {T : Over (Spec ⟨B⟩)}
      [AddObj T] [ModuleObj (𝓞 E) T] {q : (Over.map t).obj T ⟶ total}
      (h : IsGroupBaseChange t (B := T) q) : ∃ c : D.dualTorsion → AddChar D.dualTorsion B,
    IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (AddMonoidHom.comp (h.pullSection ∘ₗ levelPoints)
        (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      (embeds.isLinearSystem.pull q.left) c

  class_laws : D.HasClassLaws lineBundle.picClass

  signature (b : ℤ) {B : CommRingCat} (t : Spec B ⟶ S) [IsLocalRing B] :
      ∃ (V : total.left.Opens) (z : Fin (abelianDim E D.Index) → Γ(total.left, V))
          (m : 𝓞 E → Matrix (Fin (abelianDim E D.Index)) (Fin (abelianDim E D.Index)) B),
        IsLieChart total (ι := Fin (abelianDim E D.Index)) t V z m ∧
        HasSignature (preimage (t ≫ τ)).hom (Star.star D.β - b) (D.β - b) m

  relative_dim : SmoothOfRelativeDimension (abelianDim E D.Index) total.hom

  eq_of_level_coords_eq {B : CommRingCat} (t t' : Spec B ⟶ S) :
      t ≫ τ = t' ≫ τ →
      (∀ l : D.levelTorsion, lineBundle.pull (t ≫ (levelPoints l).left) = lineBundle.pull
        (t' ≫ (levelPoints l).left)) →
      t = t'

attribute [instance] ThetaFamily.moduleObj ThetaFamily.isAbelianScheme ThetaFamily.relative_dim

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

abbrev ThetaObject (_ : ThetaFamily D Z τ) (T : Scheme) : Type := T ⟶ Z

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

def groupScheme : Over S := pullback x X.total
  deriving AddObj, ModuleObj (𝓞 E), IsAbelianScheme

def toFamily : Over.map x x.groupScheme ⟶ X.total := (mapPullbackAdj x).counit X.total

lemma isGroupBaseChange : IsGroupBaseChange x x.toFamily := by sorry

instance smoothOfRelativeDimension :
    SmoothOfRelativeDimension (abelianDim E D.Index) x.groupScheme.hom := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity.2026302579._hygCtx._hyg.3", "inst._@.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity.2026302579._hygCtx._hyg.6", "D", "S", "Z", "τ", "X", "x"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

attribute [irreducible] groupScheme toFamily

def lineBundle : LineBundle x.groupScheme.left D.dualTorsion := X.lineBundle.pull x.toFamily.left

lemma isProjEmbedding : x.lineBundle.IsProjEmbedding x.groupScheme.hom := by sorry

def levelPoints : D.levelTorsion →ₗ[𝓞 E] 𝟙_ (Over S) ⟶ x.groupScheme :=
  x.isGroupBaseChange.pullSection ∘ₗ X.levelPoints

lemma levelPoints_comp_toFamily (l : ↥D.levelTorsion) :
    (x.levelPoints l).left ≫ x.toFamily.left = x ≫ (X.levelPoints l).left := by sorry

lemma hasClassLaws : D.HasClassLaws x.lineBundle.picClass := by sorry

lemma pairing_pow_smul_adjoint (b : ℤ) (k : ℕ) {T : Over S} :
    ∀ y z : T ⟶ x.groupScheme,
      x.lineBundle.picClass.pairing ((D.β - b) ^ k • y) z =
        x.lineBundle.picClass.pairing y ((Star.star D.β - b) ^ k • z) := by sorry

abbrev IsPullbackAlong (x' : ThetaObject X S') (x : ThetaObject X S) : Prop := b ≫ x = x'

namespace IsPullbackAlong

variable {b x} {x' : ThetaObject X S'} (h : IsPullbackAlong b x' x)

def schemeMap : Over.map b x'.groupScheme ⟶ x.groupScheme :=
  x.isGroupBaseChange.pointEquiv.symm (homMk x'.toFamily.left (by simp [h]))

lemma comp_toFamily : h.schemeMap.left ≫ x.toFamily.left = x'.toFamily.left := by sorry

lemma isGroupBaseChange : IsGroupBaseChange b h.schemeMap := by sorry

lemma lineBundle_eq_pull : x'.lineBundle = x.lineBundle.pull h.schemeMap.left := by sorry

lemma lineBundle_pow_eq_pull (m : ℕ) :
    x'.lineBundle.pow m = (x.lineBundle.pow m).pull h.schemeMap.left := by sorry

lemma levelPoints_eq_pullSection (l : ↥D.levelTorsion) :
    x'.levelPoints l = h.isGroupBaseChange.pullSection (x.levelPoints l) := by sorry

end IsPullbackAlong

lemma exists_isPullbackAlong : ∃ x' : ThetaObject X S', IsPullbackAlong b x' x := by sorry

def baseHom : 𝓞 E →+* R := (preimage (y ≫ τ)).hom

structure FullLevelStructure where

  torsionPoint : AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ (Over (Spec ⟨R⟩)) ⟶ y.groupScheme

  injective : (⇑torsionPoint).Injective

  levelPoints_eq (l : D.levelTorsion) : y.levelPoints l = torsionPoint l

  weil_pairing (ι : R →+* ℂ) : ∃ ε : (Ô ℚ)ˣ, ∀ (m : ℕ) (x z : D.Index → 𝔸f E),
    m • torsionClass x = 0 → m • torsionClass z = 0 → ∃ c : R,
    ι c = ψf E (finAdeleIncl ℚ E ε * (m * xiForm D.ξ x z)) ∧
    ∀ Φ Ψ : Module.End R ((y.lineBundle.pow m).H0 R),
      IsTranslationLift (y.lineBundle.pow m) (torsionPoint (torsionClass x)) Φ →
      IsTranslationLift (y.lineBundle.pow m) (torsionPoint (torsionClass z)) Ψ →
      ∀ (h : (y.lineBundle.pow m).IsLinearSystem) (i : Fin m → D.dualTorsion),
        Φ (Ψ (coordSection h i)) = c • Ψ (Φ (coordSection h i))

lemma IsPullbackAlong.baseHom_eq_comp [CommRing K] {φ : R →+* K}
    {x : ThetaObject X (Spec (CommRingCat.of R))} {y : ThetaObject X (Spec (CommRingCat.of K))}
    (h_pb : y.IsPullbackAlong (specMap φ) x) :
    y.baseHom = φ.comp x.baseHom := by sorry

structure IsTangentLogAt (b : ℤ)
    (ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C)
    {C C' : CommRingCat} (ψ : C ⟶ C') {t : Spec C ⟶ Spec ⟨R⟩} (x : Over.mk t ⟶ y.groupScheme) :
    Prop where

  map_smul (c : 𝓞 E) : ω (c • x) = preimage t (y.baseHom c) * ω x

  smul_eq_zero_of_eq_zero : ω x = 0 → (Star.star D.β - b) • x = 0

  map_add ⦃x' : Over.mk t ⟶ y.groupScheme⦄ : IsInfinitesimal ψ x' → ω (x + x') = ω x + ω x'

  infinitesimal : ψ (ω x) = 0

  naturality ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃t₁ : Spec C₁ ⟶ Spec ⟨R⟩⦄
    (a : Over.mk t₁ ⟶ Over.mk t) : a.left = Spec.map χ → ω (a ≫ x) = χ (ω x)

def IsTangentLog (b : ℤ)
    (ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C) : Prop :=
  ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ Spec ⟨R⟩⦄
    ⦃x : Over.mk t ⟶ y.groupScheme⦄, IsInfinitesimal ψ x → y.IsTangentLogAt b ω ψ x

variable [IsLocalRing R] {y}

lemma exists_isTangentLog {b : ℤ} (hb : y.baseHom (D.β - b) = 0) :
    ∃ ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C,
      y.IsTangentLog b ω := by sorry

lemma exists_tangent_log {b : ℤ} (hb : y.baseHom (D.β - b) = 0) :
    ∃ ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C,
      ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄
          ⦃x : Over.mk t ⟶ y.groupScheme⦄,
      IsInfinitesimal ψ x →
      (∀ c : 𝓞 E, ω (c • x) = preimage t (y.baseHom c) * ω x) ∧
      (ω x = 0 → (Star.star D.β - b) • x = 0) ∧
      (∀ ⦃x' : Over.mk t ⟶ y.groupScheme⦄, IsInfinitesimal ψ x' → ω (x + x') = ω x + ω x') ∧
      ψ (ω x) = 0 ∧
      ∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃t₁ : Spec C₁ ⟶ Spec (CommRingCat.of R)⦄
          (a : Over.mk (t₁ : Spec C₁ ⟶ Spec ⟨R⟩) ⟶ Over.mk t),
        a.left = Spec.map χ →
        ω (a ≫ x) = χ (ω x) := by sorry

lemma FullLevelStructure.exists_isTranslationLift (e : y.FullLevelStructure) {m : ℕ}
    {l : AdelicTorsion E D.Index} (hl : m • l = 0) :
    ∃ Φ : Module.End R ↥((y.lineBundle.pow m).H0 R),
      IsTranslationLift (y.lineBundle.pow m) (e.torsionPoint l) Φ := by sorry

lemma FullLevelStructure.exists_pullback {φ : R →+* ℂ}
    {y' : ThetaObject X (Spec (CommRingCat.of ℂ))}
    (h_pb : IsPullbackAlong (specMap φ) y' y) [IsLocalHom φ] (e : y.FullLevelStructure) :
    ∃ e' : y'.FullLevelStructure,
      e'.torsionPoint = h_pb.isGroupBaseChange.pullSection ∘ₗ e.torsionPoint := by sorry

end ThetaObject

end New

namespace New.ThetaObject

open AlgebraicGeometry Variety

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R] (x : ThetaObject X (Spec ⟨R⟩))

def HasSpanningCoords : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (Spec ⟨B⟩)⦄
    ⦃b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R)⦄,
    y.IsPullbackAlong b x →
    HasConstFunctions y.groupScheme.hom ∧
    Submodule.span B (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) = ⊤

noncomputable def thetaConstants [IsLocalRing R] : D.dualTorsion → AddChar D.dualTorsion R :=
  (X.theta_law x x.isGroupBaseChange).choose

lemma isThetaStructure [IsLocalRing R] :
    IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (AddMonoidHom.comp x.levelPoints (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      x.isProjEmbedding.isLinearSystem x.thetaConstants := by sorry

end New.ThetaObject

namespace New.ThetaObject.HasSpanningCoords

open CategoryTheory AlgebraicGeometry Variety Over Category

variable {E k : Type} {B : Type} [Field E] [CMBase E] {D : PEL E} [Field k]
  {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {x : ThetaObject X (Spec ⟨k⟩)}
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

lemma eq_zero_of_pairing_eq_zero (hx : x.HasSpanningCoords) {l : ℕ} [hl : Fact l.Prime] [CharP k l]
    {S : Scheme} {b : S ⟶ Spec (CommRingCat.of k)} {w : ThetaObject X S}
    (hb : w.IsPullbackAlong b x) {t : Spec ⟨B⟩ ⟶ S} (y : Over.mk t ⟶ w.groupScheme) (m : ℕ)
    {C : CommRingCat} (a : Spec C ⟶ Spec ⟨B⟩) [Nontrivial C]
    (h_pow_zero : l ^ m • (homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ y = 0)
    (h_ker : ∀ ⦃T : Over S⦄ (a : T ⟶ .mk t) (z : T ⟶ w.groupScheme),
      w.lineBundle.picClass.pairing (a ≫ y) z = 0) :
    y = 0 := by sorry

lemma eq_and_comp_toFamily_eq_of_hom (hx : x.HasSpanningCoords) {x₁ x₂ : ThetaObject X (Spec ⟨B⟩)}
    {b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)} (hb : x₁.IsPullbackAlong b x)
    (h_baseHom : x₁.baseHom = x₂.baseHom) (j : x₁.groupScheme ⟶ x₂.groupScheme)
    [h_linear_j : IsLinear j]
    (h_pairing : ∀ ⦃T : Over (Spec (CommRingCat.of B))⦄ (y z : T ⟶ x₁.groupScheme),
      x₁.lineBundle.picClass.pairing y z = x₂.lineBundle.picClass.pairing (y ≫ j) (z ≫ j))
    (h_levelPoints : ∀ l : ↥D.levelTorsion, x₁.levelPoints l ≫ j = x₂.levelPoints l) :
    x₁ = x₂ ∧ j.left ≫ x₂.toFamily.left = x₁.toFamily.left := by sorry

end New.ThetaObject.HasSpanningCoords

end
