import Lib.Shimura.IntegralModel.UniversalFamily
import Lib.Shimura.TraceFormula.DefiniteTrace
import Lib.Shimura.Uniformisation.ModelExists

open Filter in

lemma fderiv_apply_eq_neg_of_eventually_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {g : F → ℂ} {D₂ : F →L[ℂ] F →L[ℂ] ℂ} {w₀ a u c : F}
    (hD₂ : HasFDerivAt (fderiv ℂ g) D₂ w₀)
    (h_zero : ∀ᶠ k : ℕ in atTop, fderiv ℂ g (w₀ + (k : ℂ)⁻¹ • a) (u + (k : ℂ)⁻¹ • c) = 0) :
    fderiv ℂ g w₀ c = -D₂ a u := by sorry

namespace New.Variety

open CategoryTheory Over OverMorphism AlgebraicGeometry NumberField IsLocalRing ThetaObject Obj
  TorusModel Filter Cardinal IsGroupBaseChange LocallyOfFiniteType Set Submodule
  ModuliPoint

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {R : Subalgebra (𝓞 E) E} {ν : ℕ} [NeZero ν] {U : UniversalFamily D R} {J : Type} [Finite J]
  {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}

lemma eq_of_forall_torsionClass_mulVec_eq {A B : GL D.Index (𝔸f E)}
    (h_tors : ∀ w : D.Index → 𝔸f E, torsionClass (A.val.mulVec w) = torsionClass (B.val.mulVec w)) :
    A = B := by sorry

omit [NeZero ν] in

lemma ModuliPoint.isLevelIso_act_of_inv_eq {a a' : ModuliPoint E D.Index ν} {g : GUPlus E D.Index}
    {z : GL D.Index E} (K : Subgroup (GL D.Index (𝔸f E)))
    (h_x : g.val⁻¹ = a'.frame⁻¹ * toFinGL z * a.frame)
      (h_refl : ratConj z a.reflection = a'.reflection)
    (h_P : ∀ j : Fin ν, a'.markedPoint j = realVecAction z (a.markedPoint j)) :
      (a.act g).IsLevelIso K z a' := by sorry

lemma AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt {f : AnalyticFamily D} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
    {X : ThetaFamily D Z τ} {x : BallBase D.Index → ThetaObject X (Spec (CommRingCat.of ℂ))}
    (m : ∀ b : BallBase D.Index, (x b).TorusModel (f.torus b).toPeriodMap) {b : BallBase D.Index}
    (hb : b ∈ f.domain) :
    let ψ (q : BallBase D.Index × BallFibre E D.Index) :=
      atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left
    (∀ z : BallFibre E D.Index, HolomorphicAt ψ (b, z)) → IsHolomorphicImmersionAt x b := by sorry

lemma ModuliPoint.exists_finite_analyticFamily_isLevelIso (D : PEL E) (ν : ℕ) {𝔪 : 𝓞 E}
    (h𝔪 : 𝔪 ≠ 0) :
    ∃ (κ : Type) (f : κ → AnalyticFamily D),
      Finite κ ∧
      ∀ a : ModuliPoint E D.Index ν, ∃ k : κ, ∃ p ∈ (f k).domain.1 ×ˢ .univ, ∃ z : GL D.Index E,
        a.IsLevelIso (levelGU D.Index 𝔪) z ((f k).ballPoint 0 p) := by sorry

lemma UniversalFamily.isHolomorphicImmersionAt_datumPoint {f : AnalyticFamily D}
    {P : Fin ν → RealVectors E D.Index} {𝔪 : nonZeroDivisors (𝓞 E)}
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    IsHolomorphicImmersionAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p := by sorry

namespace UniversalFamily.GraphClosure

lemma holomorphicAt_point (C : U.GraphClosure γ ν) {f : AnalyticFamily D}
    (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    HolomorphicAt (fun q ↦ (C.point (f.ballPoint P q)).left) p := by sorry

lemma exists_arc (C : U.GraphClosure γ ν) (z : C.scheme.left) :
    ∃ᵉ (V : ValuationSubring ℂ) (α : Spec (CommRingCat.of V) ⟶ C.scheme.left)
      (b : ModuliPoint E D.Index ν) (ρ : C.scheme.left.residueField z →+* ResidueField V),

      specMap ρ ≫ C.scheme.left.fromSpecResidueField z = specMap (residue V) ≫ α ∧

      ∀ {𝔪 : nonZeroDivisors (𝓞 E)}
        {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by sorry

lemma exists_arc_centre_eq (C : U.GraphClosure γ ν)
    (t : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) ⟶ C.scheme) :
    ∃ᵉ (V : ValuationSubring ℂ) (α : Spec (CommRingCat.of V) ⟶ C.scheme.left)
      (b : ModuliPoint E D.Index ν) (φ : ResidueField V →+* ℂ),

      specMap (φ.comp (residue V)) ≫ α = t.left ∧

      ∀ {𝔪 : nonZeroDivisors (𝓞 E)} {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by sorry

lemma point_surjective (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶
      (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) :
    C.point.Surjective := by sorry

end UniversalFamily.GraphClosure

end New.Variety
