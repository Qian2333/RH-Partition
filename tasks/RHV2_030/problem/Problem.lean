import Lib.General.Geometry.LineBundles

noncomputable section

namespace New

section ProjectiveSpace

open CategoryTheory AlgebraicGeometry Limits PointFn Finset Proj Int Algebra CommRingCat
  IsLocalization MvPolynomial HomogeneousLocalization Localization MorphismProperty prod Ring

variable {X Y S : Scheme} {ι κ : Type} {A : CommRingCat} {i j k l : ι} {L M : LineBundle X ι}
  {N : LineBundle X κ} {t : Spec A ⟶ X} {v : ι → A} {p : Y ⟶ X} {s : X ⟶ S}

attribute [local instance] gradedAlgebra

lemma eval₂_mul_of_isHomogeneous {σ R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    {a : MvPolynomial σ R} (ha : a.IsHomogeneous n) (f : R →+* S) (c : S) (v : σ → S) :
    eval₂ f (fun i : σ ↦ c * v i) a = c ^ n * eval₂ f v a := by sorry

lemma ProjSpace.X_mem_homogeneousSubmodule (i : ι) :
    MvPolynomial.X i ∈ homogeneousSubmodule ι ℤ 1 := by sorry

open ProjSpace

abbrev ProjSpace (ι : Type) : Scheme := Proj (homogeneousSubmodule.{0} ι ℤ)

abbrev ProjSpace.coordFraction (i j : ι) :
    HomogeneousLocalization.Away (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) :=
  Away.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule j)

abbrev ProjSpace.coordSection (i j : ι) :
    Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) :=
  awayToSection (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) (coordFraction i j)

abbrev ProjSpace.coordRatio (i j : ι) : PointFn (Proj (homogeneousSubmodule ι ℤ)) :=
  ofSection (awayToSection (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)
    (Away.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule j)))

lemma ProjSpace.map_coordSection_mul (i j k : ι) {U : (ProjSpace ι).Opens}
    (hi : U ≤ basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i))
    (hj : U ≤ basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X j)) :
    (ProjSpace ι).presheaf.map (homOfLE hi).op (coordSection i j) *
        (ProjSpace ι).presheaf.map (homOfLE hj).op (coordSection j k) =
      (ProjSpace ι).presheaf.map (homOfLE hi).op (coordSection i k) := by sorry

@[simp]
lemma ProjSpace.coordRatio_mul (i j k : ι) (t : Spec A ⟶ Proj (homogeneousSubmodule ι ℤ))
    (ht : LandsIn t (basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) ⊓
      basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X j))) :
    coordRatio i j A t * coordRatio j k A t = coordRatio i k A t := by sorry

def ProjSpace.hyperplaneBundle (ι : Type) : LineBundle (ProjSpace ι) ι where
  opens i := basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)
  transition := coordRatio
  cover := by

    refine iSup_basicOpen_eq_top' _ _ (⟨1, X_mem_homogeneousSubmodule ·⟩) ?_
    rw [← adjoin_adjoin_of_tower ℤ]
    simp
  regular := by simp [(isRegularOn_ofSection _).mono]
  transition_self i := by
    have h_one : coordFraction i i = 1 := by aesop
    simp +contextual [ofSection_eq, h_one]

lemma ProjSpace.isAffineOpen_chart (i : ι) : IsAffineOpen ((hyperplaneBundle ι).opens i) := by sorry

lemma ProjSpace.landsIn_chart_iff_isUnit {t : Spec A ⟶ ProjSpace ι}
    (ht : LandsIn t ((hyperplaneBundle ι).opens i)) :
    LandsIn t ((hyperplaneBundle ι).opens j) ↔
      IsUnit ((hyperplaneBundle ι).transition i j A t) := by sorry

namespace LineBundle

def IsHomogeneousCoords (L : LineBundle X ι) (t : Spec A ⟶ X) (v : ι → A) : Prop :=
  ∀ j : ι, (LandsIn t (L.opens j) ↔ IsUnit (v j)) ∧
    ∀ k : ι, IsUnit (v j) → L.transition j k A t = v k * (v j)⁻¹ʳ

lemma IsHomogeneousCoords.landsIn_iff_isUnit (hv : L.IsHomogeneousCoords t v) (j : ι) :
    LandsIn t (L.opens j) ↔ IsUnit (v j) := by sorry

lemma IsHomogeneousCoords.transition_eq_mul_inverse (hv : L.IsHomogeneousCoords t v)
    (hj : IsUnit (v j)) (k : ι) : L.transition j k A t = v k * (v j)⁻¹ʳ := by sorry

lemma IsHomogeneousCoords.intro (h_lands : ∀ j : ι, LandsIn t (L.opens j) ↔ IsUnit (v j))
    (h_ratio : ∀ j k : ι, IsUnit (v j) → L.transition j k A t = v k * (v j)⁻¹ʳ) :
    L.IsHomogeneousCoords t v := by sorry

lemma landsIn_mul_opens_iff {a : ι × κ} :
    LandsIn t ((L.mul N).opens a) ↔ LandsIn t (L.opens a.1) ∧ LandsIn t (N.opens a.2) := by sorry

structure IsLinearSystem (L : LineBundle X ι) : Prop where

  isRegularOn_transition (i j : ι) : (L.transition i j).IsRegularOn (L.opens i)

  transition_eq_zero {A : CommRingCat} {i : ι} (j : ι) {t : Spec A ⟶ X}
    (ht : ¬LandsIn t (L.opens i)) : L.transition i j A t = 0

  isHomogeneousCoords_transition {A : CommRingCat} {i : ι} {t : Spec A ⟶ X}
    (ht : LandsIn t (L.opens i)) : L.IsHomogeneousCoords t fun j : ι ↦ L.transition i j A t

lemma _root_.New.ProjSpace.isLinearSystem_hyperplaneBundle :
    (hyperplaneBundle ι).IsLinearSystem := by sorry

lemma IsLinearSystem.ext_of_transition_eq_mul (hL : L.IsLinearSystem) (hM : M.IsLinearSystem)
    (h_mul : ∀ (i j k : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      LandsIn t (M.opens j) → M.transition j k A t = M.transition j i A t * L.transition i k A t) :
    M = L := by sorry

lemma IsLinearSystem.isSection (j : ι) {L : LineBundle X ι} (hL : L.IsLinearSystem) :
    L.IsSection fun i : ι ↦ L.transition i j := by sorry

lemma IsLinearSystem.pull (p : Y ⟶ X) (hL : L.IsLinearSystem) : (L.pull p).IsLinearSystem := by sorry

lemma isHomogeneousCoords_mul_prod (hv : L.IsHomogeneousCoords t v) {w : κ → A}
    (hw : N.IsHomogeneousCoords t w) :
    (L.mul N).IsHomogeneousCoords t fun i : ι × κ ↦ v i.1 * w i.2 := by sorry

lemma IsLinearSystem.mul (hL : L.IsLinearSystem) (hN : N.IsLinearSystem) :
    (L.mul N).IsLinearSystem := by sorry

namespace IsHomogeneousCoords

lemma pull_iff {t : Spec A ⟶ Y} :
    (L.pull p).IsHomogeneousCoords t v ↔ L.IsHomogeneousCoords (t ≫ p) v := by sorry

lemma smul (hv : L.IsHomogeneousCoords t v) {u : A} (hu : IsUnit u) :
    L.IsHomogeneousCoords t (u • v) := by sorry

lemma map (hv : L.IsHomogeneousCoords t v) {R : CommRingCat} (hL : L.IsLinearSystem)
    (hi : IsUnit (v i)) (φ : A ⟶ R) :
    L.IsHomogeneousCoords (Spec.map (R := A) (S := R) φ ≫ t) (φ ∘ v) := by sorry

lemma mul (hv : L.IsHomogeneousCoords t v) {w : κ → A} (hw : N.IsHomogeneousCoords t w) :
    (L.mul N).IsHomogeneousCoords t fun i : ι × κ ↦ v i.1 * w i.2 := by sorry

lemma exists_ne_zero [IsLocalRing A] (hv : L.IsHomogeneousCoords t v) : ∃ i : ι, v i ≠ 0 := by sorry

lemma ne_zero [IsLocalRing A] (hv : L.IsHomogeneousCoords t v) : v ≠ 0 := by sorry

end IsHomogeneousCoords

lemma _root_.New.ProjSpace.exists_hom_mul_coordSection_eq (hi : IsUnit (v i)) :
    ∃ φ : Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) ⟶ A,
      ∀ j : ι, v i * φ (coordSection i j) = v j := by sorry

lemma _root_.New.ProjSpace.exists_isHomogeneousCoords (b : Spec A ⟶ S) (hi : IsUnit (v i)) :
    ∃ s : Spec A ⟶ ProjSpace ι ⨯ S, s ≫ snd = b ∧
      ((hyperplaneBundle ι).pull fst).IsHomogeneousCoords s v := by sorry

structure IsProjEmbedding (L : LineBundle X ι) (s : X ⟶ S) : Prop where

  isLinearSystem : L.IsLinearSystem

  isProper : IsProper s

  eq_of_transition_eq {i : ι} {A : CommRingCat} {a b : Spec A ⟶ X} (ha : LandsIn a (L.opens i))
    (hb : LandsIn b (L.opens i)) (h_coord : ∀ j : ι, L.transition i j A a = L.transition i j A b)
    (h_base : a ≫ s = b ≫ s) : a = b

lemma IsProjEmbedding.eq_of_isHomogeneousCoords {a : Spec A ⟶ X} (hL : L.IsProjEmbedding s)
    (h_base : a ≫ s = t ≫ s) (ha : L.IsHomogeneousCoords a v) (ht : L.IsHomogeneousCoords t v)
    (h_chart : ∃ i : ι, LandsIn a (L.opens i)) : a = t := by sorry

protected lemma IsProjEmbedding.of_isPullback {T : Scheme} {p : Y ⟶ X} {t : Y ⟶ T} {b : T ⟶ S}
    (hL : L.IsProjEmbedding s) (h_sq : IsPullback p t s b) : (L.pull p).IsProjEmbedding t := by sorry

lemma _root_.New.ProjSpace.surjective_eval₂Hom_coordFraction (i : ι) :
    Function.Surjective (eval₂Hom
      (castRingHom (HomogeneousLocalization.Away (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)))
      fun j : ι ↦ coordFraction i j) := by sorry

lemma _root_.New.ProjSpace.hom_ext_of_coordSection_eq
    {f g : Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) ⟶ A}
    (h_coord : ∀ j : ι, f (coordSection i j) = g (coordSection i j)) : f = g := by sorry

lemma _root_.New.ProjSpace.isProper_specZIsTerminal_from [Finite κ] :
    IsProper (specZIsTerminal.from (ProjSpace κ)) := by sorry

lemma _root_.New.isProjEmbedding_projSpace {κ : Type} [Finite κ] {S : Scheme} :
    IsProjEmbedding (S := S) ((hyperplaneBundle κ).pull fst) snd := by sorry

lemma exists_hom_isHomogeneousCoords_of_cover [Finite κ] {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j)) (C : LineBundle X (ι × κ))
    (hC_le : ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) → LandsIn t (L.opens a.1))
    (hC_unit : ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) → IsUnit (s a.2 a.1 A t)) :
    ∃ f : X ⟶ ProjSpace κ, ∀ (a : ι × κ) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (C.opens a) →
      (hyperplaneBundle κ).IsHomogeneousCoords (t ≫ f) fun k : κ ↦ s k a.1 A t := by sorry

lemma exists_landsIn_opens_iff_isUnit (p : Y ⟶ X) [hp : Surjective p] {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j))
    (h_nz : ∀ (i : ι) (K : Type) [Field K] (t : Spec (of K) ⟶ Y),
      LandsIn (t ≫ p) (L.opens i) → ∃ j : κ, s j i (of K) (t ≫ p) ≠ 0) :
    ∃ C : LineBundle X (ι × κ), ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) ↔ LandsIn t (L.opens a.1) ∧ IsUnit (s a.2 a.1 A t) := by sorry

lemma picClass_eq_of_isHomogeneousCoords {N : LineBundle X κ} {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j))
    (h_coords : ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      N.IsHomogeneousCoords t fun j : κ ↦ s j i A t) :
    L.picClass = N.picClass := by sorry

lemma exists_picClass_eq_pull_hyperplane (p : Y ⟶ X) [Finite κ] [hp : Surjective p]
    {s : κ → ι → PointFn X} (hs : ∀ j : κ, L.IsSection (s j))
    (h_nz : ∀ (i : ι) (K : Type) [Field K] (t : Spec (of K) ⟶ Y),
      LandsIn (t ≫ p) (L.opens i) → ∃ j : κ, s j i (of K) (t ≫ p) ≠ 0) :
    ∃ f : X ⟶ ProjSpace κ,
      L.picClass = ((hyperplaneBundle κ).pull f).picClass ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
        ((hyperplaneBundle κ).pull f).IsHomogeneousCoords t fun j : κ ↦ s j i A t := by sorry

lemma IsLinearSystem.exists_hom_projSpace [Finite κ] (hN : N.IsLinearSystem) (s : X ⟶ S) :
    ∃ j : X ⟶ ProjSpace κ ⨯ S, j ≫ snd = s ∧ ((hyperplaneBundle κ).pull fst).pull j = N := by sorry

@[mk_iff]
class inductive _root_.New.Variety.HasProjEmbedding (s : X ⟶ S) : Prop

  | mk {I : Type} {P : LineBundle X I} [Finite I] (h : P.IsProjEmbedding s)

end LineBundle

end ProjectiveSpace

section Embeddings

open CategoryTheory AlgebraicGeometry Spec CommRingCat Limits prod PointFn MvPolynomial ProjSpace
  Function MorphismProperty

variable {X Y S : Scheme} {ι κ : Type} {L : LineBundle X ι} {s : X ⟶ S}

instance [h : Variety.HasProjEmbedding s] : IsProper s := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "S", "s", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace LineBundle.IsProjEmbedding

lemma ext (h : L.IsProjEmbedding s) {a b : Y ⟶ X} (h_pull : L.pull a = L.pull b)
    (h_base : a ≫ s = b ≫ s) : a = b := by sorry

lemma comp (h : L.IsProjEmbedding s) (p : Y ⟶ X) [IsClosedImmersion p] :
    (L.pull p).IsProjEmbedding (p ≫ s) := by sorry

lemma mul {N : LineBundle S κ} {b : S ⟶ Y} (hL : L.IsProjEmbedding s) (hN : N.IsProjEmbedding b) :
    (L.mul (N.pull s)).IsProjEmbedding (s ≫ b) := by sorry

variable [Finite ι]

lemma exists_isClosedImmersion (h : L.IsProjEmbedding s) :
    ∃ j : X ⟶ ProjSpace ι ⨯ S,
      IsClosedImmersion j ∧ j ≫ snd = s ∧ ((hyperplaneBundle ι).pull fst).pull j = L := by sorry

lemma exists_affine_chart {R : CommRingCat} {s : X ⟶ Spec R} (h : L.IsProjEmbedding s) (i : ι) :
    ∃ (hU : IsAffineOpen (L.opens i)) (φ : MvPolynomial ι R →+* Γ(X, L.opens i)),
      Function.Surjective φ ∧
      specMap (φ.comp C) = hU.fromSpec ≫ s ∧
      ∀ {A : CommRingCat} {t : Spec A ⟶ X}, LandsIn t (L.opens i) → ∀ P : MvPolynomial ι R,
        ofSection (φ P) A t =
          eval₂Hom (preimage (t ≫ s)).hom (fun j : ι ↦ L.transition i j A t) P := by sorry

end LineBundle.IsProjEmbedding

end Embeddings

end New

namespace New.LineBundle

open CategoryTheory AlgebraicGeometry PointFn Finset Over Function TopologicalSpace

variable {X Y S : Scheme} {ι Λ : Type} [Fintype Λ] {ν : Λ → Type}
  (N : ∀ l : Λ, LineBundle X (ν l)) (L : LineBundle X ι) (m : ℕ) (p : Y ⟶ X)

@[simps -fullyApplied]
noncomputable def pi (s : Finset Λ := univ) : LineBundle X (∀ l : Λ, ν l) where
  opens i := ⨅ a : Λ, (N a).opens (i a)
  transition i j := ∏ a ∈ s, (N a).transition (i a) (j a)
  regular i j := by simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _, landsIn_iInf]
  transition_self := by simp +contextual [transition_self, landsIn_iInf]
  transition_trans i j k A t hi hj hk := by
    simp_all [landsIn_iInf, ← prod_mul_distrib, (N _).transition_trans]

noncomputable def pow : LineBundle X (Fin m → ι) := pi fun _ : Fin m ↦ L

variable {N L}

@[simp]
lemma picClass_pi (s : Finset Λ) : (pi N s).picClass = ∑ l ∈ s, (N l).picClass := by sorry

lemma IsLinearSystem.pi (h : ∀ a : Λ, (N a).IsLinearSystem) : (pi N).IsLinearSystem := by sorry

lemma pull_pi : (pi N).pull p = pi fun l : Λ ↦ (N l).pull p := by sorry

lemma isProjEmbedding_pi {W : Over S} [IsProper W.hom] {Z : Λ → Over S} (π : ∀ l : Λ, W ⟶ Z l)
    {N : (l : Λ) → LineBundle (Z l).left (ν l)} (hN : ∀ l : Λ, (N l).IsProjEmbedding (Z l).hom)
    (h_sep : ∀ {T : Over S} {x y : T ⟶ W}, (∀ l : Λ, x ≫ π l = y ≫ π l) → x = y) :
    (pi fun l : Λ ↦ (N l).pull (π l).left).IsProjEmbedding W.hom := by sorry

@[simp]
lemma picClass_pow : (L.pow m).picClass = m • L.picClass := by sorry

lemma IsProjEmbedding.pow {s : X ⟶ S} (h : L.IsProjEmbedding s) {m : ℕ} (hm : m ≠ 0) :
    (L.pow m).IsProjEmbedding s := by sorry

end New.LineBundle

end
