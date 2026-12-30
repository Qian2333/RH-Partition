import Lib.Base

noncomputable section

section LineBundles

open CategoryTheory AlgebraicGeometry Spec RingHom

namespace New

variable {X Y Z : Scheme.{0}} {ι κ : Type}

abbrev specMap {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom φ)

def LandsIn (t : Y ⟶ X) (U : X.Opens) : Prop := ⊤ ≤ t ⁻¹ᵁ U

abbrev PointFn (X : Scheme) : Type 1 := ∀ A : CommRingCat, (Spec.{0} A ⟶ X) → A

variable {t : Y ⟶ X} {U : X.Opens} (f : PointFn X)

@[simp]
lemma landsIn_inf {V : X.Opens} : LandsIn t (U ⊓ V) ↔ LandsIn t U ∧ LandsIn t V := by sorry

@[simp]
lemma landsIn_top : LandsIn t ⊤ := by sorry

@[simp]
lemma landsIn_preimage {s : Z ⟶ Y} : LandsIn s (t ⁻¹ᵁ U) ↔ LandsIn (s ≫ t) U := by sorry

lemma LandsIn.comp (ht : LandsIn t U) (a : Z ⟶ Y) : LandsIn (Y := Z) (a ≫ t) U := by sorry

def PointFn.IsRegularOn (U : X.Opens) : Prop :=
  ∀ ⦃A B : CommRingCat⦄ (φ : A ⟶ B) (t : Spec A ⟶ X), LandsIn t U → f B (Spec.map φ ≫ t) = φ (f A t)

def PointFn.evalSection {A : CommRingCat} (t : Spec A ⟶ X) (h : LandsIn t U) : Γ(X, U) ⟶ A :=
  t.appLE U ⊤ h ≫ (Scheme.ΓSpecIso A).hom

open scoped Classical in

def PointFn.ofSection : Γ(X, U) →ₙ+* PointFn X where
  toFun s _ t := if h : LandsIn t U then evalSection t h s else 0
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

variable (X ι) in

@[ext]
structure LineBundle where

  opens : ι → X.Opens

  transition : ι → ι → PointFn X

  cover : ⨆ i : ι, opens i = ⊤ := by simp [← iSup_inf_iSup, ← iInf_iSup_eq_of_finite,
    LineBundle.cover]

  regular (i j : ι) : (transition i j).IsRegularOn (opens i ⊓ opens j) := by
    simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _]

  transition_self (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → transition i i A t = 1 := by
    simp +contextual [LineBundle.transition_self]

  transition_trans (i j k : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → LandsIn t (opens j) → LandsIn t (opens k) →
      transition i j A t * transition j k A t = transition i k A t := by
    (try simp +contextual [LineBundle.transition_trans, ← Finset.prod_mul_distrib]) <;>
      grind [LineBundle.transition_trans]

variable (L : LineBundle X ι) (M : LineBundle X κ) (R : Type) [CommRing R] [X.Over (Spec ⟨R⟩)]
  (p : Y ⟶ X)

@[simp]
def PointFn.pull (f : PointFn X) : PointFn Y :=
  fun (A : CommRingCat) (t : Spec A ⟶ Y) ↦ f A (t ≫ p)

instance : Algebra R (PointFn X) :=
  toAlgebra (.pi fun _ ↦ .pi (· ≫ X ↘ Spec ⟨R⟩ |> preimage |>.hom))

namespace LineBundle

@[simps]
def pull : LineBundle Y ι where
  opens i := p ⁻¹ᵁ L.opens i
  transition i j := (L.transition i j).pull p
  cover := p.iSup_preimage_eq_top L.cover

@[simps]
def one {X : Scheme} : LineBundle X Unit where
  opens _ := ⊤
  transition _ _ := 1

@[simps]
def inv : LineBundle X ι where
  opens := L.opens
  transition i j := L.transition j i

@[simps]
def mul : LineBundle X (ι × κ) where
  opens i := L.opens i.1 ⊓ M.opens i.2
  transition i j := L.transition i.1 j.1 * M.transition i.2 j.2

def IsSection (s : ι → PointFn X) : Prop :=
  (∀ i : ι, (s i).IsRegularOn (L.opens i)) ∧
  ∀ (i j : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → LandsIn t (L.opens j) →
    s i A t = L.transition i j A t * s j A t

def IsFrame (s : ι → PointFn X) : Prop :=
  L.IsSection s ∧
  ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → IsUnit (s i A t)

def IsIsomorphic : Prop := ∃ u : ι × κ → PointFn X, (L.mul M.inv).IsFrame u

def H0 : Submodule R (ι → PointFn X) where
  carrier :=
    {s : ι → PointFn X |
      L.IsSection s ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (L.opens i) → s i A t = 0}
  add_mem' := by
    simp [IsSection, PointFn.IsRegularOn]
    grind
  zero_mem' := by simp [IsSection, PointFn.IsRegularOn]
  smul_mem' := by

    simp [IsSection, PointFn.IsRegularOn, HSMul.hSMul, SMul.smul]
    grind

variable {L R} in
lemma mem_H0 {s : ι → PointFn X} :
    s ∈ L.H0 R ↔
      L.IsSection s ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (L.opens i) → s i A t = 0 := by sorry

end LineBundle

end New

end LineBundles

namespace New

section PointFunctions

open CategoryTheory AlgebraicGeometry TopologicalSpace.Opens Scheme TopCat.Presheaf Hom Spec
  Limits.pullback EffectiveEpi Category IsLocalRing IsOpenImmersion
open TopologicalSpace (IsOpenCover)

variable {X Y : Scheme} {κ : Type}
  {U : X.Opens} {A B : CommRingCat} {f g : PointFn X} {t : Spec A ⟶ X} (p : Y ⟶ X) (s : Γ(X, U))

lemma LandsIn.mono {t : Y ⟶ X} {V : X.Opens} (ht : LandsIn t U) (h_le : U ≤ V) : LandsIn t V := by sorry

lemma landsIn_iff_mem {z : Spec B ⟶ X} [IsLocalRing B] : LandsIn z U ↔ z (closedPoint B) ∈ U := by sorry

lemma exists_landsIn_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) [IsLocalRing B]
    (t : Spec B ⟶ Y) : ∃ i : κ, LandsIn t (V i) := by sorry

lemma LineBundle.isOpenCover (M : LineBundle Y κ) : IsOpenCover M.opens := by sorry

lemma LineBundle.exists_landsIn (M : LineBundle Y κ) [IsLocalRing B] (t : Spec B ⟶ Y) :
    ∃ i : κ, LandsIn t (M.opens i) := by sorry

lemma landsIn_fromSpec (hU : IsAffineOpen U) (t : Y ⟶ Spec Γ(X, U)) :
    LandsIn (Y := Y) (t ≫ hU.fromSpec) U := by sorry

lemma landsIn_opensRange {R : CommRingCat} {c : Spec R ⟶ X} [IsOpenImmersion c] :
    LandsIn t c.opensRange ↔ ∃ φ : R ⟶ A, Spec.map φ ≫ c = t := by sorry

lemma landsIn_comp_incl {t : Y ⟶ U} : LandsIn (Y := Y) (t ≫ U.ι) U := by sorry

lemma landsIn_iInf {V : κ → X.Opens} (p : Y ⟶ X) [Finite κ] :
    LandsIn p (iInf V) ↔ ∀ a : κ, LandsIn p (V a) := by sorry

lemma isOpenCover_top : IsOpenCover fun _ : Unit ↦ (⊤ : Y.Opens) := by sorry

lemma isOpenCover_preimage {V : κ → X.Opens} (hV : IsOpenCover V) (p : Y ⟶ X) :
    IsOpenCover fun i : κ ↦ p ⁻¹ᵁ V i := by sorry

lemma isOpenCover_inf {ι : Type} {V : κ → Y.Opens} {W : ι → Y.Opens} (hV : IsOpenCover V)
    (hW : IsOpenCover W) : IsOpenCover fun i : κ × ι ↦ V i.1 ⊓ W i.2 := by sorry

lemma hom_ext_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → t ≫ f = t ≫ g) :
    f = g := by sorry

lemma hom_ext_of_points {f g : Y ⟶ X}
    (h : ∀ (A : CommRingCat) (t : Spec A ⟶ Y), t ≫ f = t ≫ g) : f = g := by sorry

lemma hom_ext_of_cover (M : LineBundle Y κ) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (M.opens i) → t ≫ f = t ≫ g) :
    f = g := by sorry

lemma exists_hom_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V)
    (F : (i : κ) → (A : CommRingCat) → (t : Spec A ⟶ Y) → LandsIn t (V i) → (Spec A ⟶ X))
    (h : ∀ (i j : κ) (A B : CommRingCat) (φ : A ⟶ B) (t : Spec A ⟶ Y)
      (hi : LandsIn t (V i)) (hj : LandsIn (Spec.map φ ≫ t) (V j)),
      F j B (Spec.map φ ≫ t) hj = Spec.map φ ≫ F i A t hi) :
    ∃ f : Y ⟶ X, ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y) (hi : LandsIn t (V i)),
      t ≫ f = F i A t hi := by sorry

lemma le_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V) {U W : Y.Opens}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → LandsIn t U →
      LandsIn t W) : U ≤ W := by sorry

instance [EffectiveEpi p] [QuasiCompact p] : IsSchemeTheoreticallyDominant p := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["X", "Y", "p", "inst._@.Lib.General.Geometry.LineBundles.3885758281._hygCtx._hyg.53", "inst._@.Lib.General.Geometry.LineBundles.3885758281._hygCtx._hyg.56"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

namespace PointFn

lemma ofSection_eq (h : LandsIn t U) (s : Γ(X, U)) : ofSection s A t = evalSection t h s := by sorry

lemma ofSection_eq_zero (h : ¬LandsIn t U) (s : Γ(X, U)) : ofSection s A t = 0 := by sorry

lemma ofSection_appLE {x : Spec A ⟶ Y} (p : Y ⟶ X) {W : Y.Opens} (h_le : W ≤ p ⁻¹ᵁ U)
    (s : Γ(X, U)) (h : LandsIn x W) :
    ofSection (p.appLE U W h_le s) A x = ofSection s A (x ≫ p) := by sorry

lemma isRegularOn_ofSection : (ofSection s).IsRegularOn U := by sorry

lemma ofSection_map {V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V) (ht : LandsIn t V) :
    ofSection (U := V) (X.presheaf.map i s) A t = ofSection s A t := by sorry

lemma landsIn_fromSpecStalk {x : X} (hx : x ∈ U) : LandsIn (X.fromSpecStalk x) U := by sorry

lemma map_evalSection_fromSpec (hU : IsAffineOpen U) (h : LandsIn t U) :
    Spec.map (evalSection t h) ≫ hU.fromSpec = t := by sorry

lemma point_eq_of_ofSection_eq {x t : Spec A ⟶ X} (hU : IsAffineOpen U) (ht : LandsIn t U)
    (hx : LandsIn x U) (h_val : ∀ s : Γ(X, U), ofSection s A t = ofSection s A x) : t = x := by sorry

@[simp]
lemma ofSection_map_fromSpec (hU : IsAffineOpen U) (s : Γ(X, U)) (φ : Γ(X, U) ⟶ A) :
    ofSection s A (Spec.map φ ≫ hU.fromSpec) = φ s := by sorry

lemma ofSection_fromSpecStalk {x : X} (hx : x ∈ U) (s : Γ(X, U)) :
    ofSection s (X.presheaf.stalk x) (X.fromSpecStalk x) = X.presheaf.germ U x hx s := by sorry

lemma landsIn_basicOpen (h : LandsIn t U) (s : Γ(X, U)) :
    LandsIn t (X.basicOpen s) ↔ IsUnit (ofSection s A t) := by sorry

lemma ofSection_appTop (c : Γ(X, ⊤)) (A : CommRingCat) (t : Spec A ⟶ Y) :
    ofSection (p.appTop c) A t = ofSection c A (t ≫ p) := by sorry

lemma ofSection_ΓSpecIso_inv (φ : B ⟶ A) (r : B) :
    ofSection ((ΓSpecIso B).inv r) A (Spec.map φ) = φ r := by sorry

lemma ofSection_topIso_hom (c : Γ(U, ⊤)) (x : Spec A ⟶ U.toScheme) :
    ofSection (U.topIso.hom c) A (x ≫ U.ι) = ofSection c A x := by sorry

lemma exists_ofSection_glue (p : Y ⟶ X) [Flat p] [Surjective p] [QuasiCompact p]
    {V : κ → Y.Opens} (hV : IsOpenCover V) (f : κ → PointFn Y)
    (hf : ∀ a : κ, IsRegularOn (f a) (p ⁻¹ᵁ U ⊓ V a))
    (h : ∀ (a b : κ) (A : CommRingCat) (t s : Spec A ⟶ Y), t ≫ p = s ≫ p → LandsIn (t ≫ p) U →
      LandsIn t (V a) → LandsIn s (V b) → f a A t = f b A s) :
    ∃ s : Γ(X, U), ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) U → LandsIn t (V a) → ofSection s A (t ≫ p) = f a A t := by sorry

namespace IsRegularOn

lemma exists_ofSection (hf : f.IsRegularOn U) :
    ∃ s : Γ(X, U), ∀ (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t U → ofSection s A t = f A t := by sorry

lemma pull (hf : f.IsRegularOn U) : (f.pull p).IsRegularOn (p ⁻¹ᵁ U) := by sorry

lemma mono (hf : f.IsRegularOn U) {V : X.Opens} (h_le : V ≤ U) : f.IsRegularOn V := by sorry

lemma mul (hf : f.IsRegularOn U) {V : X.Opens} (hg : g.IsRegularOn V) :
    (f * g).IsRegularOn (U ⊓ V) := by sorry

lemma ext_of_dominant_of_isOpenCover (p : Y ⟶ X) [IsSchemeTheoreticallyDominant p]
    [QuasiCompact p] (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    {V : κ → Y.Opens} (hV : IsOpenCover V)
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (V a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t := by sorry

lemma ext_of_dominant (p : Y ⟶ X) (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    (M : LineBundle Y κ) [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (M.opens a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t := by sorry

end IsRegularOn

end PointFn

end PointFunctions

section PicardGroup

open CategoryTheory AlgebraicGeometry PointFn Ring LandsIn LineBundle

variable {X Y Z : Scheme} {ι κ : Type}
  {A : CommRingCat} {L : LineBundle X ι} {M : LineBundle X κ} {u s : ι → PointFn X}
  (K : LineBundle X ι) (p : Y ⟶ X) (q : Z ⟶ Y)

namespace LineBundle

lemma transition_mul_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : K.transition i j A t * K.transition j i A t = 1 := by sorry

lemma isUnit_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : IsUnit (K.transition i j A t) := by sorry

@[simp]
lemma pull_comp : K.pull (q ≫ p) = (K.pull p).pull q := by sorry

@[simp]
lemma pull_id : K.pull (𝟙 X) = K := by sorry

lemma exists_isSection_eq_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      M.IsSection r ∧
      (∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π) := by sorry

lemma IsSection.isFrame_of_eq_mul (p : Y ⟶ X) [Surjective p] {r : κ → PointFn X}
    (hr : M.IsSection r) {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull p).IsFrame u)
    (hs : L.IsFrame s)
    (h_eq : ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) (M.opens i) → LandsIn (t ≫ p) (L.opens a) →
        r i A (t ≫ p) = u (i, a) A t * s a A (t ≫ p)) :
    M.IsFrame r := by sorry

lemma exists_section_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      (M.IsSection r ∧ ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X),
        ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      (∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π)) ∧
      (((M.mul L.inv).pull π).IsFrame u → L.IsFrame s → M.IsFrame r) := by sorry

lemma exists_isFrame_of_fpqc (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : ι → PointFn Y} (hu : (L.pull π).IsFrame u)
    (h_fibre : ∀ (i : ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) (L.opens i) → u i B t = u i B t') :
    ∃ s : ι → PointFn X, L.IsFrame s := by sorry

lemma IsIsomorphic.refl : K.IsIsomorphic K := by sorry

lemma IsIsomorphic.exists_isFrame (h_iso : L.IsIsomorphic M)
    (h_frame : ∃ s : κ → PointFn X, M.IsFrame s) : ∃ r : ι → PointFn X, L.IsFrame r := by sorry

lemma IsSection.pull (hs : L.IsSection s) (p : Y ⟶ X) :
    (L.pull p).IsSection fun i : ι ↦ (s i).pull p := by sorry

lemma IsFrame.pull (hu : L.IsFrame u) (p : Y ⟶ X) :
    (L.pull p).IsFrame fun i : ι ↦ (u i).pull p := by sorry

lemma IsFrame.inv (hu : L.IsFrame u) :
    L.inv.IsFrame fun (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) ↦ inverse (u i A t) := by sorry

lemma IsFrame.mul (hu : L.IsFrame u) {v : κ → PointFn X} (hv : M.IsFrame v) :
    (L.mul M).IsFrame fun i : ι × κ ↦ u i.1 * v i.2 := by sorry

lemma IsFrame.comp_of_le (hu : L.IsFrame u) (e : κ → ι)
    (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X),
      LandsIn t (M.opens a) → LandsIn t (M.opens b) →
        M.transition a b A t = L.transition (e a) (e b) A t) :
    M.IsFrame (u ∘ e) := by sorry

lemma IsIsomorphic.mul {μ ν : Type} {N : LineBundle X μ} {P : LineBundle X ν}
    (hLM : L.IsIsomorphic M) (hNP : N.IsIsomorphic P) : (L.mul N).IsIsomorphic (M.mul P) := by sorry

lemma IsFrame.exists_eq_mul (hu : L.IsFrame u) (hs : L.IsSection s) :
    ∃ c : Γ(X, ⊤), ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      s i A t = (ofSection c * u i) A t := by sorry

end LineBundle

open Equiv IsIsomorphic Quotient

protected lemma LineBundle.IsIsomorphic.symm (h_iso : L.IsIsomorphic M) : M.IsIsomorphic L := by sorry

protected lemma LineBundle.IsIsomorphic.trans {μ : Type} {N : LineBundle X μ}
    (hLM : L.IsIsomorphic M) (hMN : M.IsIsomorphic N) : L.IsIsomorphic N := by sorry

def Pic (X : Scheme) : Type 1 :=
  Quotient (α := Σ ι : Type, LineBundle X ι)
    { r := fun L M ↦ L.2.IsIsomorphic M.2
      iseqv :=
        { refl := fun L ↦ IsIsomorphic.refl L.2
          symm := IsIsomorphic.symm
          trans := IsIsomorphic.trans } }

def LineBundle.picClass : Pic X := ⟦⟨ι, K⟩⟧

lemma LineBundle.picClass_eq_iff : L.picClass = M.picClass ↔ L.IsIsomorphic M := by sorry

lemma LineBundle.picClass_eq_of_le (e : κ → ι) (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (M.opens a) →
      M.transition a b A t = L.transition (e a) (e b) A t) :
    L.picClass = M.picClass := by sorry

lemma LineBundle.picClass_mul_assoc {μ : Type} (N : LineBundle X μ) :
    ((L.mul M).mul N).picClass = (L.mul (M.mul N)).picClass := by sorry

lemma LineBundle.picClass_mul_comm : (L.mul M).picClass = (M.mul L).picClass := by sorry

lemma LineBundle.picClass_mul_one : (L.mul one).picClass = L.picClass := by sorry

lemma LineBundle.picClass_mul_inv :
    (L.mul L.inv).picClass = (one : LineBundle X Unit).picClass := by sorry

instance : Add (Pic X) where
  add := Quotient.map₂ (fun L M ↦ ⟨L.fst × M.fst, L.snd.mul M.snd⟩)
    fun _ _ hL _ _ hM ↦ IsIsomorphic.mul hL hM

instance : Neg (Pic X) where
  neg := Quotient.map (fun L ↦ ⟨L.fst, L.snd.inv⟩) fun _ _ ⟨_, hu⟩ ↦ ⟨_, hu.inv⟩

instance : Zero (Pic X) where
  zero := one.picClass

instance : AddCommGroup (Pic X) where
  toAddGroup := AddGroup.ofRightAxioms
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ N ↦ picClass_mul_assoc N.2)
    (Quotient.ind fun _ ↦ picClass_mul_one) (Quotient.ind fun _ ↦ picClass_mul_inv)
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦ picClass_mul_comm

@[simp]
lemma LineBundle.picClass_mul : (L.mul M).picClass = L.picClass + M.picClass := by sorry

lemma LineBundle.picClass_one : (one : LineBundle X Unit).picClass = 0 := by sorry

lemma Pic.exists_picClass_eq (c : Pic X) : ∃ (ι : Type) (L : LineBundle X ι), L.picClass = c := by sorry

lemma LineBundle.exists_isFrame_of_picClass_eq_zero (h_zero : L.picClass = 0) :
    ∃ s : ι → PointFn X, L.IsFrame s := by sorry

namespace Pic

def pull : Pic X →+ Pic Y :=
  AddMonoidHom.mk' (Quotient.map (fun L ↦ ⟨L.fst, L.2.pull p⟩) fun _ _ ⟨_, h⟩ ↦ ⟨_, h.pull p⟩) <| by
    rintro ⟨L⟩ ⟨M⟩
    rfl

@[simp]
lemma pull_picClass : pull p K.picClass = (K.pull p).picClass := by sorry

lemma pull_comp (c : Pic X) : pull (q ≫ p) c = pull q (pull p c) := by sorry

@[simp]
lemma pull_id (c : Pic X) : pull (𝟙 X) c = c := by sorry

lemma eq_zero_of_isLocalRing (c : Pic (Spec A)) [IsLocalRing A] : c = 0 := by sorry

end Pic

end PicardGroup

end New

end
