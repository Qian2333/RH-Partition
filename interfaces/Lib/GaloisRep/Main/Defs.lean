import Lib.ClassField.Global.Chebotarev
import Lib.Weil.Unramified.SplitHecke

noncomputable section

section FormDefs

open NumberField Polynomial Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

variable (E) in

abbrev Weight : Type := (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)

def heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((-1) ^ j * q ^ j.choose 2 * t j) * X ^ (N - j)

def HasHeckePolyAt (w : FinPlace E) (hw : star w ≠ w) (P : ℂ[X]) : Prop :=
  f ∈ levelSpace (rightRegular ℂ (Gf E n) (M → ℂ)) (maxCompactAt n w) ∧
  ∃ t : ℕ → ℂ,
    P = heckePoly w.q (Fintype.card n) t ∧
      ∀ j : ℕ, heckeSplit (rightRegular ℂ (Gf E n) (M → ℂ)) hw j f = t j • f

def IsEigenform (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  ∀ᶠ w : FinPlace E in Filter.cofinite, w.q.Prime → ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (P w)

def IsSphericalOff (S : Finset (FinPlace E)) (f : Gf E n → M → ℂ) (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  (∀ k ∈ stdLevel E n ⊓ Gf.trivialOn n S, rightRegular ℂ (Gf E n) (M → ℂ) k f = f) ∧
  ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ S → star w ∉ S → HasHeckePolyAt f w hw (P w)

def HasLabel (Ξ : GL n (ResField w) → ℂ) : Prop :=
  (∀ k : intGL n Valued.v.integer, reduceGL k = 1 →
    rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f = f) ∧
  ∑ᶠ x : GL n (ResField w),
    star (Ξ x) •
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw (surjInv reduceGL_surjective x).val) f ≠ 0

open scoped Classical in

def jumps {E : Type} [Field E] [CMType E] (κ : Weight E) (N : ℕ) (σ : E →+* ℂ) : Multiset ℤ :=
  (Multiset.range N).map fun j ↦
    let u : ℤ :=
      κ.2 (InfinitePlace.mk σ) + ∑ h ∈ Finset.Ioo j N, κ.1 (InfinitePlace.mk σ) h + (N - 1 - j)
    (if σ = Φ (InfinitePlace.mk σ) then N - 1 - u else u)

end New

end FormDefs

section HeckePolyMonic

open Polynomial Finset

variable {E n : Type} {M : Type} [Field E] [New.CMType E] [Fintype n]

@[simp]
lemma New.coeff_heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) (j : ℕ) :
    (heckePoly q N t).coeff j =
      (if j ≤ N then (-1) ^ (N - j) * q ^ (N - j).choose 2 else 0 : ℤ) * t (N - j) := by sorry

lemma New.HasHeckePolyAt.isMonicOfDegree [DecidableEq n] {f : Gf E n → M → ℂ} (hf : f ≠ 0)
    {w : FinPlace E} {hw : star w ≠ w} {P : ℂ[X]} (hP : HasHeckePolyAt f w hw P) :
    P.IsMonicOfDegree (Fintype.card n) := by sorry

lemma New.Weight.nodup_jumps {E : Type} [Field E] [CMType E] (κ : Weight E) (N : ℕ) (σ : E →+* ℂ) :
    (jumps κ N σ).Nodup := by sorry

end HeckePolyMonic

section FrobeniusFilter

open Filter Topology

namespace New

variable (E : Type) [Field E] [EmbeddedNumberField E]

structure FrobeniusDatum where

  place : FinPlace E

  valuationSubring : ClosurePlace

  frob : Gal(Ω/E)

  prime_q : place.q.Prime

  isPlaceOver : IsPlaceOver valuationSubring place

  isFrob_inv : IsFrob valuationSubring place.q frob⁻¹

def mostFrobenii : Filter (FrobeniusDatum E) where
  sets :=
    {X : Set (FrobeniusDatum E) |
      ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty → ∃ O ⊆ V,
        IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w : FinPlace E in cofinite,
          ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
            (hs : IsFrob A w.q s⁻¹),
          s ∈ O →
          ⟨w, A, s, hp, hA, hs⟩ ∈ X}
  univ_sets V hV hV_ne := ⟨V, subset_rfl, hV, hV_ne, by simp⟩
  sets_of_superset hX hXY V hV hV_ne := by
    obtain ⟨O, hOV, hO, hO_ne, h_ev⟩ := hX V hV hV_ne
    exact ⟨O, hOV, hO, hO_ne, h_ev.mono fun w hw A s hp hA hs hsO ↦ hXY (hw A s hp hA hs hsO)⟩
  inter_sets hX hY V hV hV_ne := by

    obtain ⟨O, hOV, hO, hO_ne, hX_ev⟩ := hX V hV hV_ne
    obtain ⟨O', hO'O, hO', hO'_ne, hY_ev⟩ := hY O hO hO_ne
    refine ⟨O', hO'O.trans hOV, hO', hO'_ne, ?_⟩
    filter_upwards [hX_ev, hY_ev] with w hwX hwY A s hp hA hs hsO'
    exact ⟨hwX A s hp hA hs (hO'O hsO'), hwY A s hp hA hs hsO'⟩

noncomputable abbrev mostFrobeniiAt (g : Gal(Ω/E)) : Filter (FrobeniusDatum E) :=
  mostFrobenii E ⊓ comap (fun x : FrobeniusDatum E ↦ x.frob) (𝓝 g)

variable {E}

lemma tendsto_mostFrobeniiAt {X : Type*} {g : Gal(Ω/E)} [TopologicalSpace X] (f : Gal(Ω/E) → X)
    (hf : Continuous f := by fun_prop) :
    Tendsto (fun x : FrobeniusDatum E ↦ f x.frob) (mostFrobeniiAt E g) (𝓝 (f g)) := by sorry

lemma tendsto_place_mostFrobenii :
    Tendsto (fun x : FrobeniusDatum E ↦ x.place) (mostFrobenii E) cofinite := by sorry

lemma eventually_mostFrobenii {p : FinPlace E → Prop} {q : FrobeniusDatum E → Prop}
    (hp : ∀ᶠ w : FinPlace E in cofinite, p w) (h_imp : ∀ x : FrobeniusDatum E, p x.place → q x) :
    ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, q x := by sorry

lemma eventually_mostFrobenii_of_isOpenEmbedding {F : Type} [Field F] [EmbeddedNumberField F]
    {φ : Gal(Ω/E) → Gal(Ω/F)}
    (hφ : IsOpenEmbedding φ) (π : FinPlace E → FinPlace F) {X : Set (FrobeniusDatum E)}
    (hX : X ∈ mostFrobenii E) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ x : FrobeniusDatum E, π x.place = y.place → φ x.frob = y.frob → x ∈ X := by sorry

lemma dense_of_mostFrobenii {p : Gal(Ω/E) → Prop}
    (h : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, p x.frob) :
    Dense {s : Gal(Ω/E) | p s} := by sorry

instance {g : Gal(Ω/E)} : NeBot (mostFrobeniiAt E g) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.GaloisRep.Main.Defs.1626025778._hygCtx._hyg.3", "inst._@.Lib.GaloisRep.Main.Defs.1626025778._hygCtx._hyg.6", "g"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end FrobeniusFilter

end
