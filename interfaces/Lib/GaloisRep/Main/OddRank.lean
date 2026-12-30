import Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
import Lib.GaloisRep.Main.SplitCase

namespace New

open NumberField Subgroup GaloisRep QZChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n M M' : Type} [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {χ : QZChar Gal(Ω/E)} {f : Gf E n → M → ℂ} {f' : Gf (stepField χ) n → M' → ℂ}
  {S : Set (FinPlace E)} {P : FinPlace E → Polynomial ℂ}
  {P' : FinPlace (stepField χ) → Polynomial ℂ} {r' : GalRep ℓ (stepField χ) n}

noncomputable abbrev QZChar.stepKer (χ : QZChar Gal(Ω/E)) : Subgroup Gal(Ω/E) :=
  ker (symmetrise χ) ⊓ ker χ

lemma QZChar.isOpen_stepKer (χ : QZChar Gal(Ω/E)) : (stepKer χ).IsOpen := by sorry

lemma QZChar.stepKer_le_fixingSubgroup (χ : QZChar Gal(Ω/E)) :
    stepKer χ ≤ (stepField χ).fixingSubgroup := by sorry

noncomputable def QZChar.stepKerInclusion (χ : QZChar Gal(Ω/E)) :
    stepKer χ →* Gal(Ω/stepField χ) :=
  (stepField χ).fixingSubgroupEquiv.toMonoidHom.comp (inclusion (stepKer_le_fixingSubgroup χ))

structure GaloisRep.DescendsAt (χ : QZChar Gal(Ω/E)) (r' : GalRep ℓ (stepField χ) n)
    (r : GalRep ℓ E n) (A : ClosurePlace) : Prop where

  isFiniteTypeAt (h : IsFiniteTypeAt r' A) : IsFiniteTypeAt r A

  hasJumpsAt {κ : Weight E} (m : ℕ) (h : HasJumpsAt r' A (jumps κ.baseChange m)) :
    HasJumpsAt r A (jumps κ m)

  polyKillsAt (s : stepKer χ) (Q : Polynomial (PadicAlgCl ℓ))
    (h : PolyKillsAt r' A (stepKerInclusion χ s) Q) : PolyKillsAt r A s.val Q

lemma IsPlaceOver.isMatched_of_decompGroup_le {A : ClosurePlace} {w : FinPlace E}
    (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ) :
    IsMatched (stepField χ) (ideleChar χ) w := by sorry

lemma IsWeakBaseChange.hasHeckePolyAt_of_decompGroup_le
    (hs : IsWeakBaseChange (ideleChar χ) S f f') {w : FinPlace E} (h_off : w ∉ S.conjClosure)
    {A : ClosurePlace} (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ)
    {u : FinPlace (stepField χ)} (h_below : u.below E = w)
    {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) :
    u.q = w.q ∧ ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu Q := by sorry

lemma HasHeckePolyAt.unique (hf : f ≠ 0) {w : FinPlace E} {hw hw' : w.IsSplit}
    {Q Q' : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) (hQ' : HasHeckePolyAt f w hw' Q') :
    Q = Q' := by sorry

lemma IsWeakBaseChange.attached_comp_stepKerInclusion
    (hs : IsWeakBaseChange (ideleChar χ) S f f') (hr' : Attached P' r') (he' : IsEigenform f' P')
    (he : IsEigenform f P) :
    Attached P (r'.comp (stepKerInclusion χ)) (stepKer χ).subtype := by sorry

lemma IsWeakBaseChange.descendsAt (hs : IsWeakBaseChange (ideleChar χ) S f f')
    (hr' : Attached P' r') (he' : IsEigenform f' P') (he : IsEigenform f P) {r : GalRep ℓ E n}
    (hr : Attached P r) (A : ClosurePlace) :
    DescendsAt χ r' r A := by sorry

lemma IsWeakBaseChange.isCompatibleAt_of_attached {κ : Weight E} {a : ℕ}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {f' : Gf (stepField χ) n → WeylIndex n κ.baseChange.1 → ℂ}
    (hs : IsWeakBaseChange (ideleChar χ) S f f') (hr' : Attached P' r')
    (he' : IsEigenform f' P') (he : IsEigenform f P) {r : GalRep ℓ E n} (hr : Attached P r)
    {w : FinPlace E} (h_off : w ∉ S.conjClosure) {A : ClosurePlace} (hA : IsPlaceOver A w)
    (h_ine : inertiaGroup Gal(Ω/E) A ≤ stepKer χ)
    (h_dec : w.IsSplit → decompGroup Gal(Ω/E) A ≤ stepKer χ) {u : FinPlace (stepField χ)}
    (h_below : u.below E = w) (h_compat : IsCompatibleAt f' a u r' A) :
    IsCompatibleAt f a w r A := by sorry

end New

section QuadraticDescent

open NumberField Ideal Subgroup Module.End New.QZChar

lemma New.GaloisRep.exists_weak_baseChange {E E' n : Type} [Field E] [CMType E] [Field E']
    [Algebra E E'] [CMTypeOver E E'] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E']
    {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep (E := E) E' μ) {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ) (hf_ne : f ≠ 0) :
    ∃ (F : (stdSpace E' n).forms κ.baseChange) (P' : FinPlace E' → Polynomial ℂ),
      IsEigenform F.val P' ∧ IsWeakBaseChange μ ∅ f F.val := by sorry

lemma New.GaloisRep.isStepUnramifiedAt_of_decompGroup_le {E : Type} [Field E]
    [EmbeddedNumberField E] [CMType E]
    {χ : QZChar Gal(Ω/E)} (h_step : IsStep (stepField χ) (ideleChar χ))
    {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x)
    (h_dec : decompGroup Gal(Ω/E) A ≤ QZChar.ker (symmetrise χ))
    (h_inertia : inertiaGroup Gal(Ω/E) A ≤ QZChar.ker χ) :
    IsStepUnramifiedAt (stepField χ) (ideleChar χ) x := by sorry

lemma New.GaloisRep.exists_attached_of_open_subgroups {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E n : Type} [Field E] [EmbeddedNumberField E] [CMType E] [Fintype n] [DecidableEq n]
    {P : FinPlace E → Polynomial ℂ} {N₀ : Subgroup Gal(Ω/E)} [N₀.Normal]
    {ρ₀ : N₀ →* GL n (PadicAlgCl ℓ)} (hρ₀ : Attached P ρ₀ N₀.subtype)
    {N : ℕ → Subgroup Gal(Ω/E)} [∀ T : ℕ, (N T).Normal] (N_open : ∀ T : ℕ, (N T).IsOpen)
    {ρ : (T : ℕ) → N T →* GL n (PadicAlgCl ℓ)} (hρ : ∀ T : ℕ, Attached P (ρ T) (N T).subtype)
    {I : Set Gal(Ω/E)}
    (h_gen : ∀ H : Subgroup Gal(Ω/E), I ⊆ H → ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Gal(Ω/E)) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ (y : FinPlace E) (A : ClosurePlace) (s : Gal(Ω/E)),
      y.q.Prime → IsPlaceOver A y → IsFrob A y.q s → ∃ T : ℕ, s ∈ N T) :
    ∃ R : GalRep ℓ E n, Attached P R := by sorry

open scoped Pointwise in

lemma New.GaloisRep.sphericalCompat_of_odd {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] [CMType E] [HasPrimitiveRoot5040 E] {a : ℕ} (ha : Odd a)
    (w : FinPlace E) :
    SphericalCompat (ℓ := ℓ) E (Fin a) a w := by sorry

end QuadraticDescent
