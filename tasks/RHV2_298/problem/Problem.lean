import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies

namespace New

section MatchedPlacePairs

open Set Matrix RingHom Polynomial Gf Variety Module

variable {E E' n W : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] {σ : Gal(E'/E)} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [-simp] evalAt_apply in

lemma IsStep.isNormRoot_of_one_side {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ)
    {B : Set (FinPlace E')} {T : Set (FinPlace E)} (hB : B = placesAbove E' T)
    (hμ_loc : ∀ w ∈ T, ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) (hT : ∀ w ∈ T, star w ∉ T)
    {p : ℕ} {P z : (𝔸f E')[X]} [NeZero p]
    (hz : ∀ u : FinPlace E', u.below E ∉ T → z.map (evalAt u) = 1)
    (hP : ∀ u : FinPlace E', u.below E ∈ T →
      P.map (evalAt u) ∣ (twistedNorm (Polynomial.map (adeleMap σ)) p z).map (evalAt u) - X) :
    IsNormRoot n (adeleMap σ) p (idem B) (kerCompNorm E' μ) P z ∧
      ∀ γ a : Gf E' n, IsRootQuotient γ (idem B • z) a → ∀ u : FinPlace E', u.below E ∈ T →
        (a.atPlace u : Matrix n n (LocField u)) =
          aeval (γ.atPlace u : Matrix n n (LocField u)) (z.map (evalAt u)) := by sorry

lemma heckeSplit_comp_baseChangeGf (hu : u.IsSplit) (hw : (u.below E).IsSplit)
    (h_surj : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) {j : ℕ}
    {x : W} (hx : x ∈ sphericalAt π u)
    (h_fix : ∀ k ∈ supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
    heckeSplit (π.comp baseChangeGf) hw j x = heckeSplit π hu j x := by sorry

def IsHeckeStableAt (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) (w : FinPlace E)
    (u : FinPlace E') : Prop :=
  ∀ x ∈ St, ∀ (hw : w.IsSplit) (hu : u.IsSplit) (j : ℕ),
    (heckeSplit leftTranslation hw j x.1, heckeSplit leftTranslation hu j x.2) ∈ St

structure IsHeckeStableMatching (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) (S : Set (FinPlace E))
    (B : Subgroup (Gf E' n)) (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) : Prop where

  indicator_mem :
    ((B : Set (Gf E' n)).indicator 1 ∘ baseChangeGf, (B : Set (Gf E' n)).indicator 1) ∈ St

  isMatchingPairAbove : ∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2

  exists_isHeckeStableAt : ∀ w ∈ S, ∃ u : FinPlace E', u.below E = w ∧ IsHeckeStableAt St w u

variable (E) in

private noncomputable def belowPair (u : FinPlace E') : Sym2 (FinPlace E) :=
  s(u.below E, star (u.below E))

omit [CMType E'] in

lemma exists_places_above_one_side {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit) :
    ∃ V : Set (FinPlace E'),
      (∀ u ∈ V, u.below E ∈ S) ∧
      InjOn (FinPlace.below E) V ∧
      (∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V) ∧
      S.conjClosure = (FinPlace.below E '' V).conjClosure := by sorry

lemma atPlace_baseChangeGf_mem_localIntGL {v : FinPlace E'} (h_below : v.below E = u.below E)
    {g : Gf E n} (hg : (baseChangeGf g).atPlace v ∈ localIntGL n v) :
    (baseChangeGf g).atPlace u ∈ localIntGL n u := by sorry

omit [CMType E] in

lemma atPlace_iterate_galoisGf_mem_localIntGL (i : ℕ) {k : Gf E' n}
    (hk : k.atPlace (u.comap ↑(σ ^ i)) ∈ localIntGL n (u.comap ↑(σ ^ i))) :
    ((galoisGf σ)^[i] k).atPlace u ∈ localIntGL n u := by sorry

lemma locMap_surjective_of_comap_ne [IsGalois E E']
    (h_moved : ∀ g ≠ (1 : Gal(E'/E)), u.comap g ≠ u) :
    Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E))) := by sorry

variable (E) in

def otherConjugates (V : Set (FinPlace E')) : Set (FinPlace E') :=
  FinPlace.below E ⁻¹' FinPlace.below E '' V \ V

def IsBiInvariantAt (V : Set (FinPlace E')) (F : Gf E' n → ℂ) : Prop :=
  ∀ k ∈ localLevel n V, leftTranslation k F = F ∧ ∀ g : Gf E' n, F (g * k) = F g

variable (E n) in

noncomputable def biInvariantPairs (V : Set (FinPlace E')) :
    Set ((Gf E n → ℂ) × (Gf E' n → ℂ)) :=
  {(F ∘ baseChangeGf, indicator (localLevel n (otherConjugates E V)) 1 * F) |
    (F : Gf E' n → ℂ) (_ : IsBiInvariantAt V F)}

lemma mem_localLevel_placesAbove_image {V : Set (FinPlace E')} {g : Gf E' n} :
    g ∈ localLevel n (placesAbove E' (FinPlace.below E '' V)) ↔
      g ∈ localLevel n V ∧ g ∈ localLevel n (otherConjugates E V) := by sorry

lemma isMatchingPairAbove_of_mem_biInvariantPairs {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1)
    [hμ : IsStep E' μ] {V : Set (FinPlace E')} (h_matched : ∀ v ∈ V, IsMatched E' μ (v.below E))
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    {x : (Gf E n → ℂ) × (Gf E' n → ℂ)} (hx : x ∈ biInvariantPairs E n V) :
    IsMatchingPairAbove σ μ (FinPlace.below E '' V)
      (localLevel n (placesAbove E' (FinPlace.below E '' V))) x.1 x.2 := by sorry

lemma isHeckeStableAt_biInvariantPairs {V : Set (FinPlace E')}
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    (hu_conj : u ∈ V.conjClosure)
    (h_onto : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) :
    IsHeckeStableAt (biInvariantPairs E n V) (u.below E) u := by sorry

lemma exists_isHeckeStableMatching {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1) [hμ : IsStep E' μ]
    {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit)
    (h_matched : ∀ w ∈ S, IsMatched E' μ w) :
    ∃ St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ)),
      IsHeckeStableMatching σ μ S (localLevel n (placesAbove E' S)) St := by sorry

end MatchedPlacePairs

end New
