import Lib.Shimura.HeckeTower.HeckeData
import Lib.Weil.Unramified.SplitHecke

section StepDefs

open NumberField

namespace New

variable {E : Type}
  (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Algebra E E']
  (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

class IsStep [IsCMField E'] extends HasPrimitiveRoot5040 E, IsGalois E E',
  Fact (Module.finrank E E').Prime where

  isOpen_ker : μ.ker.IsOpen

  apply_principal (x : Eˣ) : μ (principalIdele x) = 1

  apply_norm_eq_one_iff (z : (𝔸f E)ˣ) :
      μ (z * star z) = 1 ↔
        ∃ (x : Eˣ) (y : (𝔸f E')ˣ), z = principalIdele x * Units.map (adeleNorm E E') y

  exists_trace_eq_one : ∃ c : 𝓞 E', Algebra.trace E E' c = 1

class CMTypeOver (K L : Type*) [Field K] [Field L] [Algebra K L]
    [PlaceEmbedding K] extends CMType L where

  eq_chosen_iff (σ : L →+* ℂ) :
      σ = Φ (InfinitePlace.mk σ) ↔
        σ.comp (algebraMap K L) = New.Φ (InfinitePlace.comap (InfinitePlace.mk σ) (algebraMap K L))

noncomputable abbrev kerCompNorm : Subgroup (𝔸f E')ˣ := (μ.comp (Units.map (adeleNorm E E'))).ker

def IsMatched (w : FinPlace E) : Prop :=

  (∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) ∧

  ∀ u : FinPlace E', u.below E = w → u.q = w.q ∧ ∀ σ ≠ (1 : Gal(E'/E)), u.comap σ ≠ u

end New

end StepDefs

namespace New

section BaseChangePlaces

open Matrix Valued Module Gf IsGalois

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'}
  (S : Set (FinPlace E)) (g : Gf E n)

variable (E') in

def placesAbove : Set (FinPlace E') := FinPlace.below (L := E') E ⁻¹' S.conjClosure

omit [CMType E] in

lemma atPlace_galoisGf (g : Gf E' n) {v : FinPlace E'} h :
    (galoisGf σ g).atPlace u = .map (locMap σ h) (g.atPlace v) := by sorry

abbrev IsMatchingPairAbove :
    Subgroup (U (1 : Matrix n n (𝔸f E'))) → (Gf E n → ℂ) → (U (1 : Matrix n n (𝔸f E')) → ℂ) →
      Prop :=
  IsMatchingPair (adeleMap_star σ) (finrank E E') (idem (placesAbove E' S)) (kerCompNorm E' μ)
    (baseChangeGf : Gf E n → Gf E' n)

lemma continuous_baseChangeGf : Continuous (baseChangeGf : Gf E n → Gf E' n) := by sorry

lemma atPlace_baseChangeGf :
    (baseChangeGf g).atPlace u =
      GeneralLinearGroup.map (locMap (algebraMap E E') rfl) (g.atPlace (u.below E)) := by sorry

lemma atPlace_sub_one_apply (i j : n) : ((g.atPlace w).val - 1) i j = (g.val.val - 1) i j w := by sorry

variable {σ μ S g}

@[simp]
lemma star_mem_placesAbove : star u ∈ placesAbove E' S ↔ u ∈ placesAbove E' S := by sorry

omit [Algebra E E'] in

lemma map_locMap_mem_intGL_iff {f : E →+* E'} (h : u.comap f = w)
    {g : GL n (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)} :
    .map (locMap f h) g ∈ intGL n v.integer ↔ g ∈ intGL n v.integer := by sorry

lemma baseChangeGf_mem_stdLevel : baseChangeGf g ∈ stdLevel E' n ↔ g ∈ stdLevel E n := by sorry

lemma baseChangeGf_mem_supportedOn :
    g ∈ supportedOn n S → baseChangeGf g ∈ supportedOn n (placesAbove E' S) := by sorry

lemma idem_smul_eq_iff_mem_trivialOn : idem S • g.val.val = idem S • 1 ↔ g ∈ trivialOn n S := by sorry

lemma trivialOn_le_localLevel {K : (w : FinPlace E) → Subgroup (GL n (LocField w))} :
    trivialOn n S ≤ localLevel n S K := by sorry

lemma adeleMap_idem_placesAbove :
    adeleMap σ (idem (placesAbove E' S)) = idem (placesAbove E' S) := by sorry

lemma IsStep.isClopen_kerCompNorm (hμ : IsStep E' μ) : IsClopen (kerCompNorm E' μ).carrier := by sorry

lemma IsStep.exists_gal_ne_one (hμ : IsStep E' μ) : ∃ σ : Gal(E'/E), σ ≠ 1 := by sorry

lemma adeleMap_pow_finrank_eq_one [IsGalois E E'] :
    adeleMap (σ : E' →+* E') ^ finrank E E' = 1 := by sorry

end BaseChangePlaces

section HeckeOperatorOfFunction

open Set Variety

variable {G G' W : Type*} [Group G] [Group G'] [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ G W) (K : Subgroup G) {J : Subgroup G'} {f : G → ℂ} {F : G' → ℂ}
  (T : Module.End ℂ (levelSpace π K))

def Variety.leftTranslation : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x ↦ g⁻¹ * x
  map_one' := by aesop
  map_mul' := by aesop (add simp mul_assoc)

def IsOperatorOf (f : G → ℂ) : Prop :=
  ∃ a : MonoidAlgebra ℂ G,
    (f = fun g : G ↦ cosetFn K a g) ∧ ∀ v : ↥(levelSpace π K), T v = π.asAlgebraHom a v

variable {π K T}

lemma indicator_subgroup_mul_left {k g : G} :
    k ∈ K → indicator K 1 (k * g) = (indicator K 1 g : ℂ) := by sorry

lemma IsOperatorOf.heckeFun_mul {φ : G → ℂ} {a : G' →* G}
    {s : ∀ x ∈ levelSpace π K, (heckeFun (MonoidHom.comp π a) J F) x ∈ levelSpace π K}
    (hF : HasFiniteCosets J F) (hφ : φ = heckeFun (leftTranslation.comp a) J F f)
    (hTf : IsOperatorOf π K T f) :
    IsOperatorOf π K ((heckeFun (π.comp a) J F).restrict s * T) φ := by sorry

end HeckeOperatorOfFunction

section BaseChangeHeckeFamily

open LinearMap Gf Set Variety

variable {E E' n W A : Type*} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W}
  {S T : Set (FinPlace E)} (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) [Group A] (a : A →* Gf E n)
  (r : Gf E n →* A)

def IsLocalRetraction (S : Set (FinPlace E)) : Prop :=
  (∀ g : A, a g ∈ supportedOn n S) ∧ (∀ g : A, r (a g) = g) ∧ r.ker = trivialOn n S

section LocalOperators

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

def HeckeCommute (L : Subgroup G) (φ ψ : G → ℂ) : Prop :=
  ∀ x ∈ levelSpace ρ L, heckeFun ρ L φ (heckeFun ρ L ψ x) = heckeFun ρ L ψ (heckeFun ρ L φ x)

@[simp]
lemma heckeCommute_self (L : Subgroup G) (φ : G → ℂ) : HeckeCommute ρ L φ φ := by sorry

def IsHeckeProduct (L : Subgroup G) (φ ψ χ : G → ℂ) : Prop :=
  ∀ x ∈ levelSpace ρ L, heckeFun ρ L φ (heckeFun ρ L ψ x) = heckeFun ρ L χ x

end LocalOperators

section Family

variable (π) (L : Subgroup (Gf E n)) (L₀ : Subgroup A) (B C : Subgroup (Gf E n)) {J X : Type*}
  (F : J → A → ℂ) {u : X → FinPlace E} (hu : ∀ x : X, (u x).IsSplit)

noncomputable abbrev heckeFamily : J ⊕ X × ℕ → Module.End ℂ W :=
  Sum.elim (fun j : J ↦ heckeFun (π.comp a) L₀ (F j)) fun x : X × ℕ ↦ heckeSplit π (hu x.1) x.2

variable (S) in

structure IsCommutingHeckeFamily : Prop where

  levelSpace_eq : levelSpace π L = levelSpace (π.comp a) L₀ ⊓ levelSpace π (trivialOn n S ⊓ L)

  apply_mem (g : A) :
    ∀ v ∈ levelSpace π (trivialOn n S ⊓ L), π (a g) v ∈ levelSpace π (trivialOn n S ⊓ L)

  commute_heckeSplit (g : A) (x : X) (i : ℕ) : Commute (heckeSplit π (hu x) i) (π (a g))

  heckeFamily_mem (i : J ⊕ X × ℕ) :
    ∀ v ∈ levelSpace π L, heckeFamily π a L₀ F hu i v ∈ levelSpace π L

  commute_restrict (i j : J ⊕ X × ℕ) :
    Commute ((heckeFamily π a L₀ F hu i).restrict (heckeFamily_mem i))
      ((heckeFamily π a L₀ F hu j).restrict (heckeFamily_mem j))

structure IsHeckeFunctionRelation (family : J ⊕ X × ℕ → Module.End ℂ (levelSpace π L))
    (R : J → Module.End ℂ (levelSpace π L) → (Gf E n → ℂ) → Prop) : Prop where

  base (k : J) : R k (family (.inl k)) (indicator B 1)

  isOperatorOf {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ) :
    IsOperatorOf π L t (F k ∘ r * (φ * indicator C 1))

  local_mul {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ) {i j : J}
    (h_prod : IsHeckeProduct (π.comp a) L₀ (F i) (F k) (F j)) : R j (family (.inl i) * t) φ

  spherical_mul {k : J} {t : Module.End ℂ (levelSpace π L)} {φ : Gf E n → ℂ} (h : R k t φ)
    (x : X) (i : ℕ) (hx : supportedOn n {u x} ≤ C) :
    R k (family (.inr (x, i)) * t) (heckeSplit leftTranslation (hu x) i φ)

variable {π L₀ B C F}

lemma isCommutingHeckeFamily_of_isLocalRetraction {N : Subgroup (Gf E n)}
    (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ N) (hK : L ≤ stdLevel E n) (h_local : ∀ g : A, a g ∈ N)
    (hF : ∀ j : J, IsHeckeFunction L₀ (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L₀ (F i) (F j))
    (h_off : ∀ x : X, u x ∉ S.conjClosure) (h_max : ∀ x : X, maxCompactAt n (u x) ≤ L) :
    IsCommutingHeckeFamily π S a L L₀ F hu := by sorry

lemma exists_isHeckeFunctionRelation (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ (B ⊓ C)) (hK : L ≤ stdLevel E n) (h_local : ∀ g : A, a g ∈ B ⊓ C)
    (hF : ∀ j : J, IsHeckeFunction L₀ (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L₀ (F i) (F j))
    (h_off : ∀ x : X, u x ∉ S.conjClosure) (h_max : ∀ x : X, maxCompactAt n (u x) ≤ L) :
    ∃ h : IsCommutingHeckeFamily π S a L L₀ F hu,
      ∃ R : J → Module.End ℂ (levelSpace π L) → (Gf E n → ℂ) → Prop,
        IsHeckeFunctionRelation π a r L L₀ B C F hu
          (fun i : J ⊕ X × ℕ ↦ (heckeFamily π a L₀ F hu i).restrict (h.heckeFamily_mem i)) R := by sorry

end Family

lemma isLocalRetraction_ofSplitPlace (n : Type*) [Fintype n] [DecidableEq n] {w : FinPlace E}
    {u : FinPlace E'} (h_unique : ∀ v : FinPlace E', v.below E = w ↔ v = u) (hu : u.IsSplit)
    (hw : w.IsSplit) :

    IsLocalRetraction (n := n) (ofSplitPlace hw) (atPlace w) {w} ∧
    IsLocalRetraction (n := n) (ofSplitPlace hu) (atPlace u) (placesAbove E' {w}) ∧

    localLevel n (placesAbove E' {w}) = (intGL n Valued.v.integer).comap (atPlace u) := by sorry

lemma Gf.supportedOn_le_trivialOn (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) :
    supportedOn n S ≤ trivialOn n T := by sorry

lemma exists_remaining_places (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S)
    {K : (w : FinPlace E') → Subgroup (GL n (LocField w))}
    (h_max : ∀ x : T, ∀ u ∈ placesAbove E' {x.val}, K u = localIntGL n u) :
    ∃ Y : Set (FinPlace E),

      idem (placesAbove E' T) * idem (placesAbove E' Y) = 0 ∧

      supportedOn n (placesAbove E' T) ≤ localLevel n (placesAbove E' Y) K ∧

      placesAbove E' (T ∪ Y) = (placesAbove E' S)ᶜ ∧
      idem (placesAbove E' T) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' S) ∧

      localLevel n (placesAbove E' S)ᶜ K =
        localLevel n (placesAbove E' T) ⊓ localLevel n (placesAbove E' Y) K := by sorry

end BaseChangeHeckeFamily

end New
