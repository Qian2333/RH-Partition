import Lib.GaloisRep.BaseChange.CongruenceLevelMatching
import Lib.GaloisRep.BaseChange.StepMatchingPairs
import Lib.GaloisRep.BaseChange.TwistedTraceIdentity

namespace New

open NumberField Filter Module End Gf Submodule Set

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E']
  [Fintype n] [DecidableEq n]

def IsWeakBaseChange (μ : (𝔸f E)ˣ →* ℂˣ) {M M' : Type} (Z : Set (FinPlace E))
    (f : Gf E n → M → ℂ) (f' : Gf E' n → M' → ℂ) : Prop :=
  Z.Finite ∧ ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ u : FinPlace E', u.below E = w →
    (IsStepUnramifiedAt E' μ w → f ∈ sphericalAt (rightRegular ℂ (Gf E n) (M → ℂ)) w →
      f' ∈ sphericalAt (rightRegular ℂ (Gf E' n) (M' → ℂ)) u) ∧
    (IsMatched E' μ w → ∀ (hw : w.IsSplit) (P : Polynomial ℂ), HasHeckePolyAt f w hw P →
      ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu P)

def IsLocalMatching (μ : (𝔸f E)ˣ →* ℂˣ) (Z : Set (FinPlace E)) {G G' J : Type*} [Group G]
    [Group G'] (a : G →* Gf E n) (a' : G' →* Gf E' n) (L : Subgroup G) (L' : Subgroup G')
    (P : Set J) (F : J → G → ℂ) (F' : J → G' → ℂ) : Prop :=
  ∃ σ ≠ (1 : Gal(E'/E)), ∃ (r : Gf E n →* G) (r' : Gf E' n →* G'),
    ((∀ j : J, IsHeckeFunction L (F j) ∧ IsHeckeFunction L' (F' j)) ∧
      IsLocalRetraction a r Z ∧
      IsLocalRetraction a' r' (placesAbove E' Z) ∧
      Z.Finite ∧
      ∀ k : Gf E' n, r' (galoisGf σ k) ∈ L' ↔ r' k ∈ L') ∧
    (L'.comap r').comap baseChangeGf = L.comap r ∧
    (L'.comap r').IsOpen ∧
    ∃ K ∈ Icc (L'.comap r') (localLevel n (placesAbove E' Z)),
      CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ) ∧
      P ⊆ {j : J | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')}

variable {μ : (𝔸f E)ˣ →* ℂˣ}

lemma isLocalMatching_empty [hμ : IsStep (E := E) E' μ] :
    IsLocalMatching μ ∅ (1 : Unit →* Gf E n) (1 : Unit →* Gf E' n) ⊤ ⊤ {()} 1 1 := by sorry

lemma exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit {σ : Gal(E'/E)} {S : Set (FinPlace E')}
    {K N : Subgroup (Gf E' n)}
    {q : ℕ} (S_σ : ∀ w : FinPlace E', w.comap σ ∈ S ↔ w ∈ S) (hK : trivialOn n S ≤ K)
    (hN : trivialOn n Sᶜ ≤ N) (K_coh : CocyclesSplit q (idem S) K (galoisGf σ))
    (N_coh : CocyclesSplit q (idem Sᶜ) N (galoisGf σ)) (s : Gf E' n) (hs : s ∈ K ⊓ N)
    (hs_norm : twistedNorm (galoisGf σ) q s = 1) : ∃ t ∈ K ⊓ N, galoisGf σ t = s⁻¹ * t := by sorry

lemma map_heckeSplit_comap {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {σ : Gal(E'/E)} {t : End ℂ W}
    (ht : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x)) {u : FinPlace E'}
    (hσu : (u.comap σ).IsSplit) (hu : u.IsSplit) (j : ℕ) {x : W} (hx : t x ∈ sphericalAt π u) :
    t (heckeSplit π hσu j x) = heckeSplit π hu j (t x) := by sorry

section LocalOperators

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

noncomputable def heckeGenEigenspace (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) :
    Submodule ℂ M :=
  levelSpace ρ L ⊓ ⨅ i : ι, (heckeFun ρ L (F i)).maxGenEigenspace (θ i)

@[simp]
lemma mem_heckeGenEigenspace {ρ : Representation ℂ G M} {L : Subgroup G} {F : ι → G → ℂ}
    {θ : ι → ℂ} {x : M} :
    x ∈ heckeGenEigenspace ρ L F θ ↔
      x ∈ levelSpace ρ L ∧ ∀ i : ι, x ∈ (heckeFun ρ L (F i)).maxGenEigenspace (θ i) := by sorry

def HasNonzeroTraceAround (T : Module.End ℂ M) (Y : Submodule ℂ M) (f : M) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite ℂ ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      (T.restrict h_maps).trace ℂ ↥(Y ⊓ W.toSubmodule) ≠ 0

structure IsHeckeEigenvector (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) (g : M) : Prop where

  mem_levelSpace : g ∈ levelSpace ρ L

  heckeFun_apply (i : ι) : heckeFun ρ L (F i) g = θ i • g

end LocalOperators

noncomputable abbrev localFormTranslation (κ : Weight E) {G : Type*} [Group G]
    (a : G →* Gf E n) : Representation ℂ G ((stdSpace E n).forms κ) :=
  ((stdSpace E n).formTranslation κ).comp a

lemma inf_supportedOn_le_inf_localLevel {Z : Set (FinPlace E)} {M : Subgroup (Gf E' n)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hM : trivialOn n (placesAbove E' Z) ≤ M) {w : FinPlace E} (hw : w ∉ Z.conjClosure)
    (hm : ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) :
    stdLevel E' n ⊓ supportedOn n S ≤ M ⊓ localLevel n (placesAbove E' Z)ᶜ m := by sorry

lemma exists_isEigenform_of_hasHeckePolyAt [HasPrimitiveRoot5040 E] {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf E n → M → ℂ} (hf : f ≠ 0) {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : ∀ᶠ w : FinPlace E in cofinite, w ∉ S)
    (h_poly : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → maxCompactAt n w ≤ H →
      ∃ P : Polynomial ℂ, HasHeckePolyAt f w hw P) :
    ∃ P : FinPlace E → Polynomial ℂ, IsEigenform f P := by sorry

lemma baseChangeGf_mem_localLevel_univ {Z : Set (FinPlace E)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))} {g : Gf E n} (g_off : g ∈ trivialOn n Z)
    (g_level : baseChangeGf g ∈ localLevel n (placesAbove E' Z)ᶜ m) :
    baseChangeGf g ∈ localLevel n univ m := by sorry

lemma IsMatchingPairAbove.mul_mul {σ : Gal(E'/E)} {Z X Y : Set (FinPlace E)}
    {K B C : Subgroup (Gf E' n)} {f₁ f₂ f₃ : Gf E n → ℂ} {φ₁ φ₂ φ₃ : Gf E' n → ℂ}
    (pair_Z : IsMatchingPairAbove σ μ Z K f₁ φ₁) (pair_X : IsMatchingPairAbove σ μ X B f₂ φ₂)
    (pair_Y : IsMatchingPairAbove σ μ Y C f₃ φ₃)
    (idem_mul : idem (placesAbove E' X) * idem (placesAbove E' Y) = 0)
    (idem_add : idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z)) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf (K ⊓ (B ⊓ C))
      (f₁ * (f₂ * f₃)) (φ₁ * (φ₂ * φ₃)) := by sorry

lemma IsMatched.isStepUnramifiedAt [hμ : IsStep (E := E) E' μ]
    {w : FinPlace E} (hw : IsMatched E' μ w) :
    IsStepUnramifiedAt E' μ w := by sorry

lemma FinPlace.induction_on_comap [IsGalois E E'] [Fact (finrank E E').Prime] {σ : Gal(E'/E)}
    (hσ : σ ≠ 1) {p : FinPlace E' → Prop} (h_comap : ∀ u : FinPlace E', p u → p (u.comap σ))
    {u v : FinPlace E'} (h_below : v.below E = u.below E) (hv : p v) : p u := by sorry

lemma trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround {W A : Type*}
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W} [Group A] {a : A →* Gf E n}
    {S : Set (FinPlace E)} {L : Subgroup (Gf E n)} {L₀ : Subgroup A} {J X ι Y : Type*}
    {F : J → A → ℂ} {u : X → FinPlace E} {hu : ∀ x : X, (u x).IsSplit}
    (h_family : IsCommutingHeckeFamily π S a L L₀ F hu) [Module.Finite ℂ (levelSpace π L)]
    {f : W} (hf_fixed : f ∈ levelSpace π (trivialOn n S ⊓ L)) {op : Y → X × ℕ} {ev : Y → ℂ}
    (hf_eigen : ∀ y : Y, f ∈ eigenspace (heckeSplit π (hu (op y).1) (op y).2) (ev y))
    {o : ι → J} {θ : ι → ℂ} {j₀ : J}
    (h_trace : HasNonzeroTraceAround (π.comp a) (heckeFun (π.comp a) L₀ (F j₀))
      (heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ) f)
    (h_maps : ∀ x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i),
      heckeFamily π a L₀ F hu (.inl j₀) x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace ℂ _ ((heckeFamily π a L₀ F hu (.inl j₀)).restrict h_maps) ≠ 0 := by sorry

private lemma mem_levelSpace_formTranslation_iff {κ : Weight E} {K : Subgroup (Gf E n)}
    {f : (stdSpace E n).forms κ} :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) K ↔
      f.val ∈ levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) K := by sorry

lemma isWeakBaseChange_of_forall_heckeSplit_eq_smul [hμ : IsStep (E := E) E' μ]
    {κ : Weight E} {f : (stdSpace E n).forms κ}
    {g : (stdSpace E' n).forms κ.baseChange} {Z : Set (FinPlace E)} (hZ : Z.Finite)
    (h_spherical : ∀ w : FinPlace E, w ∉ Z.conjClosure → IsStepUnramifiedAt E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ u : FinPlace E', u.below E = w →
        g ∈ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u)
    (h_eigen : ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ hw : w.IsSplit, IsMatched E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ t : ℕ → ℂ,
      (∀ i : ℕ, heckeSplit ((stdSpace E n).formTranslation κ) hw i f = t i • f) →
      ∀ (u : FinPlace E') (hu : u.IsSplit), u.below E = w → ∀ i : ℕ,
        heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g) :
    IsWeakBaseChange μ Z f.val g.val := by sorry

private lemma IsBaseChangeLevel.eq_localIntGL_of_mem_sphericalAt {σ : Gal(E'/E)} {κ : Weight E}
    {f : (stdSpace E n).forms κ} {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hm : IsBaseChangeLevel σ μ (rightStabilizer f.val) m) {w : FinPlace E}
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u := by sorry

private structure IsTransferLevel (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {κ : Weight E}
    (f : (stdSpace E n).forms κ) (Z X : Set (FinPlace E)) (K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)) :
    Prop where

  le_stdLevel : K₁ ≤ stdLevel E' n

  le : 𝓛 ≤ K₁

  isOpen : 𝓛.IsOpen

  comap_galoisGf : 𝓛.comap (galoisGf σ) = 𝓛

  exists_coboundary (s : Gf E' n) (hs : s ∈ K₁)
    (hs_norm : twistedNorm (galoisGf σ) (finrank E E') s = 1) : ∃ t ∈ K₁, galoisGf σ t = s⁻¹ * t

  eq_inf : 𝓛 = L₁ ⊓ (localLevel n (placesAbove E' X) ⊓ C)

  supportedOn_le : supportedOn n (placesAbove E' Z) ≤ localLevel n (placesAbove E' X) ⊓ C

  supportedOn_placesAbove_le : supportedOn n (placesAbove E' X) ≤ C

  isSplit (w : FinPlace E) (hw : w ∈ X) : w.IsSplit

  isMatched (w : FinPlace E) (hw : w ∈ X) : IsMatched E' μ w

  notMem_conjClosure (w : FinPlace E) (hw : w ∈ X) : w ∉ Z.conjClosure

  kf_inf_supportedOn_le (w : FinPlace E) (hw : w ∈ X) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛

  isMatchingPair_mul {f₁ f₂ : Gf E n → ℂ} {φ₁ φ₂ : Gf E' n → ℂ}
    (h₁ : IsMatchingPairAbove σ μ Z K f₁ φ₁)
    (h₂ : IsMatchingPairAbove σ μ X (localLevel n (placesAbove E' X)) f₂ φ₂) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K₁
      (f₁ * (f₂ * (indicator C 1 ∘ baseChangeGf (E' := E')))) (φ₁ * (φ₂ * indicator C 1))

  mem_levelSpace :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) (trivialOn n Z ⊓ 𝓛.comap baseChangeGf)

  kf_inf_supportedOn_le_of_mem_sphericalAt (w : FinPlace E) (hw : w ∉ Z.conjClosure)
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛

  mem_of_isMatched (w : FinPlace E) (hw : w ∉ Z.conjClosure) (hw_split : w.IsSplit)
    (hw_matched : IsMatched E' μ w) (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    w ∈ X

private lemma exists_isTransferLevel [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z : Set (FinPlace E)} {K L₁ : Subgroup (Gf E' n)}
    (h_off : trivialOn n (placesAbove E' Z) ≤ L₁) (hL₁_open : L₁.IsOpen)
    (hL₁_σ : ∀ k : Gf E' n, galoisGf σ k ∈ L₁ ↔ k ∈ L₁) (hL₁_le : L₁ ≤ K)
    (hK_le : K ≤ localLevel n (placesAbove E' Z))
    (hK_coh : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ)) :
    ∃ (X : Set (FinPlace E)) (K₁ C 𝓛 : Subgroup (Gf E' n)),
      IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛 := by sorry

section TransferLevel

variable {σ : Gal(E'/E)} {κ : Weight E} {f : (stdSpace E n).forms κ} {Z X : Set (FinPlace E)}
  {K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)}

private lemma IsTransferLevel.isSplit_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    u.IsSplit := by sorry

private lemma IsTransferLevel.maxCompactAt_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    maxCompactAt n u ≤ 𝓛 := by sorry

private lemma IsTransferLevel.supportedOn_le_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {w : FinPlace E} (hw : w ∈ X) :
    supportedOn n {w} ≤ C.comap baseChangeGf := by sorry

private lemma IsTransferLevel.supportedOn_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    supportedOn n {u} ≤ C := by sorry

private lemma IsTransferLevel.exists_isCommutingHeckeFamily_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {W G J : Type*} [AddCommGroup W]
    [Module ℂ W] (π : Representation ℂ (Gf E n) W) [Group G] {a : G →* Gf E n} {r : Gf E n →* G}
    {L : Subgroup G} {F : J → G → ℂ} (ha : IsLocalRetraction a r Z)
    (hL : L₁.comap baseChangeGf = L.comap r) (hF : ∀ j : J, IsHeckeFunction L (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L (F i) (F j))
    (hX : ∀ x : X, x.val.IsSplit) :
    ∃ h : IsCommutingHeckeFamily π Z a (𝓛.comap baseChangeGf) L F hX,
      ∃ R : J → End ℂ (levelSpace π (𝓛.comap baseChangeGf)) → (Gf E n → ℂ) → Prop,
        IsHeckeFunctionRelation π a r (𝓛.comap baseChangeGf) L
          ((localLevel n (placesAbove E' X)).comap baseChangeGf) (C.comap baseChangeGf) F hX
          (fun i : J ⊕ X × ℕ ↦ (heckeFamily π a L F hX i).restrict (h.heckeFamily_mem i)) R := by sorry

end TransferLevel

private lemma apply_eq_of_twist_heckeSplit [IsGalois E E'] [Fact (finrank E E').Prime]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {L : Subgroup (Gf E' n)} {t : End ℂ W}
    (t_twist : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x))
    (t_mem : ∀ x ∈ levelSpace π L, t x ∈ levelSpace π L) {w : FinPlace E}
    (h_split : ∀ u : {u : FinPlace E' // u.below E = w}, u.val.IsSplit)
    (h_max : ∀ u : {u : FinPlace E' // u.below E = w}, maxCompactAt n u.val ≤ L) {i : ℕ}
    {A : {u : FinPlace E' // u.below E = w} → End ℂ (levelSpace π L)}
    (hA : ∀ (u : {u : FinPlace E' // u.below E = w}) (x : levelSpace π L),
      (A u x : W) = heckeSplit π (h_split u) i x)
    {Θ : {u : FinPlace E' // u.below E = w} → ℂ}
    (hΘ : ∀ u v : {u : FinPlace E' // u.below E = w},
      t.restrict t_mem * A u = A v * t.restrict t_mem → Θ u = Θ v)
    (u v : {u : FinPlace E' // u.below E = w}) : Θ u = Θ v := by sorry

private lemma exists_eigenvector_of_isTransferLevel [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z X : Set (FinPlace E)} {K K₁ C 𝓛 : Subgroup (Gf E' n)}
    {G G' : Type*} [Group G] [Group G'] {a : G →* Gf E n} {a' : G' →* Gf E' n}
    {r : Gf E n →* G} {r' : Gf E' n →* G'} {L : Subgroup G} {L' : Subgroup G'} {ι J : Type}
    {P : Set J} {F : J → G → ℂ} {F' : J → G' → ℂ}
    (hF : ∀ j : J, IsHeckeFunction L (F j) ∧ IsHeckeFunction L' (F' j))
    (ha : IsLocalRetraction a r Z) (ha' : IsLocalRetraction a' r' (placesAbove E' Z))
    (hL : (L'.comap r').comap baseChangeGf = L.comap r)
    (hP : P ⊆ {j : J | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')})
    (h_level : IsTransferLevel σ μ f Z X K (L'.comap r') K₁ C 𝓛) (o : ι → J) (θ : ι → ℂ)
    (j₀ : J) (hj₀ : j₀ ∈ P)
    (h_comm : ∀ i j : J,
      HeckeCommute (localFormTranslation κ a) L (F i) (F j) ∧
      HeckeCommute (localFormTranslation κ.baseChange a') L' (F' i) (F' j))
    (h_stable : ∀ i : ι, ∀ j ∈ P, ∃ k ∈ P,
      IsHeckeProduct (localFormTranslation κ a) L (F (o i)) (F j) (F k) ∧
      IsHeckeProduct (localFormTranslation κ.baseChange a') L' (F' (o i)) (F' j) (F' k))
    (h_trace : HasNonzeroTraceAround (localFormTranslation κ a)
      (heckeFun (localFormTranslation κ a) L (F j₀))
      (heckeGenEigenspace (localFormTranslation κ a) L (F ∘ o) θ) f) :
    ∃ g : (stdSpace E' n).forms κ.baseChange,
      g ≠ 0 ∧ g ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) 𝓛 ∧
      IsHeckeEigenvector (localFormTranslation κ.baseChange a') L' (F' ∘ o) θ g ∧
      g ∈ (levelSpace (localFormTranslation κ.baseChange a') L').map
        (heckeFun (localFormTranslation κ.baseChange a') L' (F' j₀)) ∧
      (∀ (u : FinPlace E') (hu : u.IsSplit), u ∉ placesAbove E' Z → maxCompactAt n u ≤ 𝓛 →
        ∃ t : ℕ → ℂ, ∀ i : ℕ,
          heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g) ∧
      ∀ w ∈ X, ∀ (hw : w.IsSplit) (t : ℕ → ℂ),
        (∀ i : ℕ, heckeSplit ((stdSpace E n).formTranslation κ) hw i f = t i • f) →
        ∀ (u : FinPlace E') (hu : u.IsSplit), u.below E = w → ∀ i : ℕ,
          heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g := by sorry

lemma exists_isWeakBaseChange_of_matching {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ]
    [HasPrimitiveRoot5040 E'] {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z : Set (FinPlace E)} {G G' : Type*} [Group G] [Group G']
    {a : G →* Gf E n} {a' : G' →* Gf E' n} {L : Subgroup G} {L' : Subgroup G'} {ι J : Type}
    {P : Set J} {F : J → G → ℂ} {F' : J → G' → ℂ}
    (h_match : IsLocalMatching μ Z a a' L L' P F F') (o : ι → J) (θ : ι → ℂ) (j₀ : J) (hj₀ : j₀ ∈ P)
    (h_comm : ∀ i j : J,
      HeckeCommute (localFormTranslation κ a) L (F i) (F j) ∧
      HeckeCommute (localFormTranslation κ.baseChange a') L' (F' i) (F' j))
    (h_stable : ∀ i : ι, ∀ j ∈ P, ∃ k ∈ P,
      IsHeckeProduct (localFormTranslation κ a) L (F (o i)) (F j) (F k) ∧
      IsHeckeProduct (localFormTranslation κ.baseChange a') L' (F' (o i)) (F' j) (F' k))
    (h_trace : HasNonzeroTraceAround (localFormTranslation κ a)
      (heckeFun (localFormTranslation κ a) L (F j₀))
      (heckeGenEigenspace (localFormTranslation κ a) L (F ∘ o) θ) f) :
    ∃ (g : (stdSpace E' n).forms κ.baseChange) (H : FinPlace E' → Polynomial ℂ),
      IsEigenform g.val H ∧
      IsWeakBaseChange μ Z f.val g.val ∧
      IsHeckeEigenvector (localFormTranslation κ.baseChange a') L' (F' ∘ o) θ g ∧
      g ∈ (levelSpace (localFormTranslation κ.baseChange a') L').map
        (heckeFun (localFormTranslation κ.baseChange a') L' (F' j₀)) := by sorry

end New
