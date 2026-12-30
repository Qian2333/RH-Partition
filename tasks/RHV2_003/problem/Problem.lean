import Lib.Base

noncomputable section

namespace New

section HeckeDefs

open DoubleCoset MeasureTheory Subgroup IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

scoped instance : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

@[simps! apply_apply]
def rightRegular : Representation A G (G → W) where
  toFun g := LinearMap.funLeft A W fun x ↦ x * g
  map_one' := LinearMap.ext fun F ↦ funext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun F ↦ funext fun x ↦ by simp [mul_assoc]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

def levelSpace (χ : K →* A := 1) : Submodule A W where
  carrier := {v : W | ∀ k : K, π k v = χ k • v}
  add_mem' hv hw k := by rw [map_add, hv k, hw k, smul_add]
  zero_mem' k := by rw [map_zero, smul_zero]
  smul_mem' a v hv k := by rw [map_smul, hv k, smul_comm]

def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out

def heckeCoset (g : G) : Module.End A W := heckeFun π K ((doubleCoset g K K).indicator 1)

def classAut (g : G) : Subgroup G := Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

abbrev DoubleCosets : Type _ := DoubleCoset.Quotient (Γ : Set G) K

variable {π Γ K H} {Δ : Type*} [Group Δ]

@[simp]
lemma mem_levelSpace {χ : K →* A} {v : W} : v ∈ levelSpace π K χ ↔ ∀ k : K, π k v = χ k • v := by sorry

lemma map_mem_levelSpace_of_commute {χ : K →* A} {v : W} {a : W →ₗ[A] W}
    (hv : v ∈ levelSpace π K χ) (h_comm : ∀ k : K, Commute (π k) a) :
    a v ∈ levelSpace π K χ := by sorry

@[simp]
lemma mem_classAut {g γ : G} : γ ∈ classAut Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by sorry

lemma exists_eq_map_mul_rep_mul (e : Δ →* G) (K : Subgroup G)
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c) (g : G) :
    ∃ (c : DoubleCoset.Quotient (e.range : Set G) (K : Set G)) (γ : Δ), ∃ k : K,
      g = e γ * r c * k := by sorry

lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G}
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c)
    {c d : DoubleCoset.Quotient (e.range : Set G) (K : Set G)}
    (h_free : ∀ γ : Δ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) (γ : Δ) (hγ : (r c)⁻¹ * e γ * r d ∈ K) :
    c = d ∧ γ = 1 := by sorry

def classSum [Module ℚ W] (Γ K : Subgroup G) (f : G → W) : W :=
  ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K, (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out

lemma card_classAut_mul_mul {γ k : G} (hγ : γ ∈ Γ) (hk : k ∈ K) (g : G) :
    Nat.card (classAut Γ K (γ * g * k)) = Nat.card (classAut Γ K g) := by sorry

lemma classSum_eq_finsum_of_rep [Module ℚ W] {f : G → W}
    (hf_left : ∀ γ ∈ Γ, ∀ g : G, f (γ * g) = f g) (hf_right : ∀ k ∈ K, ∀ g : G, f (g * k) = f g)
    {r : DoubleCoset.Quotient (Γ : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (Γ : Set G) K, DoubleCoset.mk Γ K (r c) = c) :
    classSum Γ K f = ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K,
      (Nat.card (classAut Γ K (r c)) : ℚ)⁻¹ • f (r c) := by sorry

variable [TopologicalSpace G] [IsTopologicalGroup G]

@[to_additive]
lemma isLocallyConstant_of_eventually_mul {X : Type*} {f : G → X}
    (h_fix : ∀ᶠ k : G in nhds 1, ∀ x : G, f (x * k) = f x) :
    IsLocallyConstant f := by sorry

lemma finite_quotient_image_of_isCompact (hH : IsOpen (H : Set G)) {C : Set G} (hC : IsCompact C) :
    ((↑) '' C : Set (G ⧸ H)).Finite := by sorry

@[to_additive relIndex_ne_zero_add]
lemma _root_.IsCompact.relIndex_ne_zero (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) : H.relIndex K ≠ 0 := by sorry

@[to_additive]
lemma relIndex_mul_measure_inf (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ ↑(H ⊓ K) = μ K := by sorry

@[to_additive measure_inter_eq_inv_relIndex_add]
lemma measure_inter_eq_inv_relIndex (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ K = 1) : μ (H ∩ K) = (↑(H.relIndex K))⁻¹ := by sorry

end HeckeDefs

section HeckeBasic

open Set Function HasFiniteSupport DoubleCoset QuotientGroup Finset

variable {A : Type*}
  {G W W' : Type*} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π : Representation A G W} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W}
  {G' : Type*} [Group G']

abbrev HasFiniteCosets : Prop := (support fun q : G ⧸ K ↦ f q.out).Finite

abbrev IsHeckeFunction : Prop :=
  HasFiniteCosets K f ∧ ∀ᵉ (g : G) (k ∈ K), f (g * k) = f g ∧ f (k * g) = f g

variable {K K' f}

lemma heckeFun_eq_sum_toFinset (h : HasFiniteCosets K f) (v : W) :
    heckeFun π K f v = ∑ q ∈ h.toFinset, f q.out • π q.out v := by sorry

lemma map_heckeFun (L : W →ₗ[A] W') (h : HasFiniteCosets K f)
    {π' : Representation A G W'} (hL : ∀ g : G, L (π g v) = π' g (L v)) :
    L (heckeFun π K f v) = heckeFun π' K f (L v) := by sorry

lemma levelSpace_anti (hK : K ≤ K') : levelSpace π K' ≤ levelSpace π K := by sorry

lemma isHeckeFunction_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) [CompactSpace K] (g : G) :
    IsHeckeFunction K (indicator (doubleCoset g K K) (1 : G → A)) := by sorry

lemma heckeFun_eq_sum (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {ι : Type*} {s : Finset ι} {r : ι → G}
    (hr : InjOn (fun i : ι ↦ (r i : G ⧸ K)) (SetLike.coe s))
    (hs : ∀ g : G, f g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ i ∈ s, f (r i) • π (r i) v := by sorry

lemma heckeFun_eq_sum_pullback {J : Subgroup G'} (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) (s : Finset (G' ⧸ J)) (θ : G' → G)
    (hθ : ∀ g : G, f g ≠ 0 → ∃ x : G', (θ x : G ⧸ K) = g)
    (h_inj : ∀ a b : G', (θ a)⁻¹ * θ b ∈ K ↔ a⁻¹ * b ∈ J)
    (hs : ∀ q : G' ⧸ J, q ∉ s → f (θ q.out) = 0) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ q ∈ s, f (θ q.out) • π (θ q.out) v := by sorry

lemma heckeFun_comp {J : Subgroup G'} {F : G' → A} (a : G' →* G)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (hv : v ∈ levelSpace (A := A) π K)
    (hF : HasFiniteCosets J F) (ha : Surjective a) (hK : ∀ g : G', a g ∈ K ↔ g ∈ J)
    {ρ : Representation A G' W} (hρ : ∀ g : G', ρ g v = π (a g) v)
    (hF_eq : ∀ g : G', F g = f (a g)) :
    heckeFun ρ J F v = heckeFun π K f v := by sorry

lemma HasFiniteCosets.comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (x : G) :
    HasFiniteCosets K (fun g : G ↦ f (x⁻¹ * g)) := by sorry

lemma heckeFun_comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (hv : v ∈ levelSpace (A := A) π K) (x : G) :
    heckeFun π K (fun g : G ↦ f (x⁻¹ * g)) v = π x (heckeFun π K f v) := by sorry

lemma heckeFun_heckeFun (hf_fin : HasFiniteCosets K f) (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {f' : G → A} (h' : HasFiniteCosets K f') :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : G ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) v := by sorry

lemma heckeFun_mem_levelSpace (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hf_left : ∀ (g : G) (k : K'), χ' k * f (k * g) = f g)
    (hv : v ∈ levelSpace (A := A) π K) :
    heckeFun π K f v ∈ levelSpace π K' χ' := by sorry

lemma IsHeckeFunction.heckeFun_mem (hv : v ∈ levelSpace (A := A) π K) (hb : IsHeckeFunction K f) :
    heckeFun π K f v ∈ levelSpace π K := by sorry

end HeckeBasic

end New

end
