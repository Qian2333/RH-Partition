import Lib.Adelic.Hecke.Basic
import Lib.Adelic.QuotientMeasure.Basic

noncomputable section

section ClassMean

open Pointwise DoubleCoset Finset SetLike Function MulAut Subgroup IsTopologicalGroup

namespace New

section Definitions

variable {G W W' : Type*} [Group G]

def rightStabilizer (f : G → W) : Subgroup G where
  carrier := {k : G | ∀ g : G, f (g * k) = f g}
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by rw [mul_one]
  inv_mem' {a} ha g := by rw [← ha, inv_mul_cancel_right]

@[simp] lemma mem_rightStabilizer {f : G → W} {k : G} :
    k ∈ rightStabilizer f ↔ ∀ g : G, f (g * k) = f g := by sorry

variable (Γ K K' : Subgroup G) [AddCommGroup W] [Module ℚ W] (f : G → W) [TopologicalSpace G]

def classIntegral : W :=
  ((rightStabilizer f).relIndex K : ℚ)⁻¹ • classSum Γ (rightStabilizer f ⊓ K) f

class HasFiniteType : Prop where

  finite_classes : Finite (DoubleCoset.Quotient (Γ : Set G) K)

  finite_aut (g : G) : Finite (classAut Γ K g)

  isOpen : IsOpen (K : Set G)

  isCompact : IsCompact (K : Set G)

scoped[New.HasFiniteType] attribute [instance] HasFiniteType.finite_classes HasFiniteType.finite_aut
  Fintype.ofFinite

open HasFiniteType

omit [TopologicalSpace G] in

lemma surjective_doubleCoset_mk_mul :
    Surjective fun x : DoubleCosets Γ K × K ⧸ K'.subgroupOf K ↦
      DoubleCoset.mk Γ K' (x.1.out * x.2.out) := by sorry

def smoothInvariants : Set (G → W) :=
  {f : G → W | Γ.FixesLeft f ∧ IsOpen (rightStabilizer f : Set G)}

open scoped Classical in

lemma exists_transporter {Δ : Type*} {u : Δ → G} (hu : Injective u)
    (hΓ : (Γ : Set G) ⊆ Set.range u) (K : Subgroup G) [HasFiniteType Γ K] (g h : G) :
    ∃ s : Finset Δ, (∀ γ : Δ, γ ∈ s ↔ u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K) ∧
      #s = if mk Γ K g = mk Γ K h then Nat.card (classAut Γ K g) else 0 := by sorry

end Definitions

open HasFiniteType

variable {G W W' : Type*} [Group G] {Γ K K' : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W}

lemma card_classAut_out (g : G) :
    Nat.card (classAut Γ K g) = Nat.card (classAut Γ K (DoubleCoset.mk Γ K g).out) := by sorry

@[simp] lemma classIntegral_const_mul (β : ℂ) (f : G → ℂ) :
    classIntegral Γ K (fun g : G ↦ β * f g) = β * classIntegral Γ K f := by sorry

lemma classIntegral_eq_classSum (hK : K ≤ rightStabilizer f) :
    classIntegral Γ K f = classSum Γ K f := by sorry

omit [AddCommGroup W] [Module ℚ W] in

lemma apply_doubleCoset_out (hl : Γ.FixesLeft f) (hK : K ≤ rightStabilizer f) (g : G) :
    f (mk Γ K g).out = f g := by sorry

variable [TopologicalSpace G]

lemma HasFiniteType.of_le [H : HasFiniteType Γ K] [IsTopologicalGroup G] (h_le : K' ≤ K)
    (h_open : IsOpen (K' : Set G)) : HasFiniteType Γ K' := by sorry

lemma card_classes_eq_classSum [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥) :
    (Nat.card (DoubleCosets Γ K) : ℝ) = classSum Γ K 1 := by sorry

lemma classIntegral_mem_nsmul [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥)
    (hK : K ≤ rightStabilizer f) {A : Set W} (hA : ∀ g : G, f g ∈ A) :
    classIntegral Γ K f ∈ Nat.card (DoubleCosets Γ K) • A := by sorry

lemma classSum_pos [HasFiniteType Γ K] [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulStrictMono ℚ W] (h_nonneg : ∀ g : G, 0 ≤ f g) {c : DoubleCosets Γ K}
    (hc : 0 < f c.out) : 0 < classSum Γ K f := by sorry

lemma classSum_one_pos [HasFiniteType Γ K] : (0 : ℝ) < classSum Γ K 1 := by sorry

lemma map_classSum [HasFiniteType Γ K] {F : Type*} [FunLike F W W'] [AddMonoidHomClass F W W']
    (L : F) (f : G → W) : L (classSum Γ K f) = classSum Γ K fun g : G ↦ L (f g) := by sorry

lemma classSum_sum [HasFiniteType Γ K] {ι : Type*} (s : Finset ι) (f : ι → G → W) :
    classSum Γ K (fun g : G ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, classSum Γ K (f i) := by sorry

variable [IsTopologicalGroup G]

lemma card_filter_out_inv_mul_mem_eq_one {G : Type*} [Group G] (K L : Subgroup G)
    [Fintype (K ⧸ L.subgroupOf K)] [DecidablePred (· ∈ L)] (k : K) :
    #{q : K ⧸ L.subgroupOf K | (q.out⁻¹ * k : G) ∈ L} = 1 := by sorry

lemma classSum_eq_relIndex_smul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    {L : Subgroup G} {F : G → W} (hLK : L ≤ K) (a : G) (hL : K'.comap (conj a) = L)
    (hfF : ∀ g : G, f (mk Γ K (g * a)).out = F g) :
    classSum Γ K' F = (L.relIndex K : ℚ) • classSum Γ K f := by sorry

lemma classSum_one_of_le [HasFiniteType Γ K] [HasFiniteType Γ K'] (h_le : K' ≤ K) :
    classSum Γ K' 1 = (K'.relIndex K : ℝ) * classSum Γ K 1 := by sorry

lemma classIntegral_eq_classSum_mul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (a : G) (h_le : K'.comap (conj a) ≤ rightStabilizer f ⊓ K) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by sorry

lemma classIntegral_eq_inv_smul_classSum [HasFiniteType Γ K] [HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (h_fix : K' ≤ rightStabilizer f) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' f := by sorry

lemma classIntegral_sum [H : HasFiniteType Γ K] {ι : Type*} {F : G → W'} (s : Finset ι)
    (φ : ι → W →+ W') (a : ι → G) {f : ι → G → W} (hf : ∀ i : ι, f i ∈ smoothInvariants Γ)
    (hF : ∀ g : G, F g = ∑ i ∈ s, φ i (f i (g * a i))) :
    classIntegral Γ K F = ∑ i ∈ s, φ i (classIntegral Γ K (f i)) := by sorry

end New

end ClassMean

section Linearity

open Finset MulAut Subgroup IsTopologicalGroup

namespace New

variable {G W W' : Type*} [Group G] {Γ K : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W} [TopologicalSpace G] [IsTopologicalGroup G]

lemma classIntegral_add [HasFiniteType Γ K] {g : G → W} (hf : f ∈ smoothInvariants Γ)
    (hg : g ∈ smoothInvariants Γ) :
    classIntegral Γ K (f + g) = classIntegral Γ K f + classIntegral Γ K g := by sorry

lemma classIntegral_map_mul_right [HasFiniteType Γ K] (L : W →+ W') {F : G → W'} (a : G)
    (hf : f ∈ smoothInvariants Γ) (hF : ∀ g : G, F g = L (f (g * a))) :
    classIntegral Γ K F = L (classIntegral Γ K f) := by sorry

variable (R : Type*) [CommSemiring R] [Module R W]

def smoothFunctions : Subrepresentation (rightRegular R G W) where
  toSubmodule :=

    .ofLinearComb {f : G → W | IsOpen (rightStabilizer f : Set G)} ⟨0, by simp [rightStabilizer]⟩
      fun f hf g hg _ _ ↦ isOpen_mono (H₁ := rightStabilizer f ⊓ rightStabilizer g)
        (fun k hk x ↦ by simp [hk.1 x, hk.2 x]) (hf.inter hg)
  apply_mem_toSubmodule a f hf := by

    refine ((rightStabilizer f).comap (conj a⁻¹).toMonoidHom).isOpen_mono (fun k hk g ↦ ?_)
      (hf.preimage (continuous_conj _))
    simpa [mul_assoc] using hk (g * a)

end New

end Linearity

section OrbitClassSum

open MulAction DoubleCoset Function Finset New.HasFiniteType

open Classical in

lemma New.card_filter_smul_eq_ite_card_classAut {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H} [HasFiniteType Δ L] {e : X}
    {ι : H →* G} (hι : Injective ι) (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι)
    (hL : L = K.comap ι) {g a k : G} {h d : H} (ha : a ∈ Γ) (hk : k ∈ K) (hh : ι h = a⁻¹ * g * k)
    {T : Finset G} (mem_T : ∀ γ : G, γ ∈ T ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d ∈ K) :
    #{γ ∈ T | a • e = γ • e} =
      if DoubleCoset.mk Δ L h = DoubleCoset.mk Δ L d then Nat.card (classAut Δ L h) else 0 := by sorry

open Classical in

lemma New.classSum_ite_card_classAut {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
    [HasFiniteType Γ K] (g₀ : G) :
    classSum Γ K (fun g : G ↦ ((if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K g₀ then
      Nat.card (classAut Γ K g) else 0 : ℕ) : ℝ)) = 1 := by sorry

open Classical in

lemma New.indicator_orbit_eq_sum {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H} [HasFiniteType Δ L] {e : X}
    {ι : H →* G} (hι : Injective ι) (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι)
    (hL : L = K.comap ι) {g : G} {S : Set X}
    (hS : ∀ y : X, y ∈ S ↔ y ∈ orbit Γ e ∧ g⁻¹ • y ∈ orbit K e) {T : H → Finset G}
    (mem_T : ∀ (h : H) (γ : G), γ ∈ T h ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι h ∈ K) (y : X) :
    S.indicator 1 y = ∑ d : DoubleCosets Δ L, ∑ γ ∈ T d.out,
      if y = γ • e then (Nat.card (classAut Δ L d.out) : ℝ)⁻¹ else 0 := by sorry

open Pointwise in

lemma New.classSum_card_orbit (G H : Type*) {X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H}
    [HasFiniteType Γ K] [HasFiniteType Δ L] (e : X) (ι : H →* G) (hι : Injective ι)
    (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι) (hL : L = K.comap ι) :
    classSum Γ K (fun g : G ↦ ((orbit Γ e ∩ g • orbit K e).ncard : ℝ)) = classSum Δ L 1 := by sorry

end OrbitClassSum

section CompactMean

open Subgroup Topology ComplexOrder DoubleCoset Module

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

structure IsUnitary (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where

  pos (x : V) (hx : x ≠ 0) : 0 < B x x

  map_map_eq (g : G) (x y : V) : B (ρ g x) (ρ g y) = B x y

variable {ρ} in

lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by sorry

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

class IsSmoothRep (ρ : Representation ℂ G V) : Prop where

  eventually_fixed (x : V) : ∀ᶠ g : G in 𝓝 1, ρ g x = x

local instance : Module ℚ V := .restrictScalars ℚ ℂ V

instance : Unique (DoubleCoset.Quotient ({1} : Set G) (Set.univ : Set G)) where
  default := ⟦1⟧
  uniq q := q.out_eq.symm.trans ((eq (H := ⊥) (K := ⊤)).2 (by simp)).symm

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

instance [CompactSpace G] : HasFiniteType (⊥ : Subgroup G) ⊤ := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.Hecke.ClassSums.1931438145._hygCtx._hyg.5", "inst._@.Lib.Adelic.Hecke.ClassSums.1931438145._hygCtx._hyg.35", "inst._@.Lib.Adelic.Hecke.ClassSums.1931438145._hygCtx._hyg.47"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma orbit_mem_smoothInvariants (x : V) :
    (fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x) ∈ smoothInvariants ⊥ := by sorry

@[irreducible] def compactMean : Module.End ℂ V where
  toFun x := classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x
  map_add' x y := by
    rw [← classIntegral_add (orbit_mem_smoothInvariants ρ H x) (orbit_mem_smoothInvariants ρ H y)]
    simp only [map_add, Pi.add_def]
  map_smul' c x := classIntegral_map_mul_right (DistribSMul.toAddMonoidHom V c) 1
    (orbit_mem_smoothInvariants ρ H x) (by simp)

variable {ρ H}

lemma map_compactMean (L : V →+ W) (h k : H) {F : H × H → W}
    (hF : ∀ p : H × H, F p = L (ρ ((p.1 * h)⁻¹ * (p.2 * k)) x)) :
    L (compactMean ρ H x) = classIntegral ⊥ ⊤ F := by sorry

@[simp] lemma apply_compactMean {h : G} (hh : h ∈ H) (x : V) :
    ρ h (compactMean ρ H x) = compactMean ρ H x := by sorry

@[simp] lemma compactMean_apply {h : G} (hh : h ∈ H) (x : V) :
    compactMean ρ H (ρ h x) = compactMean ρ H x := by sorry

lemma map_compactMean_of_const {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W) {c : W}
    (h_const : ∀ k ∈ H, φ (ρ k x) = c) : φ (compactMean ρ H x) = c := by sorry

lemma map_compactMean_of_factor {K : Subgroup G} {φ : V →ₗ[ℂ] W} {g : G}
    (hφ : ∀ k ∈ K, ∀ z : V, φ (ρ k z) = φ z)
    (h_factor : ∀ k ∈ H, ∃ u : G, g * u * g⁻¹ ∈ K ∧ ρ (u⁻¹ * k) x = x) :
    φ (ρ g (compactMean ρ H x)) = φ (ρ g x) := by sorry

lemma compactMean_mem_levelSpace (x : V) : compactMean ρ H x ∈ levelSpace ρ H := by sorry

@[simp] lemma compactMean_eq_self (x : V) (hx : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x := by sorry

lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by sorry

end New

end CompactMean

lemma New.sum_mul_out {G B : Type*} [Group G] [AddCommMonoid B] (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : G → B) (hf : ∀ᵉ (x : G) (y ∈ H), f (x * y) = f x) (a : G) :
    ∑ q : G ⧸ H, f (a * q.out) = ∑ q : G ⧸ H, f q.out := by sorry

namespace New

open HasFiniteType Finset Nat

variable {G G' W W' : Type*} [Group G] [Group G'] {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  [AddCommGroup W] [Module ℚ W] [TopologicalSpace G] [TopologicalSpace G'] [HasFiniteType Γ K]
  [HasFiniteType Γ' K'] {A : Type*} [Ring A] [Algebra ℚ A]

lemma classSum_comm (f : G → G' → W) :
    classSum Γ K (fun g : G ↦ classSum Γ' K' (f g)) =
      classSum Γ' K' fun g' : G' ↦ classSum Γ K fun g : G ↦ f g g' := by sorry

lemma mul_classSum (a : A) (f : G → A) :
    a * classSum Γ K f = classSum Γ K fun g : G ↦ a * f g := by sorry

@[simp] lemma classSum_mul (a : A) (f : G → A) :
    classSum Γ K f * a = classSum Γ K fun g : G ↦ f g * a := by sorry

lemma smul_classSum_mem {S : Type*} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M : ℕ}
    (hM : ∀ g : G, Nat.card (classAut Γ K g) ∣ M) {f : G → W} (hf : ∀ g : G, f g ∈ p) :
    M • classSum Γ K f ∈ p := by sorry

lemma classSum_le_card_mul {f : G → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ g : G, f g ≤ C) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * C := by sorry

lemma classSum_le_card_mul_sq {f : G → ℝ} {M : ℝ} (h_sqrt : ∀ g : G, √(f g) ≤ M) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * M ^ 2 := by sorry

end New

end
