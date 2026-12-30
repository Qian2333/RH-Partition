import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations

noncomputable section

section EllAdicModel

open Matrix RingHomClass IntermediateField

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {l : ℕ} [Fact l.Prime] [PadicIso l] (κ κ' : Weight E)

@[simps! -isSimp toFun]
def padicComponents : Gf E n →ₜ* NumberField.InfinitePlace E → GL n (PadicAlgCl l) where
  toMonoidHom := MonoidHom.pi fun v ↦
    (GeneralLinearGroup.map
        (exists_placeOfEmb_extension (weightEmbedding (toRingHom ιℓ) v)).choose).comp
      (Gf.atPlace (placeOfEmb (weightEmbedding (toRingHom ιℓ) v)))
  continuous_toFun := continuous_pi fun v ↦ (continuous_adeleExtension
    (weightEmbedding (toRingHom ιℓ) v)).generalLinearGroup_map.continuousOn.domRestrict

seal Finset.univ in

def padicModel (M : Matrix (WeylIndex n κ.1) (WeylIndexFamily (fun _ ↦ n) κ'.1) (PadicAlgCl l)) :
    (Gf E n → WeylIndexFamily (fun _ ↦ n) κ'.1 → ℂ) →ₛₗ[toRingHom ιℓ]
      Gf E n × WeylIndex n κ.1 → PadicAlgCl l where
  toFun f x := (M *ᵥ weylRep κ'.1 κ'.2 (padicComponents x.1)⁻¹ *ᵥ ιℓ ∘ f x.1) x.2
  map_add' f g := funext fun x ↦ by
    have h_add : ιℓ ∘ (f + g) x.1 = ιℓ ∘ f x.1 + ιℓ ∘ g x.1 := funext fun i ↦ map_add ιℓ _ _
    simp [mulVec_add]
  map_smul' c f := funext fun x ↦ by
    have h_smul : ιℓ ∘ (c • f) x.1 = ιℓ c • ιℓ ∘ f x.1 := funext fun i ↦ map_mul ιℓ c (f x.1 i)
    rw [h_smul, mulVec_smul, mulVec_smul]
    rfl

lemma comp_weightRep_eq_weylRep_mulVec (γ : U (stdSpace E n).J) (x : WeylIndex n κ.1 → ℂ) :
    ιℓ ∘ (stdSpace E n).weightRep κ.1 κ.2 γ x =
      weylRep κ.1 κ.2 (padicComponents (stdEmbFin γ)) *ᵥ ιℓ ∘ x := by sorry

lemma exists_padic_field_of_form_values {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ}
    (hf : f ∈ (stdSpace E n).forms κ) :
    ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l),
      Module.Finite ℚ_[l] L ∧ ∀ (g : Gf E n) (i : WeylIndex n κ.1), ιℓ (f g i) ∈ L := by sorry

end New

end EllAdicModel

section FreeWeightDensity

open Module Finset IsUltrametricDist Matrix MvPolynomial Submodule Fintype ContinuousMap

variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

lemma New.stoneWeierstrass_ultrametric (N : Submodule k C(X, k)) (φ : C(X, k))
    (h_fibre : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ N / N, u x = u a) → φ x = d x) :
    ∀ ε > (0 : ℝ), ∃ g ∈ N, ‖φ - g‖ ≤ ε := by sorry

lemma New.natCast_le_rank_of_isAlgClosed {l : ℕ} [Fact l.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[l] K] [IsAlgClosed K] (L : IntermediateField ℚ_[l] K) [Module.Finite ℚ_[l] L]
    (N : ℕ) : N ≤ Module.rank L K := by sorry

lemma New.hasNoSmallRelations_of_lacunary {n : ℕ} (y : Fin n → ℕ)
    (h_gap : ∀ i : Fin n, ∀ j > i, y j < y i / (n + 1) ^ 2) :
    HasNoSmallRelations fun i : Fin n ↦ -(y i : ℤ) := by sorry

lemma New.hasNoSmallRelations_of_rapid_decrease {N : ℕ} {κ : ℕ → ℕ}
    (hκ_one : (N + 1) ^ (4 * (N - 1)) ≤ κ 1)
    (hκ : ∀ h ≥ (2 : ℕ), κ h = (N + 1) ^ (4 * (N - h))) :
    HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo (j : ℕ) N, (κ h + 1) := by sorry

lemma New.mem_uniformClosure_weylRep_coeff {l N : ℕ} {Φ : Type} [Fact l.Prime] [Algebra ℚ_[l] k]
    [IsAlgClosed k] [Fintype Φ] [DecidableEq Φ] (z : C(X, Φ → GL (Fin N) k))
    (L : IntermediateField ℚ_[l] k) [Module.Finite ℚ_[l] L]
    (hL : ∀ (γ : X) (τ : Φ) (i j : Fin N), z γ τ i j ∈ L) {φ : X → k} (hφ : Continuous φ)
    (h_factors : φ.FactorsThrough z) :
    φ ∈ uniformClosure
        {ψ : X → k |
          ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), ∃ β ξ : WeylIndex (Fin N) κ → k,
            (∀ τ : Φ, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo ↑j N, (κ τ h + 1)) ∧
            ψ = fun γ : X ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ} := by sorry

end FreeWeightDensity

section WeightCongruence

open NumberField IsCMField Matrix Kronecker
  Set Submodule IsUltrametricDist Finset RingHom

namespace New

variable {E : Type} [Field E] [CMType E]
  {N l : ℕ} [Fact l.Prime] [PadicIso l]
  (κ : Weight E) (w : FinPlace E) (hw : star w ≠ w) (g : GL (Fin N) (LocField w))

def InducesPlacePair (v : InfinitePlace E) : Prop :=
  let u : FinPlace E := placeOfEmb (weightEmbedding ιℓ.toRingHom v)
  u = star w ∨ u = w

lemma inducesPlacePair_mk (σ : E →+* ℂ) (h : inducedPrime σ = w) :
    InducesPlacePair w (InfinitePlace.mk σ) := by sorry

lemma padicComponents_ofSplitPlace {τ : InfinitePlace E}
    (h_not_induces : ↑l ∈ w.asIdeal → ¬InducesPlacePair w τ) :
    padicComponents (ofSplitPlace hw g) τ = 1 := by sorry

lemma InducesPlacePair.atPlace_eq_one {v : InfinitePlace E} {g : Gf E (Fin N)}
    (h : InducesPlacePair w v) (hg : padicComponents (n := Fin N) g v = 1) :
    g.atPlace w = 1 := by sorry

seal Finset.univ in

lemma GaloisRep.exists_padicModel_hecke_contraction (j : ℕ) :
    ∃ a ≠ (0 : PadicAlgCl l),

      (↑l ∉ w.asIdeal → a = -1) ∧
      ∃ T :
            (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) →ₗ[PadicAlgCl l]
              Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l,

        (∀ (φ : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) (r : ℝ),
          (∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖φ z‖ ≤ r) →
          ∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖T φ z‖ ≤ r) ∧

        ∀ {κ' : Weight E}
          {f : Gf E (Fin N) → WeylIndexFamily (fun _ : InfinitePlace E ↦ Fin N) κ'.1 → ℂ}
          (M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) κ'.1) (PadicAlgCl l))
          (P : Polynomial ℂ),
          let F : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l :=
            padicModel (n := Fin N) κ κ' M f
          HasHeckePolyAt f w hw P →
          (∀ g : GL (Fin N) (LocField w),
            let z : InfinitePlace E → GL (Fin N) (PadicAlgCl l) :=
              padicComponents (ofSplitPlace hw g)
            weylRep κ.1 κ.2 z * M * weylRep κ'.1 κ'.2 z⁻¹ = M) →
          T F = (a * ιℓ (P.coeff j)) • F := by sorry

attribute [local fun_prop] Continuous.if_const

lemma map_mem_uniformClosure_of_bound {X Y k : Type} [NormedField k] {S : Set (X → k)}
    {D : Set (Y → k)} (L : (X → k) →ₗ[k] Y → k) {C : ℝ} (hC : 0 < C)
    (h_bound : ∀ (φ : X → k) (δ : ℝ), 0 < δ → (∀ x : X, ‖φ x‖ ≤ δ) → ∀ y : Y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ span k D) {φ : X → k} (hφ : φ ∈ uniformClosure S) :
    L φ ∈ uniformClosure D := by sorry

open scoped Classical in
omit [PadicIso l] in

lemma exists_weylRep_eq_submatrix_kronecker (T : Set (InfinitePlace E))
    (μ : InfinitePlace E → ℕ → ℕ) {p : ({ x // x ∈ T } → ℕ → ℕ) × ({ x // x ∉ T } → ℕ → ℕ)}
    (hp : Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ μ = p) :
    ∃ σ : WeylIndex (Fin N) μ ≃ WeylIndex (Fin N) p.1 × WeylIndex (Fin N) p.2,
      ∀ (η : InfinitePlace E → ℤ) (x : InfinitePlace E → GL (Fin N) (PadicAlgCl l)),
      weylRep μ η x =
        (weylRep p.1 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).1
          (fun τ : { x // x ∈ T } ↦ x τ) ⊗ₖ
          weylRep p.2 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).2
            (fun τ : { x // x ∉ T } ↦ x τ)).submatrix
            σ σ := by sorry

private lemma continuous_character_smul_form {K : Subgroup (Gf E (Fin N))} {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (f : (stdSpace E (Fin N)).forms κ) (c : Gf E (Fin N)) :
    Continuous fun k : K ↦ (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f.1 (c * k)) := by sorry

private lemma padicComponents_apply_mem_iSup_adjoin (T : Set (InfinitePlace E)) (x : Gf E (Fin N))
    (τ : T) (i j : Fin N) :
    padicComponents (l := l) x τ i j ∈
      (⨆ τ : T, .adjoin ℚ_[l] (.range (weightEmbedding ιℓ.toRingHom τ.1)) :
        IntermediateField ℚ_[l] (PadicAlgCl l)) := by sorry

seal Finset.univ in

lemma padicModel_mem_uniformClosure {K : Subgroup (Gf E (Fin N))} (hK : IsLevel K) {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (T : Set (InfinitePlace E)) (f : (stdSpace E (Fin N)).forms κ)
    (h_fix : ∀ d : K, (∀ τ ∈ T, padicComponents d.val τ = 1) →
      d.val ∈ rightStabilizer f.val ∧ θ d = 1)
    {D : Set (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l)}
    (hD : ∀ ν : Weight E, ∀ φ ∈ levelSpace ((stdSpace E (Fin N)).formTranslation ν) K θ,

      (∀ τ ∉ T, ν.1 τ = κ.1 τ ∧ ν.2 τ = κ.2 τ) →

      (∀ τ ∈ T, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Finset.Ioo ↑j N, (ν.1 τ h + 1)) →

      ∀ M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) ν.1) (PadicAlgCl l),
        (∀ z : InfinitePlace E → GL (Fin N) (PadicAlgCl l), (∀ τ ∈ T, z τ = 1) →
          weylRep κ.1 κ.2 z * M * weylRep ν.1 ν.2 z⁻¹ = M) →
        padicModel κ ν M φ ∈ span (PadicAlgCl l) D) :
    padicModel κ κ 1 f.val ∈ uniformClosure D := by sorry

end New

end WeightCongruence

end
