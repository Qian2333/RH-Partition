import Lib.Weil.Construction.ProductsAndTransport

noncomputable section

namespace New.Space

open NumberField MeasureTheory stdLattice Finset Complex AddChar Matrix IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ Ψ' : (n → 𝔸f E) → ℂ}

def heisenbergCombination (S : Set (FinPlace E)) : ((n → 𝔸f E) →₀ ℂ) →ₗ[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  Finsupp.lift (𝒮 V →L[ℂ] 𝒮 V) ℂ (n → 𝔸f E) fun y ↦
    V.ϱ (finVec (idem S.conjClosure • y)) ∘L V.projOn S

def schrodingerOp (S : Set (FinPlace E)) : ((n → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  V.heisenbergCombination S ∘ₗ (exists_generalized_inverse (schrodingerCombination S)).choose

lemma commute_schrodingerOp {A : 𝒮 V →L[ℂ] 𝒮 V}
    (h_comm : ∀ y : n → 𝔸 E, (∀ i : n, (y i).1 = 0) →
      (∀ i : n, ∀ w ∉ S.conjClosure, (y i).2 w = 0) → Commute A (V.ϱ y))
    (Ψ : (n → 𝔸f E) → ℂ) : Commute A (V.schrodingerOp S Ψ) := by sorry

lemma integrated_schrodingerOp (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.integrated v (V.schrodingerOp S Ψ f) = V.schrodingerOp S Ψ (V.integrated v f) := by sorry

lemma commute_rho_schrodingerOp {z : n → 𝔸 E} (hz : ∀ i : n, ∀ w ∈ S.conjClosure, (z i).2 w = 0)
    (Ψ : (n → 𝔸f E) → ℂ) : Commute (V.ϱ z) (V.schrodingerOp S Ψ) := by sorry

lemma schrodingerOp_projOn (f : 𝒮 V) :
    V.schrodingerOp S Ψ (V.projOn S f) = V.schrodingerOp S Ψ f := by sorry

lemma smul_schrodingerOp (c : ℂ) (f : 𝒮 V) :
  c • V.schrodingerOp S Ψ f = V.schrodingerOp S (c • Ψ) f := by sorry

omit [Fintype n] [DecidableEq n] in

private lemma finVec_idem_smul_snd_eq_zero_of_disjoint {U T : Set (FinPlace E)}
    (hUT : Disjoint U.conjClosure T) (y : n → 𝔸f E) :
    ∀ i : n, ∀ w ∈ T.conjClosure, (finVec (idem U.conjClosure • y) i).2 w = 0 := by sorry

lemma projOn_schrodingerOp_vacElem {T : Set (FinPlace E)} (hT : Disjoint S.conjClosure T) :
    V.projOn T (V.schrodingerOp S Ψ V.vacElem) = V.schrodingerOp S Ψ V.vacElem := by sorry

lemma localInner_boxIndicator_mulVec (g : GL n (𝔸f E)) :
    localInner S (boxIndicator n S) (fun x : n → 𝔸f E ↦ boxIndicator n S (g.val *ᵥ x)) =
      ((‖glMultiplier (cutGL (idem_mul_self S) g)‖ ^ 2)⁻¹ : ℝ) := by sorry

omit [DecidableEq n] in

lemma fourier_boxIndicator {F : (n → 𝔸f E) → ℂ} (m z : n → 𝔸f E) (c : ℂ)
    (h : ∀ x : n → 𝔸f E,
      boxIndicator n S (x + m) * selfDualAddChar E (star z ⬝ᵥ idem S • (x + m)) * c *
        boxIndicator n S z = F x) :
    ∫ x : n → 𝔸f E in integralBox n Sᶜ, F x ∂latticeMeasure E n =
      boxIndicator n S.conjClosure z * c := by sorry

include hS

lemma dataInner_heisenbergCombination (c c' : (n → 𝔸f E) →₀ ℂ) (f f' : 𝒮 V) :
    V.dataInner (V.heisenbergCombination S c f) (V.heisenbergCombination S c' f') =
      localInner S (schrodingerCombination S c) (schrodingerCombination S c') *
        V.dataInner (V.projOn S f) (V.projOn S f') := by sorry

lemma schrodingerOp_schrodingerCombination (c : (n → 𝔸f E) →₀ ℂ) (f : 𝒮 V) :
    V.schrodingerOp S (schrodingerCombination S c) f = V.heisenbergCombination S c f := by sorry

@[local simp]
lemma schrodingerOp_schrodingerAct_boxIndicator (y : n → 𝔸f E) (f : 𝒮 V) :
    V.schrodingerOp S (schrodingerAct S y (boxIndicator n S)) f =
      V.ϱ (finVec (idem S.conjClosure • y)) (V.projOn S f) := by sorry

lemma schrodingerOp_boxIndicator : V.schrodingerOp S (boxIndicator n S) = V.projOn S := by sorry

lemma rho_schrodingerOp [IsSchwartzBruhat S Ψ] (y : n → 𝔸f E) (f : 𝒮 V) :
    V.ϱ (finVec (idem S.conjClosure • y)) (V.schrodingerOp S Ψ f) =
      V.schrodingerOp S (schrodingerAct S y Ψ) f := by sorry

lemma dataInner_schrodingerOp [IsSchwartzBruhat S Ψ] [IsSchwartzBruhat S Ψ'] (f f' : 𝒮 V) :
    V.dataInner (V.schrodingerOp S Ψ f) (V.schrodingerOp S Ψ' f') =
      localInner S Ψ Ψ' * V.dataInner (V.projOn S f) (V.projOn S f') := by sorry

attribute [irreducible] schrodingerOp

end New.Space

namespace New

open NumberField Matrix Finset Submodule Space Heisenberg

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : Space E n s} {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂}
  {S : Set (FinPlace E)} {Ψ : (n₁ → 𝔸f E) → ℂ} {Ψ' : (n₂ → 𝔸f E) → ℂ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma finVec_zero : finVec (0 : n → 𝔸f E) = 0 := by sorry

lemma CoordChange.map_schrodingerOp {σ : ℂ →+* ℂ} [RingHomIsometric σ] (D : CoordChange E σ s₁ s)
    {S' : Set (FinPlace E)}
    (h_finEquiv_idem : ∀ x : n → 𝔸f E, D.finEquiv (idem S' • x) = idem S • D.finEquiv x)
    (h_finEquiv_idem_conj : ∀ x : n → 𝔸f E,
      D.finEquiv (idem S'.conjClosure • x) = idem S.conjClosure • D.finEquiv x)
    (hS : S.IsConjDisjoint) (hS' : S'.IsConjDisjoint) [hΨ : IsSchwartzBruhat S Ψ] :
    D.map (V₁.schrodingerOp S Ψ V₁.vacElem) =
      V.schrodingerOp S' (fun x : n → 𝔸f E ↦ σ (Ψ (D.finEquiv x))) V.vacElem := by sorry

lemma Space.boxProd_projOn (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.boxProd hs (V₁.projOn S f₁) (V₂.projOn S f₂) = V.projOn S (V.boxProd hs f₁ f₂) := by sorry

lemma Space.schrodingerOp_mem_finitePart_of_mem (S : Set (FinPlace E)) (Ψ : (n → 𝔸f E) → ℂ)
    {f : 𝒮 V} (h : f ∈ V.finitePart) :
    V.schrodingerOp S Ψ f ∈ V.finitePart := by sorry

lemma Space.schrodingerOp_mem_finitePart (S : Set (FinPlace E)) (Ψ : (n → 𝔸f E) → ℂ) {f : 𝒮 V}
    (h : f ∈ V.finitePart := by simp [funext_iff, finVec]) :
    V.schrodingerOp S Ψ f ∈ V.finitePart := by sorry

lemma Space.boxProd_schrodingerOp {Θ : (n → 𝔸f E) → ℂ} (hS : S.IsConjDisjoint)
    [hΨ : IsSchwartzBruhat S Ψ] [hΨ' : IsSchwartzBruhat S Ψ']
    (h : Θ = fun x : n → 𝔸f E ↦ Ψ (x ∘ e ∘ Sum.inl) * Ψ' (x ∘ e ∘ Sum.inr)) :
    V.boxProd hs (V₁.schrodingerOp S Ψ V₁.vacElem) (V₂.schrodingerOp S Ψ' V₂.vacElem) =
      V.schrodingerOp S Θ V.vacElem := by sorry

end New

namespace New.Space

open Matrix Gf stdLattice Finset

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (n := n) S Ψ]

lemma schrodingerOp_union {Ψ' : (n → 𝔸f E) → ℂ} {T : Set (FinPlace E)}
    (h_half : (S ∪ T).IsConjDisjoint) (h_disj : Disjoint S T) [hΨ' : IsSchwartzBruhat T Ψ']
    (f : 𝒮 V) :
    V.schrodingerOp (S ∪ T) (Ψ * Ψ') f = V.schrodingerOp S Ψ (V.schrodingerOp T Ψ' f) := by sorry

omit [WeilData E] in

private lemma map_snd_adeleMatrix (g : G E s) :
    g.adeleMatrix.map (fun a : 𝔸 E ↦ a.2) = ((↑g.snd : GL n (𝔸f E)) : Matrix n n (𝔸f E)) := by sorry

include hS

lemma omega_schrodingerOp (g : G E s) (f : 𝒮 V) :
    let u : 𝒮 V := V.ω g (V.schrodingerOp S (fun x : n → 𝔸f E ↦ boxIndicator n S (g.snd *ᵥ x)) f)
    V.projOn S u = u ∧
    V.ω g (V.schrodingerOp S Ψ f) = V.schrodingerOp S (fun x : n → 𝔸f E ↦ Ψ (↑g.snd⁻¹ *ᵥ x)) u := by sorry

lemma omega_schrodingerOp_of_mem_supportedOn {g : Gf E n} (hg : g ∈ supportedOn n S) (f : 𝒮 V) :
    V.ω g (V.schrodingerOp S Ψ f) =
      starRingEnd ℂ (chiAdelic (detOn S g.val)) •
        V.schrodingerOp S (fun x : n → 𝔸f E ↦ Ψ (↑g⁻¹ *ᵥ x)) f := by sorry

end New.Space

end
