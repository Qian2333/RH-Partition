import Lib.Weil.Construction.VacuumProjections

noncomputable section

namespace New

section DataProduct

open NumberField Matrix Fock Function Heisenberg Rep Sum OrthogonalSum G

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {s₂ : n₂ → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂}

def G.blockEmb {E : Type*} [Field E] [NumberField E] [IsCMField E] (hs : s ∘ e = s₁ ⊕ᵥ s₂) :
    G E s₁ × G E s₂ →* G E s :=
  (reindex e (by simp [← hs, comp_assoc])).toMonoidHom.comp sum

@[simp]
lemma SiegelWeil.blockEmb_mem_Gamma_iff (hs : (1 : n → ℤˣ) ∘ e = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {g : G E 1 × G E 1} :
    blockEmb (e := e) hs g ∈ (stdSpace E n).Γ ↔
      g.fst ∈ (stdSpace E n₁).Γ ∧ g.snd ∈ (stdSpace E n₂).Γ := by sorry

@[fun_prop]
lemma G.isClosedEmbedding_blockEmb : Topology.IsClosedEmbedding (blockEmb (E := E) hs) := by sorry

variable [WeilData E]

include hs

omit [CMType E] [Fintype n] [DecidableEq n] [Fintype n₂] [DecidableEq n₂] [Fintype n₁]
  [DecidableEq n₁] [WeilData E] in

lemma realSigns_comp_split :
    realSigns E s ∘
        (Equiv.prodSumDistrib (InfinitePlace E) n₁ n₂).symm.trans
          (Equiv.prodCongr (Equiv.refl (InfinitePlace E)) e) =
      realSigns E s₁ ⊕ᵥ realSigns E s₂ := by sorry

namespace Space

def boxProd : 𝒮 V₁ →L[ℂ] 𝒮 V₂ →L[ℂ] 𝒮 V :=
  tmul
    {
      equiv :=
        ContinuousAddEquiv.trans
          (ContinuousAddEquiv.symm
            (ContinuousAddEquiv.mk' Homeomorph.sumArrowHomeomorphProdArrow (by simp [funext_iff])))
          { toFun x := x ∘ e.symm
            invFun x := x ∘ e
            left_inv := by cat_disch
            right_inv := by cat_disch
            map_add' := by cat_disch }

      beta_equiv := by
        simp +singlePass [adelicHeisenberg_beta_eq_prod]
        simp_all [funext_iff, reindex_equiv e]

        exact fun _ _ _ _ ↦ rfl
      vac_equiv := by
        simp +singlePass [vacuumFn_eq_prod]
        simp_all [funext_iff, reindex_equiv e]

        exact fun _ _ ↦ rfl }

lemma boxProd_val (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) (x : n → 𝔸 E) :
    (boxProd (V := V) hs f₁ f₂).val x = f₁.val (x ∘ e ∘ inl) * f₂.val (x ∘ e ∘ inr) := by sorry

lemma rho_boxProd (x : n → 𝔸 E) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.ϱ x (boxProd hs f₁ f₂) = boxProd hs (V₁.ϱ (x ∘ e ∘ inl) f₁) (V₂.ϱ (x ∘ e ∘ inr) f₂) := by sorry

lemma boxProd_rho (y₁ : n₁ → 𝔸 E) (y₂ : n₂ → 𝔸 E) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    boxProd hs (V₁.ϱ y₁ f₁) (V₂.ϱ y₂ f₂) = V.ϱ ((y₁ ⊕ᵥ y₂) ∘ e.symm) (boxProd hs f₁ f₂) := by sorry

@[simp]
lemma boxProd_vacElem : boxProd hs V₁.vacElem V₂.vacElem = V.vacElem := by sorry

lemma dataInner_boxProd (f₁ f₁' : 𝒮 V₁) (f₂ f₂' : 𝒮 V₂) :
    V.dataInner (boxProd hs f₁ f₂) (boxProd hs f₁' f₂') =
      V₁.dataInner f₁ f₁' * V₂.dataInner f₂ f₂' := by sorry

lemma boxProd_integrated (v₁ : IsVacuum.Model (realHeisenberg (realSigns E s₁)))
    (v₂ : IsVacuum.Model (realHeisenberg (realSigns E s₂))) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    boxProd hs (V₁.integrated v₁ f₁) (V₂.integrated v₂ f₂) =
      V.integrated (realBoxProd (realSigns_comp_split hs) v₁ v₂) (boxProd hs f₁ f₂) := by sorry

variable {g : G E s} {g₁ : G E s₁} {g₂ : G E s₂}

lemma _root_.New.weilMultiplier_fromBlocks
    (h_blocks : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix) :
    weilMultiplier g = weilMultiplier g₁ * weilMultiplier g₂ := by sorry

lemma omega_boxProd
    (h_blocks : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix)
    (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.ω g (boxProd hs f₁ f₂) = boxProd hs (V₁.ω g₁ f₁) (V₂.ω g₂ f₂) := by sorry

end Space

end DataProduct

section CoordChange

open Matrix Heisenberg Rep stdLattice Complex Fock IsVacuum

variable (E : Type*) [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]

structure CoordChange (σ : ℂ →+* ℂ) (s₁ : n₁ → ℤˣ) (s : n → ℤˣ) where

  φ : (n → 𝔸 E) ≃ₜ+ (n₁ → 𝔸 E)

  realEquiv : (NumberField.InfinitePlace E × n → ℂ) ≃ₜ+ (NumberField.InfinitePlace E × n₁ → ℂ)

  finEquiv : (n → 𝔸f E) ≃ₜ+ (n₁ → 𝔸f E)

  apply_adelicSum (y : (NumberField.InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
      φ ((adelicSum E s).equiv y) = (adelicSum E s₁).equiv (realEquiv y.fst, finEquiv y.snd)

  beta_realEquiv (x y : NumberField.InfinitePlace E × n → ℂ) :
      σ ((realHeisenberg (realSigns E s₁)).β (realEquiv x) (realEquiv y)) =
        (realHeisenberg (realSigns E s)).β x y

  vac_realEquiv (x : NumberField.InfinitePlace E × n → ℂ) : realVac (realEquiv x) = realVac x

  selfDualAddChar_finEquiv (x y : n → 𝔸f E) :
      σ (selfDualAddChar E (half * Star.star (finEquiv y) ⬝ᵥ finEquiv x)) =
        selfDualAddChar E (half * Star.star y ⬝ᵥ x)

  dot_finEquiv (x : n → 𝔸f E) : Star.star (finEquiv x) ⬝ᵥ finEquiv x = -Star.star x ⬝ᵥ x

  finEquiv_mem (x : n → 𝔸f E) : finEquiv x ∈ stdLattice E n₁ ↔ x ∈ stdLattice E n

end CoordChange

namespace CoordChange

open Matrix Heisenberg Rep stdLattice Complex Fock IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (D : CoordChange E σ s₁ s) {V : Space E n s} {V₁ : Space E n₁ s₁}

omit [RingHomIsometric σ] in

lemma beta_phi :
    ∀ x y : n → 𝔸 E, σ ((adelicHeisenberg E s₁).β (D.φ x) (D.φ y)) =
      (adelicHeisenberg E s).β x y := by sorry

omit [RingHomIsometric σ] in

lemma vacuumFn_apply : ∀ x : n → 𝔸 E, vacuumFn (D.φ x) = vacuumFn x := by sorry

private lemma adelicSum_equiv_zero_fst {m : Type*} [Fintype m] [DecidableEq m] (r : m → ℤˣ)
    (z : m → 𝔸f E) : (adelicSum E r).equiv (0, z) = finVec z := by sorry

omit [RingHomIsometric σ] in
lemma apply_finVec (x : n → 𝔸f E) : D.φ (finVec x) = finVec (D.finEquiv x) := by sorry

def map : 𝒮 V₁ →SL[σ] 𝒮 V := IsVacuum.transport D.beta_phi D.vacuumFn_apply

lemma map_rho (x : n → 𝔸 E) (f : 𝒮 V₁) : D.map (V₁.ϱ (D.φ x) f) = V.ϱ x (D.map f) := by sorry

lemma norm_map (f : 𝒮 V₁) : ‖D.map (V := V) f‖ = ‖f‖ := by sorry

@[simp]
lemma map_vacElem : D.map V₁.vacElem = V.vacElem := by sorry

lemma map_omega {g : G E s} {g₁ : G E s₁}
    (h_phi_mulVec : ∀ x : n → 𝔸 E, D.φ (g.adeleMatrix *ᵥ x) = g₁.adeleMatrix *ᵥ D.φ x)
    {c : ℂ} (hc : σ (weilMultiplier g₁) = c * weilMultiplier g) (f : 𝒮 V₁) :
    D.map (V₁.ω g₁ f) = c • V.ω g (D.map f) := by sorry

def realMap :
    Model (realHeisenberg (realSigns E s₁)) →SL[σ] Model (realHeisenberg (realSigns E s)) :=
  IsVacuum.transport D.beta_realEquiv D.vac_realEquiv

lemma map_integrated (v : Model (realHeisenberg (realSigns E s₁))) (f : 𝒮 V₁) :
    D.map (V₁.integrated v f) = V.integrated (D.realMap v) (D.map f) := by sorry

def starCoordEquiv {ι κ R : Type*} [Ring R] [TopologicalSpace R] [ContinuousMul R] [StarRing R]
    [ContinuousStar R] (e : κ ≃ ι) (u : κ → Rˣ) :
    (ι → R) ≃ₜ+ (κ → R) where
  toFun x i := u i * Star.star x (e i)
  invFun x := Star.star (fun i ↦ (u i)⁻¹ * x i) ∘ e.symm
  left_inv x := by aesop
  right_inv x := by aesop
  map_add' x y := by aesop

end CoordChange

end New

end
