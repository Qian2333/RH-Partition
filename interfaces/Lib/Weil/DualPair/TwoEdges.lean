import Lib.General.LinearAlgebra.TensorChains
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.DualPair.Flip

noncomputable section

namespace New.Seesaw

open Prod Matrix TensorProduct Space WeilData Submodule Fintype LinearMap Weil

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g : G E ε)
  (t : (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

abbrev flipSum (V : Space E ι ε) (V'' : Space E ι'' ε'') : Space E (ι ⊕ ι'') (-ε ⊕ᵥ ε'') :=
  (flipSpace V).sum V''

def arrowProduct : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V'.hom V'') →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (V'.hom (flipSum V V'')).boxProd (homSigns_sum_target signs_comp_refl) (V₂ := V'.hom V'') ∘L
    (flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))

def tripleWeil (g : G E ε × G E ε' × G E ε'') :
    𝒮 (V'.hom (flipSum V V'')) →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (pairChar (rankTwist a ι) (rankTwist a ι') (Prod.fst g, g.2.1) *
      pairChar (rankTwist b ι') (rankTwist b ι'') g.2 *
      pairChar (upsilonU1 ^ card ι') (upsilonU1 ^ card ι) (g.2.1, g.1)) •
    (V'.hom (flipSum V V'')).ω (G.onHom (g.2.1, G.sum (g.1.neg, g.2.2)))

def arrowTensor :
    (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart →ₗ[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  TensorProduct.lift arrowProduct.toLinearMap₁₂ ∘ₗ
    mapIncl (V.hom V').finitePart (V'.hom V'').finitePart

abbrev liftWeilFin : Gf E ι × Gf E ι' →* Module.End ℂ ↥(V.hom V').finitePart :=
  pairWeilFinite V V' (rankTwist a ι) (rankTwist a ι')

private lemma arrowProduct_apply :
    arrowProduct f f' =
      (V'.hom (flipSum V V'')).boxProd (homSigns_sum_target signs_comp_refl) (V₂ := V'.hom V'')
        ((flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))
          f)
        f' := by sorry

private lemma matrixToVec_fromRows_comp_inl {R m₁ m₂ k : Type*} (A : Matrix m₁ k R)
    (B : Matrix m₂ k R) :
    matrixToVec (fromRows A B) ∘ (Equiv.sumProdDistrib m₁ m₂ k).symm ∘ Sum.inl = matrixToVec A := by sorry

private lemma matrixToVec_fromRows_comp_inr {R m₁ m₂ k : Type*} (A : Matrix m₁ k R)
    (B : Matrix m₂ k R) :
    matrixToVec (fromRows A B) ∘ (Equiv.sumProdDistrib m₁ m₂ k).symm ∘ Sum.inr = matrixToVec B := by sorry

@[simp]
lemma ratCoordMatrix_flipSpace : (flipSpace V).ratCoordMatrix g.neg = V.ratCoordMatrix g := by sorry

variable (V V' V'') in

lemma theta_arrowProduct :
    ∃ z ≠ (0 : ℂ), ∀ (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')),
      (V'.hom (flipSum V V'')).θ (arrowProduct f f') =
        z * ((V.hom V').θ f * (V'.hom V'').θ f') := by sorry

lemma homHeisenbergOp_arrowProduct (w : Matrix ι' ι (𝔸 E)) (w' : Matrix ι'' ι' (𝔸 E)) :
    homHeisenbergOp (fromRows (V.formAdjoint V' w) w') (arrowProduct f f') =
      arrowProduct (homHeisenbergOp w f) (homHeisenbergOp w' f') := by sorry

private lemma finVec_comp {m k : Type*} (x : m → 𝔸f E) (e : k → m) :
    finVec x ∘ e = finVec (x ∘ e) := by sorry

lemma finHeisenbergOp_arrowProduct (y : (ι ⊕ ι'') × ι' → 𝔸f E) :
    finHeisenbergOp (V'.hom (flipSum V V'')) y (arrowProduct f f') =
      stdLattice.semichar (fun q : ι' × ι ↦ y (Sum.inl q.2, q.1)) ^ 2 •
        arrowProduct
          (finHeisenbergOp (V.hom V')
            (fun q : ι' × ι ↦ ((normNegOne : (Ô E)ˣ) : 𝔸f E) * star (y (Sum.inl q.2, q.1))) f)
          (finHeisenbergOp (V'.hom V'') (fun q : ι'' × ι' ↦ y (Sum.inr q.1, q.2)) f') := by sorry

@[simp]
lemma arrowProduct_vacElem :
    arrowProduct (V.hom V').vacElem (V'.hom V'').vacElem = (V'.hom (flipSum V V'')).vacElem := by sorry

lemma arrowProduct_twistedPairWeil (g' : G E ε') (g'' : G E ε'') :
    arrowProduct (twistedPairWeil (rankTwist a) (g, g') f)
        (twistedPairWeil (rankTwist b) (g', g'') f') =
      tripleWeil a b (g, g', g'') (arrowProduct f f') := by sorry

private lemma eq_zero_of_forall_theta_rho_eq_zero {u : (V.hom V').finitePart}
    (h : ∀ x : ι' × ι → 𝔸 E, (V.hom V').θ ((V.hom V').ϱ x u) = 0) : u = 0 := by sorry

lemma injective_arrowTensor :
    Function.Injective (arrowTensor (V := V) (V' := V') (V'' := V'')) := by sorry

lemma leftInverse_arrowTensor : arrowTensor.leftInverse (arrowTensor t) = t := by sorry

lemma range_arrowTensor : arrowTensor.range = (V'.hom (flipSum V V'')).finitePart := by sorry

lemma arrowTensor_map_liftWeilFin (p : Gf E ι) (q : Gf E ι') (r : Gf E ι'') :
    arrowTensor (TensorProduct.map (liftWeilFin a (p, q)) (liftWeilFin b (q, r)) t) =
      tripleWeil a b ((1, p), (1, q), 1, r) (arrowTensor t) := by sorry

lemma theta_tripleWeil_mul_mul_eq_of_mem_Gamma (f : 𝒮 (V'.hom (flipSum V V''))) {γ : G E ε}
    (hγ : γ ∈ V.Γ) {δ : G E ε'} (hδ : δ ∈ V'.Γ) (g : G E ε) (g' : G E ε') (k : G E ε'') :
    (V'.hom (flipSum V V'')).θ (tripleWeil a b (γ * g, δ * g', k) f) =
      (V'.hom (flipSum V V'')).θ (tripleWeil a b (g, g', k) f) := by sorry

lemma theta_tripleWeil_rat_mul (f : 𝒮 (V'.hom (flipSum V V''))) :
    let F (x : G E ε × G E ε' × G E ε'') := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f)
    ∀ γ ∈ V.Γ, ∀ δ ∈ V'.Γ, ∀ (g : G E ε) (g' : G E ε') (k : G E ε''),
      F (γ * g, δ * g', k) = F (g, g', k) := by sorry

end New.Seesaw

end
