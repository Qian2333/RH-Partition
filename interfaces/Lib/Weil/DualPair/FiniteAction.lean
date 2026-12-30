import Lib.Weil.Construction.CanonicalTheta
import Lib.Weil.DualPair.WeilAction

noncomputable section

namespace New

section PairFinite

open NumberField Matrix GeneralLinearGroup Kronecker Unitary Fintype Gf G Space

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)}

lemma Exchange.detOn_preimage_star (g : Gf E n) :
    detOn (star ⁻¹' A) g.val = star (detOn A g.val)⁻¹ := by sorry

@[simp↓]
lemma onHom_snd_inv_mulVec {p : G E s × G E s'} (x : n' × n → 𝔸f E) :
    (G.onHom p).2⁻¹.val.val *ᵥ x = matrixToVec (p.2.2⁻¹.val.val * vecToMatrix x * p.1.2.val.val) := by sorry

@[simp]
lemma G.onHom_atPlace {p : G E s × G E s'} {w : FinPlace E} :
    ((onHom p).2.atPlace w).val = (p.2.2.atPlace w).val ⊗ₖ (p.1.2⁻¹.atPlace w).valᵀ := by sorry

@[simp↓]
lemma G.onHom_mem_supportedOn {A : Set (FinPlace E)} {p : G E s × G E s'}
    (hg : p.1.2 ∈ supportedOn n A) (hh : p.2.2 ∈ supportedOn n' A) :
    (onHom p).2 ∈ supportedOn (n' × n) A := by sorry

@[simp]
lemma G.onHom_atPlace_mem {p : G E s × G E s'} {w : FinPlace E}
    (hg : p.1.2.atPlace w ∈ localIntGL n w) (hh : p.2.2.atPlace w ∈ localIntGL n' w) :
    (onHom p).2.atPlace w ∈ localIntGL (n' × n) w := by sorry

variable (n) in

noncomputable def scalarFin : unitary (𝔸f E) →* Gf E n :=
  MonoidHom.codRestrict (MonoidHom.comp (GeneralLinearGroup.scalar n) Unitary.toUnits) (U 1)
    (by simp [star_mul_self_of_mem, U])

lemma Seesaw.commute_scalarFin {ν : unitary (𝔸f E)} (g : Gf E n) : Commute (scalarFin n ν) g := by sorry

lemma G.detFin_of_mem_supportedOn {A : Set (FinPlace E)} (hA : Set.IsConjDisjoint A) {g : Gf E n}
    (hg : g ∈ supportedOn n A) : detFin s g = divStar (detOn A g.val) := by sorry

lemma G.adeleMatrix_scalarFin (ν : unitary (𝔸f E)) :
    adeleMatrix (s := s) (1, scalarFin n ν) = ((1, ν.val) : 𝔸 E) • 1 := by sorry

lemma G.onHom_scalarFin (ν ν' : unitary (𝔸f E)) :
    (onHom ((1, scalarFin n ν), 1, scalarFin n' ν') : G E (homSigns s s')) =
      (1, scalarFin (n' × n) (ν' / ν)) := by sorry

end

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} [WeilData E] {S : Space E n s}
  {T : Space E n' s'} {a b : AutChar E}

lemma finMultiplier_onHom_left {g : G E s} :
    finMultiplier (G.onHom (s' := s') (g, 1)).2 = finMultiplier g.2⁻¹ ^ card n' := by sorry

lemma pairWeil_eq_smul_of_projOn_eq {g : Gf E n} {h : Gf E n'} {f : 𝒮 (S.hom T)}
    (A : Set (FinPlace E)) (hf : (S.hom T).projOn A f = f) (hg : g ∈ stdLevel E n ⊓ supportedOn n A)
    (hh : h ∈ stdLevel E n' ⊓ supportedOn n' A) :
    pairWeil S T a b (g, h) f = (a.val (detFin s' h) * (b.val (detFin s g))⁻¹).val • f := by sorry

lemma SiegelWeil.projOn_pairWeil {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn A f = f)
    (p : G E s × G E s') (hp : ∀ w ∈ A, (onHom p).2.atPlace w ∈ localIntGL (n' × n) w) :
    (S.hom T).projOn A (pairWeil S T a b p f) = pairWeil S T a b p f := by sorry

lemma pairWeil_schrodingerOp_of_mem_supportedOn (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : Gf E n} {h : Gf E n'} (hg : g ∈ supportedOn n A)
    (hh : h ∈ supportedOn n' A) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      ((a.spaceChar (card n)).val (detOn A h.val) / (b.spaceChar (card n')).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card n' / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec (h⁻¹.val.val * vecToMatrix x * g.val.val))) f := by sorry

lemma Space.omega_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ}
    [IsSchwartzBruhat A Φ] {g : G E s} (hg : ∀ w ∈ A, g.2.atPlace w ∈ localIntGL n w) (f : 𝒮 S) :
    S.ω g (S.schrodingerOp A Φ f) = S.schrodingerOp A (fun x : n → 𝔸f E ↦ Φ (↑g.2⁻¹ *ᵥ x))
      (S.ω g f) := by sorry

lemma pairWeil_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : G E s} {h : G E s'} (hg : g.2 ∈ stdLevel E n)
    (hh : h.2 ∈ stdLevel E n') (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec ((↑h.2⁻¹ : Matrix n' n' (𝔸f E)) * vecToMatrix x *
            (g.2 : Matrix n n (𝔸f E)))))
        (pairWeil S T a b (g, h) f) := by sorry

end PairFinite

section PairSumNegation

open NumberField Matrix WeilData Space Equiv CoordChange Fintype G Fock ComplexConjugate Weil Int

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ}
  {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {S V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s} {g₁ : G E s₁}
  {g₂ : G E s₂}

omit [WeilData E] in

lemma Space.mem_ratVectors_hom {x : n' × n → 𝔸 E} :
    x ∈ (S.hom T).ratVectors ↔ T.x.val * vecToMatrix x * S.x⁻¹.val ∈ ratMatrices E n' n := by sorry

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] in

lemma homSigns_sum_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) :
    homSigns s' s ∘ (sumProdDistrib n₁ n₂ n').symm.trans (e.prodCongr (Equiv.refl n')) =
      homSigns s' s₁ ⊕ᵥ homSigns s' s₂ := by sorry

omit [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in

lemma homSigns_sum_source :
    homSigns (s₁ ⊕ᵥ s₂) s' ∘ (prodSumDistrib n' n₁ n₂).symm = homSigns s₁ s' ⊕ᵥ homSigns s₂ s' := by sorry

section Sums

variable (T)

lemma theta_boxProd_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) (T : Space E n' s')
    (h_block : V.x.val.submatrix e e = fromBlocks V₁.x 0 0 V₂.x)
    (f : 𝒮 (T.hom V₁)) (f' : 𝒮 (T.hom V₂)) :
    (T.hom V).θ (boxProd (homSigns_sum_target hs) f f') = (T.hom V₁).θ f * (T.hom V₂).θ f' := by sorry

lemma theta_boxProd_source (f : 𝒮 (V₁.hom T)) (f' : 𝒮 (V₂.hom T)) :
    ((V₁.sum V₂).hom T).θ (boxProd homSigns_sum_source f f') = (V₁.hom T).θ f * (V₂.hom T).θ f' := by sorry

lemma pairWeil_boxProd_source (h : G E s') (f : 𝒮 (V₁.hom T)) (f' : 𝒮 (V₂.hom T)) :
    pairWeil (V₁.sum V₂) T (b * b') a (G.sum (g₁, g₂), h) (boxProd homSigns_sum_source f f') =
      boxProd homSigns_sum_source (pairWeil V₁ T b a (g₁, h) f)
        (pairWeil V₂ T b' a (g₂, h) f') := by sorry

lemma pairWeil_boxProd_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) (T : Space E n' s') (a b b' : AutChar E)
    (h_block : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix)
    (h : G E s') (f : 𝒮 (T.hom V₁)) (f' : 𝒮 (T.hom V₂)) :
    pairWeil T V a (b * b') (h, g) (boxProd (homSigns_sum_target hs) f f') =
      boxProd (homSigns_sum_target hs) (pairWeil T V₁ a b (h, g₁) f)
        (pairWeil T V₂ a b' (h, g₂) f') := by sorry

end Sums

lemma normNegOne_inv : normNegOne⁻¹.val.val = -star (normNegOne.val.val : 𝔸f E) := by sorry

noncomputable def negSource : CoordChange E conj (homSigns s s') (homSigns (-s) s') where
  φ := ContinuousAddEquiv.mk' (Homeomorph.smul (normNegOneIdele E)⁻¹) (by simp)
  realEquiv := ContinuousAddEquiv.refl (InfinitePlace E × n' × n → ℂ)
  finEquiv := ContinuousAddEquiv.mk' (Homeomorph.smul (normNegOne (E := E))⁻¹) (by simp)
  apply_adelicSum := by
    simp [adelicSum, Units.smul_def, Subring.smul_def, normNegOneIdele, mul_left_comm,
      ContinuousAddEquiv.mk', funext_iff]
  beta_realEquiv := by
    simp [↓Heisenberg.conj_beta, realHeisenberg, dotProduct, signMatrix, neg_add_eq_sub, pairSign,
      mulVec_diagonal]
  vac_realEquiv := by simp
  selfDualAddChar_finEquiv := by
    simp [dotProduct, Units.smul_def, Subring.smul_def, normNegOne_inv, mul_left_comm, mul_assoc,
      mul_comm normNegOne.val.val, ContinuousAddEquiv.mk', ← Complex.inv_eq_conj,
      ← AddChar.map_neg_eq_inv]
  dot_finEquiv := by
    simp [dotProduct, Units.smul_def, Subring.smul_def, normNegOne_inv, mul_left_comm, mul_assoc,
      mul_comm normNegOne.val.val, ContinuousAddEquiv.mk']
  finEquiv_mem := by
    simp [stdLattice, intVectors, mem_Ô, Units.smul_def, Subring.smul_def, isUnit_Ô.1,
      ContinuousAddEquiv.mk']

omit [WeilData E] in
lemma G.neg_snd : g.neg.2 = g.2 := by sorry

lemma conj_weilMultiplier_of_eq_neg {g : G E s} {t : n → ℤˣ} {g₁ : G E t} (hs : s = -t)
    (h_mat : g.adeleMatrix = g₁.adeleMatrix) :
    conj (weilMultiplier g₁) = upsilonU1.val g₁.det * weilMultiplier g := by sorry

omit [WeilData E] in
@[simp]
lemma G.det_neg : g.neg.det = g.det := by sorry

lemma pairWeil_negSource (h : G E s') (f : 𝒮 (S.hom T)) :
    pairWeil S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') (g.neg, h)
        (negSource.map f) =
      negSource.map (pairWeil S T a b (g, h) f) := by sorry

variable (S T)

lemma exists_theta_negSource :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : 𝒮 (S.hom T), (S.neg.hom T).θ (c • negSource.map f) = conj ((S.hom T).θ f) := by sorry

open Kronecker in

lemma Space.pairTheta_move (S : Space E n s) (T : Space E n' s') (a b : AutChar E) (γ g : G E s)
    (γ' h : G E s') (f : 𝒮 (S.hom T)) :
    pairTheta (S.move γ) (T.move γ') a b f (g, h) =
      b.val γ.det * (a.val γ'.det : ℂ)⁻¹ * pairTheta S T a b f (γ * g, γ' * h) := by sorry

end PairSumNegation

end New

end
