import Lib.Weil.Seesaw
import New.Determinant.Chain.SquareLaw
import New.Determinant.Exchange.TheoremForPartners

noncomputable section

namespace New.Exchange

open MeasureTheory Matrix Fintype Fock Space WeilData Rows NumberField

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

lemma pairWeil_modDatum_single_mul_left (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n' 𝔪.ResidueRing) (x : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, 1), 1, (liftMod g).val⁻¹) (modDatum S T 𝔪 (Pi.single (g.val * x) 1) v) =
      (α⁻¹.val (detFin s' (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single x 1) v := by sorry

lemma pairWeil_modDatum_single_mul_right (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n 𝔪.ResidueRing) (y : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, (liftMod g).val), 1, 1) (modDatum S T 𝔪 (Pi.single (y * g.val) 1) v) =
      (β⁻¹.val (detFin s (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single y 1) v := by sorry

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] in

lemma hasLeftInv_transpose_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_part : AreMatched ⊤ σ χ Ψ Ψ')
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : Ψ x ≠ 0) : HasLeftInv xᵀ := by sorry

omit [WeilData E] [Fintype n] [Fintype n'] [DecidableEq n'] in

lemma hasLeftInv_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_part : AreMatched ⊤ σ χ Ψ Ψ')
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : Ψ' y ≠ 0) : HasLeftInv y := by sorry

lemma IsTameFor.exists_inv_rankTwist_inv {𝔪 : Modulus E} {ν : AutChar E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 ν μ χ) (N : Type) [Fintype N] :
    ∃ μ' : InfinitePlace E → ℤ, IsTameFor 𝔪 (rankTwist ν⁻¹ N)⁻¹ μ' χ := by sorry

omit [WeilData E] in

lemma integral_integral_sum_eq {A : Space E n' s'} {U₁ : Space E n₁ s₁} {U₂ : Space E n₂ s₂}
    {ι : Type*} [Fintype ι] {c r : ι → ℂ} {F : ι → (G E s₁ × G E s₂) × G E s' → ℂ}
    (hF_int : ∀ i : ι, c i ≠ 0 →
      Integrable (F i) ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure))
    (hF_val : ∀ i : ι, c i ≠ 0 → ∫ q : (G E s₁ × G E s₂) × G E s', F i q
      ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure = r i) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s', ∑ i : ι, c i • F i (g, h) ∂A.quotMeasure
        ∂U₁.quotMeasure.prod U₂.quotMeasure = ∑ i : ι, c i • r i := by sorry

omit [WeilData E] in

lemma exists_integrable_kernel_bound {A : Space E n' s'} {U₁ : Space E n₁ s₁}
    {U₂ : Space E n₂ s₂} {φ₁ : G E s₁ → ℂ} {φ₂ : G E s₂ → ℂ} (hφ₁ : φ₁ ∈ U₁.rapidFunctions)
    (hφ₂ : φ₂ ∈ U₂.rapidFunctions) (ν₀ : AutChar E)
    {K : fockSpace s → G E (s₁ ⊕ᵥ s₂) → G E s' → ℂ}
    (hK_le : ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace s) (g : G E (s₁ ⊕ᵥ s₂)) (z : G E s'),
      fockMoment N v ≠ ⊤ → ‖K v g z‖ ≤ C * (fockMoment N v).toReal * (U₁.sum U₂).height g ^ B)
    (hK_cont : ∀ v : fockSpace s, Continuous ↿(K v)) :
    ∃ (N : ℕ) (C : ℝ), ∀ v : fockSpace s, fockMoment N v ≠ ⊤ →
      let F : (G E s₁ × G E s₂) × G E s' → ℂ := fun ((g₁, g₂), z) ↦
        φ₁ g₁ * φ₂ g₂ * (ν₀.val g₂.det * K v (G.sum (g₁, g₂)) z)
      Integrable F ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s', ‖F q‖ ≤ C * (fockMoment N v).toReal := by sorry

lemma exists_eq_mul_of_forall_polyVector {J : Type*} {Λ : J → fockSpace s → ℂ} {ρ : J → ℂ}
    (h_lipschitz : ∀ j : J, ∃ (N : ℕ) (D : ℝ), ∀ v w : fockSpace s,
      fockMoment N v ≠ ⊤ → fockMoment N w ≠ ⊤ → fockMoment N (w - v) ≠ ⊤ →
      ‖Λ j v - Λ j w‖ ≤ D * (fockMoment N (w - v)).toReal)
    (h_poly : ∀ P : MvPolynomial n ℂ, ∃ r : ℂ, ∀ j : J, Λ j (polyVector s P) = r * ρ j)
    {x : fockSpace s} (hx : IsSchwartzVector x) : ∃ κ : ℂ, ∀ j : J, Λ j x = κ * ρ j := by sorry

section Kernels

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {𝔪 : Modulus E} (ν₀ γ b : AutChar E) {f₁ : G E s₁ → ℂ} {f₂ : G E s₂ → ℂ}

lemma modKernel_single_sum_left {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g₁ : G E s₁) (g₂ : G E s₂) (h : G E s') :
    ν₀.val g₂.det * modKernel (U₁.sum U₂) A (a₁ * a₂) b₁ 𝔪 (Pi.single x 1)
        (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂) (G.sum (g₁, g₂)) h =
      modKernel U₁ A a₁ b₁ 𝔪 (Pi.single x.toCols₁ 1) P₁ g₁ h *
        modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h := by sorry

lemma modKernel_single_sum_right {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (h : G E s) (g₁ : G E s₁) (g₂ : G E s₂) :
    ν₀.val g₂.det * modKernel A' (U₁.sum U₂) b₁ (a₁ * a₂) 𝔪 (Pi.single y 1)
        (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂) h (G.sum (g₁, g₂)) =
      modKernel A' U₁ b₁ a₁ 𝔪 (Pi.single y.toRows₁ 1) P₁ h g₁ *
        modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ := by sorry

def upIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (w : PairFock E (s₁ ⊕ᵥ s₂) s') (q : (G E s₁ × G E s₂) × G E s') : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (G.sum q.1, q.2))

def downIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing)
    (w : PairFock E s (s₁ ⊕ᵥ s₂)) (q : (G E s₁ × G E s₂) × G E s) : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) w) (q.2, G.sum q.1))

lemma upIntegrand_add (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v + w) =
      upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v + upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by sorry

lemma upIntegrand_sub (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v - w) =
      upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v - upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by sorry

lemma exists_upIntegrand_bound (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    ∃ (N : ℕ) (D : ℝ), ∀ w : PairFock E (s₁ ⊕ᵥ s₂) s', fockMoment N w ≠ ⊤ →
      Integrable (upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
        ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s',
        ‖upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w q‖ ≤ D * (fockMoment N w).toReal := by sorry

lemma integrable_upIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    Integrable (upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) := by sorry

lemma exists_norm_integral_upIntegrand_sub_le (h𝔪 : Nonempty 𝔪.places)
    (hf₁ : f₁ ∈ U₁.rapidFunctions) (hf₂ : f₂ ∈ U₂.rapidFunctions)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    let μA : Measure ((G E s₁ × G E s₂) × G E s') :=
      (U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure
    ∃ (N : ℕ) (D : ℝ), ∀ v v' : PairFock E (s₁ ⊕ᵥ s₂) s',
      fockMoment N v ≠ ⊤ → fockMoment N v' ≠ ⊤ → fockMoment N (v' - v) ≠ ⊤ →
      ‖∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v q ∂μA -
          ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v' q ∂μA‖ ≤
        D * (fockMoment N (v' - v)).toReal := by sorry

lemma integrable_downIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : HasLeftInv y)
    {w : PairFock E s (s₁ ⊕ᵥ s₂)} (hw : IsSchwartzVector w) :
    Integrable (downIntegrand A' U₁ U₂ ν₀ γ b f₁ f₂ y w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure) := by sorry

lemma integral_upIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    (h_int : Integrable (upIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
      ∫ h : G E s', lift (pairThetaKer U₁ A a₁ b₁)
          (modDatum U₁ A 𝔪 (Pi.single x.toCols₁ 1) (polyVector (realSigns E (homSigns s₁ s')) P₁))
          f₁ h *
        lift (pairThetaKer U₂ A a₂ b₂)
          (modDatum U₂ A 𝔪 (Pi.single x.toCols₂ 1) (polyVector (realSigns E (homSigns s₂ s')) P₂))
          f₂ h ∂A.quotMeasure := by sorry

lemma integral_downIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    (h_int : Integrable (downIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s, downIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure =
      ∫ h : G E s, lift (pairThetaKer A' U₁ b₁ a₁).swap
          (modDatum A' U₁ 𝔪 (Pi.single y.toRows₁ 1) (polyVector (realSigns E (homSigns s s₁)) P₁))
          f₁ h *
        lift (pairThetaKer A' U₂ b₂ a₂).swap
          (modDatum A' U₂ 𝔪 (Pi.single y.toRows₂ 1) (polyVector (realSigns E (homSigns s s₂)) P₂))
          f₂ h ∂A'.quotMeasure := by sorry

lemma integral_sum_upIntegrand_eq_mul {a b₀ b₀' : AutChar E} {w : PairFock E (s₁ ⊕ᵥ s₂) s'}
    {v : PairFock E s (s₁ ⊕ᵥ s₂)} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} {c : ℂ} {g : G E s₁ × G E s₂}
    (h_theta : thetaIntegral (U₁.sum U₂) A a b₀ (modDatum (U₁.sum U₂) A 𝔪 Ψ w) (G.sum g) =
      c * ∫ k : G E s, pairTheta A' (U₁.sum U₂) b₀' a
        (modDatum A' (U₁.sum U₂) 𝔪 Ψ' v) (k, G.sum g) ∂A'.quotMeasure) :
    ∫ k : G E s', ∑ x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing,
        Ψ x • upIntegrand A U₁ U₂ ν₀ a b₀ f₁ f₂ x w (g, k) ∂A.quotMeasure =
      c * ∫ k : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • downIntegrand A' U₁ U₂ ν₀ a b₀' f₁ f₂ y v (g, k) ∂A'.quotMeasure := by sorry

end Kernels

section Edges

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ}
  {e₂ : GInf E s₂ → ℂ} {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
  {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
  {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
  {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
  {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}

lemma exists_integral_upIntegrand_eq_mul_integral_lift {ν₀ : I → AutChar E} {𝔪 : I → Modulus E}
    (h₁ : IsPairEdge a₁ b₁ e₁ e P₁) (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂)
    (hb : ∀ i : I, b₂ i * ν₀ i = b₁ i) (h𝔪 : ∀ i : I, Nonempty (𝔪 i).places)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    ∃ κ : ℂ, ∀ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing), HasLeftInv xᵀ →
      ∀ (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)),
      ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w q
          ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
        κ * ∫ g : G E s₂, f₂ g * pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1)
          e e₂ (pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e f₁) g
          ∂U₂.quotMeasure := by sorry

lemma pairTransposedLift_comp_pairLift_mul (h₁ : IsPairEdge a₁ b₁ e₁ e P₁)
    (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂) (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁ i * a₂ i)⁻¹ μ χ)
    (g : GL n' 𝔪.ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) :
    pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single (g.val * x).toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single (g.val * x).toCols₁ 1) e₁ e =
      χ g.val.det • (pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e) := by sorry

lemma pairLift_comp_pairTransposedLift_mul (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁' i * a₂' i)⁻¹ μ χ)
    (g : GL n 𝔪.ResidueRing) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) :
    pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single (y * g.val).toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single (y * g.val).toRows₁ 1) e₁ e' =
      χ g.val.det • (pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e') := by sorry

lemma integral_transposedLift_mul_transposedLift (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} (Ψ₁ : Matrix n₁ n 𝔪.ResidueRing → ℂ)
    (Ψ₂ : Matrix n₂ n 𝔪.ResidueRing → ℂ) (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)) :
    ∫ h : G E s, lift (pairThetaKer A' U₁ (b₁' i) (a₁' i)).swap
          (modDatum A' U₁ 𝔪 Ψ₁ (polyVector (realSigns E (homSigns s s₁)) P₁')) f₁ h *
        lift (pairThetaKer A' U₂ (b₂' i) (a₂' i)).swap
          (modDatum A' U₂ 𝔪 Ψ₂ (polyVector (realSigns E (homSigns s s₂)) P₂')) f₂ h
        ∂A'.quotMeasure =
      ∫ g : G E s₂, f₂ g * pairLift A' U₂ (b₂' i) (a₂' i) P₂' Ψ₂ e' e₂
        (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' Ψ₁ e₁ e' f₁) g ∂U₂.quotMeasure := by sorry

lemma integral_integral_sum_downIntegrand (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {ν₀ : AutChar E} (hb : b₁' i * ν₀ = b₂' i)
    {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y ≠ 0 → HasLeftInv y) {f₁ : U₁.Form e₁}
    {f₂ : U₂.Form (star e₂)} (hf₁ : f₁.val ∈ U₁.rapidFunctions) (hf₂ : f₂.val ∈ U₂.rapidFunctions) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • downIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) f₁ f₂ y
          (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
            (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')) (g, h)
        ∂A'.quotMeasure ∂U₁.quotMeasure.prod U₂.quotMeasure =
      ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y • ∫ g : G E s₂, f₂ g *
        pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂
          (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e' f₁) g
        ∂U₂.quotMeasure := by sorry

lemma ne_zero_of_norm_sq_eq {c : ℂ} {r : ℝ} (h : ‖c‖ ^ 2 = r) (hr : r ≠ 0) : c ≠ 0 := by sorry

variable (e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂') in

structure IsSquare (t : ℕ) (μ : InfinitePlace E → ℤ) (𝔪 : I → Modulus E) (ν : I → AutChar E)
    (χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ) : Prop where

  negCount_eq : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s

  card_eq : card n' = card n + 2 * t

  negCount_lt_half : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂)

  card_le_weight (τ : InfinitePlace E) : card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂)

  tame (i : I) : IsTameFor (𝔪 i) (ν i) μ (χ i)

  edge₁ : IsPairEdge a₁ b₁ e₁ e P₁

  edge₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂

  edge₁' : IsPairEdge b₁' a₁' (star e') (star e₁) P₁'

  edge₂' : IsPairEdge b₂' a₂' e' e₂ P₂'

  spaceChar_mul_up (i : I) : (a₁ i).spaceChar (card n₁) * (a₂ i).spaceChar (card n₂) =
    (ν i).baseChange⁻¹

  spaceChar_mul_down (i : I) :
    (a₁' i).spaceChar (card n₁) * (a₂' i).spaceChar (card n₂) = (ν i).baseChange⁻¹

  spaceChar_mul_first (i : I) : (b₁ i).spaceChar (card n') * (b₁' i).spaceChar (card n) =
    (ν i).baseChange⁻¹

  spaceChar_mul_second (i : I) :
    (b₂ i).spaceChar (card n') * (b₂' i).spaceChar (card n) = (ν i).baseChange⁻¹

end Edges

theorem exists_sum_pairLift_comp_pairTransposedLift_eq_smul
    (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {t : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' t μ 𝔪 ν χ) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e'
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℂ, ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      C * lValueProd (𝔪 i).places (ν i) t ≠ 0 ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          ∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y =
            (κ / c) • ∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x := by sorry

theorem equivariant_and_exists_sum_eq_of_areMatched {E n n' n₁ n₂ : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {t : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' t μ 𝔪 ν χ) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e'

    (∀ (i : I) (g : GL n' (𝔪 i).ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing),
      Θ i (g.val * x) = χ i g.val.det • Θ i x) ∧
    (∀ (i : I) (g : GL n (𝔪 i).ResidueRing) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing),
      Θ' i (y * g.val) = χ i g.val.det • Θ' i y) ∧

    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℂ, ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      C * lValueProd (𝔪 i).places (ν i) t ≠ 0 ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          ∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y =
            (κ / c) • ∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x := by sorry

lemma one_square_identity_of_isEdgeFamily (A' : Space E n s) (A : Space E n' s')
    (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {k₁ : Bool → GInf E s₁ → ℂ} {k₂ : Bool → GInf E s₂ → ℂ} {d : Bool}
    {k : Bool → GInf E s' → ℂ} {Φ₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {Φ₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ} {k' : Bool → GInf E s → ℂ}
    {Φ₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {Φ₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    {a b : I → ∀ (m : Type) [Fintype m], AutChar E} {ν : I → AutChar E} {𝔪 : I → Modulus E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h₂ : IsEdgeFamily b k₂ k d Φ₂) (h₁ : IsEdgeFamily a k₁ k (!d) Φ₁)
    (h₂' : IsEdgeFamily a k' k₂ (!d) Φ₂') (h₁' : IsEdgeFamily b k' k₁ d Φ₁') (σ : n ⊕ n' ≃ n₁ ⊕ n₂)
    (h_signs : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s) (t : ℕ)
    (h_rank : card n' = card n + 2 * t) (h_few_neg : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂))
    {μ : InfinitePlace E → ℤ}
    (hμ : ∀ τ : InfinitePlace E, card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂))
    (h_tame : ∀ i : I, IsTameFor (𝔪 i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n₁ + card n₂ → a i p * b i q = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modTransposedLift U₂ A (b i) Φ₂ (Pi.single x.toCols₂ 1) (k !d) (k₂ !d) ∘ₗ
        modLift U₁ A (a i) Φ₁ (Pi.single x.toCols₁ 1) (k₁ !d) (k !d)
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modLift A' U₂ (a i) Φ₂' (Pi.single y.toRows₂ 1) (k' !d) (k₂ !d) ∘ₗ
        modTransposedLift A' U₁ (b i) Φ₁' (Pi.single y.toRows₁ 1) (k₁ !d) (k' !d)
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      c ≠ 0 ∧
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      ∀ (f : U₁.Form (k₁ !d)) (l : U₂.Form (k₂ !d) →ₗ[ℂ] ℂ),
        SquareLaw (χ i) σ (κ / c) (fun x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing ↦ l (Θ i x f))
          (fun y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing ↦ l (Θ' i y f)) := by sorry

end New.Exchange

end
