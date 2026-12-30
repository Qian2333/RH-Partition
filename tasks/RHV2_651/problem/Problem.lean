import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.General.LinearAlgebra.BlockEmbeddings
import New.Determinant.Exchange.MatchingPartners

noncomputable section

section RowStabilizer

open Matrix MulAction

namespace New.Rows

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N]

abbrev FixesColsOff (e : r ↪ N) (z : Matrix N N R) : Prop :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

def rowStabilizer (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N) : Subgroup (GL N R) :=

  Subgroup.copy (s := {A : GL N R | FixesColsOff e A.1 ∧ w * A.1.map φ = w})
    (stabilizer (GL N R) (1 - inclMatrix R e * (inclMatrix R e)ᵀ) ⊓
      ((stabilizer (Matrix N N S)ᵐᵒᵖˣ w.row).comap Units.opEquiv.symm.toMonoidHom).unop.comap
        (GeneralLinearGroup.map φ))
    rfl

open scoped Classical in

def columnDatum (χ : MulChar R ℂ) (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N)
    (σ : Matrix N r R) : ℂ :=
  if w * map σ φ = w * inclMatrix S e then χ (submatrix σ e id).det else 0

open scoped Classical in

lemma columnDatum_mul_ite_eq_ite_mem_rowStabilizer (χ : MulChar R ℂ) (φ : R →+* S)
    (w : Matrix c N S) (e : r ↪ N) {F : Matrix N a R → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix N a R, F (A.val * y) = F y) (y : Matrix N a R)
    (z : Matrix N N R) :
    columnDatum χ φ w e (z.submatrix id e) * (if FixesColsOff e z then F y else 0) =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = z then χ z.det * F (z⁻¹ * y) else 0 := by sorry

end New.Rows

end RowStabilizer

namespace New.Rows

open NumberField Matrix Finset MeasureTheory Ideal.Quotient Exchange Subgroup IsLevel Fock Space

variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b]

lemma isRapid_modKernel {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E} (S : Space E n s)
    (V : Space E b t) (a β : AutChar E) (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix b n 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix b n 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y)
    (P : MvPolynomial (NumberField.InfinitePlace E × b × n) ℂ) (h : G E t) :
    S.IsRapid fun g : G E s ↦ modKernel S V a β 𝔪 Ψ P g h := by sorry

lemma hasLeftInv_of_isUnit_det_toRows₁ {R m k : Type} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {y : Matrix (m ⊕ k) m R} (hy : IsUnit y.toRows₁.det) :
    HasLeftInv y := by sorry

omit [WeilData E] in

lemma areMatched_det_mul {𝔪 : Modulus E} (χ : MulChar 𝔪.ResidueRing ℂ)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y) :
    AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹
      (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
      (fun y : Matrix (b ⊕ n) b 𝔪.ResidueRing ↦ χ y.toRows₁.det * Ψ' y.toRows₂) := by sorry

lemma integrable_and_mul_stdClassSum_eq_integral_mul {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s) {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) (χ : MulChar 𝔪.ResidueRing ℂ) {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {h' : Gf E b} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ →
      c * stdClassSum (stdLevel E n) (K Φ) =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    Integrable (fun x : G E t ↦
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
      modKernel V' W' a β' 𝔪 Ψ' P x g) V'.quotMeasure ∧
    c * stdClassSum (stdLevel E n)
      (K fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) =
      ∫ x : G E t, modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
        modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by sorry

lemma mul_stdClassSum_eq_integral_mul_modKernel {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s) {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) {χ : MulChar 𝔪.ResidueRing ℂ} {coef : Gf E b → ℂ} {F : G E t → ℂ}
    {c₀ : ℂ} (hF : ∀ x : G E t, c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' *
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h') = F x)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E b → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ → ∀ h' : Gf E b,
      c * stdClassSum (stdLevel E n) (K Φ h') =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    c * c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' * stdClassSum (stdLevel E n) (K
        (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
          h')) =
      ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by sorry

lemma integral_mul_modKernel_sum_translates {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s)
    {a β' : AutChar E} {wt : InfinitePlace E → ℤ} (hβ' : β'.HasWeight wt 1) {F : G E t → ℂ}
    (hF : F ∈ V'.rapidFunctions) (hF_level : HasLevel F (stdLevel E b)) {𝔪' : Modulus E}
    (h_le : 𝔪'.ideal ≤ 𝔪.ideal) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (g : G E s) :
    ∫ x : G E t, F x * modKernel V' W' a β' 𝔪' (fun y : Matrix n b 𝔪'.ResidueRing ↦
        ∑ γ : GL b 𝔪.ResidueRing, ψ (y.map (factor h_le) * γ.1)) P x g ∂V'.quotMeasure =
      Fintype.card (GL b 𝔪.ResidueRing) *
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure := by sorry

open scoped Classical in
omit [WeilData E] in

lemma stdClassSum_tower {𝔪 : Modulus E} (H : Subgroup (GL b 𝔪.ResidueRing)) {f f₀ : Gf E b → ℂ}
    (right_inv : stdLevel E b ≤ rightStabilizer f) (left_inv₀ : (stdSpace E b).Γf.FixesLeft f₀)
    (right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer f₀)
    (sum_eq : ∀ h : Gf E b, f h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, f₀ (h * (liftMod q.out).1)) :
    stdClassSum (𝔪.levelOfSubgroup H) f₀ = stdClassSum (stdLevel E b) f := by sorry

abbrev signedRowSubst (s : n → ℤˣ) (c d : InfinitePlace E → Matrix b b ℂ) :
    MvPolynomial (InfinitePlace E × b × n) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × b × n) ℂ :=
  MvPolynomial.aeval fun ((τ, k, j) : InfinitePlace E × b × n) ↦
    ∑ i : b, (if s j = 1 then c τ i k else d τ k i) • MvPolynomial.X (τ, i, j)

seal Finset.sum in
omit [WeilData E] in

lemma realPairWeil_ratEmbed_inv_polyVector {s : n → ℤˣ} (γ : InfinitePlace E → ℤ)
    (δ : U (stdSpace E b).J) (P : MvPolynomial (InfinitePlace E × b × n) ℂ) :
    realPairWeil (s := s) (s' := 1) γ 0 (1, ((stdSpace E b).ratEmbed δ⁻¹).1)
        (polyVector (realSigns E (homSigns s 1)) P) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) •
        polyVector (realSigns E (homSigns s 1))
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) := by sorry

lemma modKernelStdSpace_stdEmbFin_mul {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hα : α.HasWeight γ ψ) (W : Space E n s)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × b × n) ℂ)
    (δ : U (stdSpace E b).J) (g : G E s) (h : Gf E b) :
    modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) *
        modKernelStdSpace W α β 𝔪 Ψ
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) g h := by sorry

lemma fixesLeft_modKernelStdSpace {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × n) ℂ} {g : G E s}
    {W : Space E n s} (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := s) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns s 1)) P) = polyVector (realSigns E (homSigns s 1)) P)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) :
    (stdSpace E b).Γf.FixesLeft (modKernelStdSpace W α β 𝔪 Ψ P g) := by sorry

lemma stdClassSum_rowStabilizer_eq {𝔪 : Modulus E} {r c S : Type} [Fintype r] [DecidableEq r]
    [CommRing S] {ε : n ⊕ b → ℤˣ} {α β : AutChar E} {γ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × (n ⊕ b)) ℂ} {g : G E ε} {W : Space E (n ⊕ b) ε}
    (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := ε) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns ε 1)) P) = polyVector (realSigns E (homSigns ε 1)) P)
    (φ : 𝔪.ResidueRing →+* S) (w : Matrix c b S) (e : r ↪ b) {F : Matrix b n 𝔪.ResidueRing → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix b n 𝔪.ResidueRing, F (A.val * y) = F y) :
    stdClassSum (𝔪.levelOfSubgroup (rowStabilizer φ w e))
        (modKernelStdSpace W α β 𝔪 (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
          columnDatum χ φ w e (x.toCols₂.submatrix id e) *
            if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0) P g) =
      stdClassSum (stdLevel E b) (modKernelStdSpace W α β 𝔪
        (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)) P g) := by sorry

end New.Rows

end
