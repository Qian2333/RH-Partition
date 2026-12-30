import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.DualPair.GaloisLaw
import New.Derivatives.Vacuum.ShortVectors
import New.UpperBound.Seesaw.AdmissibleCombinations

section ConjugatesOfJets

open Real Fintype MvPowerSeries New.Space New.stdLattice LinearMap Function Subtype NeZero
  New.WeilData

structure New.Parameters.IsJetConjugation {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) (σ : Gal(ℂ/K P))
    (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V) : Prop where

  norm_scale_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹

  scalesTranslations : V.ScalesTranslations σ b L

  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f)

lemma New.Space.map_selfDualAddChar_of_isJetConjugate {E : Type} [Field E] [CMType E] [WeilData E]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (NumberField.InfinitePlace E)} {t t' : ℂ} {b : 𝔸f E}
    {F F' : 𝒮 (stdSpace E Unit)} (hF : F ∈ (stdSpace E Unit).finitePart)
    (hF' : F' ∈ (stdSpace E Unit).finitePart) (hF_ne : F ≠ 0) (ht : t ≠ 0)
    (h_conj : ∀ x : Unit → 𝔸f E, IsJetConjugate σ e t t'
      ((stdSpace E Unit).ϱ (finVec x) F) ((stdSpace E Unit).ϱ (finVec (b • x)) F'))
    (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z) := by sorry

theorem New.Parameters.exists_isJetConjugation {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [hV : V.IsStd]
    (σ : Gal(ℂ/K P)) :
    ∃ (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V), IsJetConjugation V σ t b L := by sorry

lemma New.Parameters.norm_multiplierRatio {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (σ : Gal(ℂ/K P)) (g : Gf (E P s) n) : ‖multiplierRatio σ g‖ = 1 := by sorry

namespace New.Parameters.IsJetConjugation

lemma eq_zero_of_map_eq_zero {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [hV : V.IsStd] {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (h_zero : L f = 0) : f = 0 := by sorry

lemma map_apply_finVec {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (x : n → 𝔸f (E P s)) :
    σ (f (finVec x)) = L f (finVec (b • x)) := by sorry

theorem exists_map_schrodingerOp {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [V.IsStd]
    {R : Set (FinPlace (E P s))} (hR : R.IsConjDisjoint) :
    ∃ c ≠ (0 : ℂ), ∃ u : unitary (𝔸f (E P s)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f (E P s)) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by sorry

end New.Parameters.IsJetConjugation

lemma New.Parameters.norm_vacuumFn_vecAtPoint_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (W : Space (E P s) n 1) (γ : n → P.E s) :
    ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π / √P.d * ‖W.archCoords γ‖ ^ 2)) := by sorry

lemma New.Parameters.exists_intCast_eq_norm_archCoords_sq {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)) :
    ∃ m : ℤ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by sorry

lemma New.Parameters.one_le_norm_archCoords_sub {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ δ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s))
    (hδ : ∀ i : n, finCoord (W.vecAtPoint δ) i ∈ Ô (P.E s)) (h_ne : γ ≠ δ) :
    1 ≤ ‖W.archCoords γ - W.archCoords δ‖ := by sorry

lemma New.exp_neg_pi_div_mul_sq_le {a : ℝ} (ha : 0 < a) (t D : ℝ) :
    exp (-(π / a * t ^ 2)) ≤ exp (a * D ^ 2) * exp t ^ (-D) := by sorry

lemma New.sqrt_mul_sq_add_le_of_le {d M δ : ℕ} (hδ : δ ≤ 2 * M) :
    √d * (δ + 1) ^ 2 + (δ * 2 + δ) ≤ (2 : ℕ) * ((2 * d + 6) * (M + 1) ^ 2) := by sorry

lemma New.Parameters.norm_omega_vac_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (V : Space (E P s) n 1) (g : G (P.E s) (1 : n → ℤˣ)) (y : n → 𝔸 (P.E s)) :
    ‖V.ω g V.vacElem y‖ ≤ exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2) := by sorry

namespace New.Parameters.IsJetConjugation

theorem norm_map_intVacuum_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ}
    {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ t b L) [hV : V.IsStd]
    (x : n → 𝔸f (E P s)) (g : Gf (E P s) n) (y : n → 𝔸 (E P s)) :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))) y‖ ≤
      exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by sorry

end New.Parameters.IsJetConjugation

end ConjugatesOfJets

namespace New

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  Seesaw

lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by sorry

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

def HasConjugateGrowth {ι : Type*} [Fintype ι] (σ : ℂ → ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ) (L : ℕ)
    (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ),
    ∑ i : ι, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)

lemma integral_exp_neg_inv_mul_normalizedVolume {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 < a) :
    ∫ y : ι → ℂ, exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by sorry

lemma norm_integral_normalizedVolume_le {ι : Type} [Fintype ι] [DecidableEq ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ} (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by sorry

lemma norm_realVac {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    ‖realVac y‖ = exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by sorry

lemma Parameters.jet_jetSeries_mul (V : Space (P.E s) (n' × n) (homSigns 1 1)) (c a : ℂ)
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) (F : 𝒮 V) :
    jet ℂ Q (V.jetSeries (c * a) F) = jet ℂ (aeval (c • X) Q) (V.jetSeries a F) := by sorry

lemma Parameters.map_jet_eq_integral {V : Space (P.E s) (n' × n) (homSigns 1 1)} {σ : Gal(ℂ/P.K)}
    {t : ℂ} {F F' : 𝒮 V} (h_conj : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t F F')
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) :
    σ (jet ℂ Q (V.jetSeries (P.jetScale s) F)) =
      ∫ y : P.Φ s × n' × n → ℂ,
        eval (t • star y) (rename (Prod.map (placePerm s σ) id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * F' (realVec y) ∂normalizedVolume (P.Φ s × n' × n) := by sorry

lemma Parameters.norm_jet_translate_le (V : Space (P.E s) (n' × n) (homSigns 1 1)) [V.IsStd]
    (σ : Gal(ℂ/P.K)) {c : ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (_hA : 0 ≤ A) (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V)))))‖ ≤
      exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by sorry

def Parameters.IsVacuumCombination {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  ∃ r : (n → 𝔸f (P.E s)) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B) ∧
    f = ∑ x ∈ r.support, r x • V.finHeisenbergOp x (intVacuum V)

lemma Parameters.isVacuumCombination_of_isAdmissibleCombination {n : Type*} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))} {q d : ℕ}
    {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (intVacuum V)) A q d
      True B f) :
    P.IsVacuumCombination V B f := by sorry

lemma Parameters.isVacuumCombination_finHeisenbergOp {n : Type*} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombination V 1 (V.finHeisenbergOp x (intVacuum V)) := by sorry

noncomputable def Parameters.jetSizeBound (s : ℕ) (n n' : Type*) [Fintype n] [Fintype n'] (B : ℝ)
    (L : ℕ) (w : ℝ) : ℝ :=
  B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)

omit [DecidableEq n] [DecidableEq n'] in

lemma Parameters.jetSizeBound_eq (B : ℝ) (L : ℕ) (w : ℝ) :
    P.jetSizeBound s n n' B L w =
      B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n)) := by sorry

lemma Parameters.norm_map_pairChar {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    (σ : Gal(ℂ/P.K)) (g : Gf (P.E s) n) (h : Gf (P.E s) n') :
    ‖σ (pairChar a b (((1, g), (1, h)) : G (P.E s) 1 × G (P.E s) 1))‖ = 1 := by sorry

lemma Parameters.norm_jet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (hA : 0 ≤ A) (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A) :
    ‖σ (jet ℂ Q (jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (c * P.jetScale s)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L w * A := by sorry

lemma sqrt_prod_pow_le_exp {Φ : Type*} [Fintype Φ] (I : Finset ℕ) (ρ : Φ → ℕ → NNReal)
    (l : Φ × ℕ → ℕ) {L u R : ℝ} (hL : 0 < L)
    (h_sum : ∑ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) ≤ exp u * (2 * L + 2) * R) :
    √(∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)) ≤
      exp ((∑ τ : Φ, ∑ i ∈ I, (l (τ, i) / L + log (l (τ, i)).factorial + l (τ, i) * u)) / 2 +
        L * R) := by sorry

noncomputable def schurGrowthExponent (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type} [Fintype Φ]
    (κ : Φ → ℕ → ℕ) (L : ℕ) (u : ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u)) / 2

lemma Parameters.hasConjugateGrowth_schurCoeffPoly {κ : P.Φ s → ℕ → ℕ} {eb e : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : ℝ) :
    HasConjugateGrowth σ (schurCoeffPoly y ξ) (exp u) L (schurGrowthExponent n n' κ L u)
      √(weylNormSq (σ ∘ ξ)) := by sorry

lemma Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ} (hκ : IsLiftWeight n n' κ eb e) (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (c * P.jetScale s)
          (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)) *ᵥ ξ))) ≤
      P.jetSizeBound s n n' B L (schurGrowthExponent n n' κ L (log (‖σ c‖ ^ 2 / P.bigOmega s))) *
        √(weylNormSq (σ ∘ ξ)) := by sorry

end New
