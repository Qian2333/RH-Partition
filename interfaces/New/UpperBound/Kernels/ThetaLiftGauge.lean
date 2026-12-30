import Lib.Weil.DualPair.KernelLaws
import New.Derivatives.Vacuum.Divisibility
import New.UpperBound.Kernels.JetConjugatesAndBounds

section OneLift

open New G Matrix Function Kernel Fintype NeZero Parameters IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

section Raises

variable {c : ℝ} {K : Subgroup (Gf (P.E s) n)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {S : Type*} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

lemma New.weylGauge_add_le_max (g : Gf (P.E s) n) (ξ η : WeylIndex n κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by sorry

def New.Kernel.raises (d : Gf (E P s) n) (d' : Gf (E P s) n') (c : ℝ) : AddSubmonoid S where
  carrier :=
    {Φ : S | ∀ (g : Gf (P.E s) n) (h : Gf (P.E s) n') (ξ : WeylIndex n κ → ℂ),
      weylGauge κ ea (h * d') (k.jetMap (k.ω (g, h) Φ) ξ) ≤ max c 0 * weylGauge κ e (g * d) ξ}
  add_mem' hΦ hΨ g h ξ := by
    simp only [map_add, LinearMap.add_apply]
    exact (weylGauge_add_le_max _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))
  zero_mem' := by simp [weylGauge, mul_nonneg]

lemma New.Kernel.smul_mem_raises {B : ℝ} {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B' : ℝ} {Φ : S} {d : Gf (P.E s) n} {d' : Gf (P.E s) n'} {z : ℂ}
    (hΦ : Φ ∈ k.raises (p := p) d d' B) (hz : ‖(ιₚ z : ℂ_[p])‖ * B ≤ B') :
    z • Φ ∈ k.raises (p := p) d d' B' := by sorry

lemma New.Kernel.omega_mem_raises_iff {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B : ℝ} {Φ : S} {d g₀ : Gf (P.E s) n} {d' h₀ : Gf (P.E s) n'} :
    k.ω (g₀, h₀) Φ ∈ k.raises (p := p) (g₀ * d) (h₀ * d') B ↔ Φ ∈ k.raises (p := p) d d' B := by sorry

end Raises

noncomputable def New.diagonalWeight {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) : ℝ :=
  ∏ τ : NumberField.InfinitePlace (P.E s),
    (∏ b : n, ‖u τ b‖) ^ e τ *
      ∏ h : Fin (card n), ∏ j : Fin (κ τ h), ∏ t : Fin h, ‖u τ ((i τ).val h j t)‖

lemma New.diagonalWeight_nonneg {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) :
    0 ≤ diagonalWeight e u i := by sorry

lemma New.diagonalWeight_one {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ) (i : WeylIndex n κ) :
    diagonalWeight e (1 : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) i = 1 := by sorry

namespace New.Parameters

lemma pairWeil_mem_standardData {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : NumberField.RingOfIntegers P.K}
    {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ')
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) {g : Gf (P.E s) n}
    {h : Gf (P.E s) n'} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace (E P s) n) (stdSpace (E P s) n') a b ((1, g), 1, h) f ∈
      standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ := by sorry

lemma omega_mem_raises_of_schurJet_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      diagonalWeight ea u i' *
        ‖ιₚ
          (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f) i' i)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by sorry

lemma omega_mem_raises_of_jet_minorProd_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (w : P.Φ s → n → ℕ → valRingCp p),
      diagonalWeight ea u i' *
        ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (col : n) (l : ℕ) ↦ (w τ col l : ℂ_[p]))
          ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f).map ιₚ)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by sorry

lemma mem_raises_of_standardData {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0)
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) :
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
        ((‖ιₚ c‖ / ‖ιₚ (star (δ : ℂ) * P.d)‖) ^ boxes κ (card n')) := by sorry

lemma mem_raises_predictedDivisibility {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp : chiK P.d p ≠ 1) (hc : ‖ιₚ c‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ)) := by sorry

lemma smul_mem_raises_of_dvd {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e} {N d M : ℕ} [NeZero N]
    (f : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N)
    (hc : ‖ιₚ c‖ ≤ 1) (hM_dvd : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises (p := p) 1 1 1 := by sorry

end New.Parameters

end OneLift

namespace New.Parameters

open NumberField Fintype Ideal Seesaw Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

lemma absNorm_span_natCast_eq_pow_numInfPlaces (k : ℕ) :
    absNorm (span {(k : 𝓞 (P.E s))}) = k ^ (2 * Core.numInfPlaces (P.E s)) := by sorry

lemma _root_.New.Modulus.card_residueRing_le {k : ℕ} (hk_mem : (k : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hk : 0 < k) : Nat.card 𝔪.ResidueRing ≤ k ^ (2 * Core.numInfPlaces (P.E s)) := by sorry

lemma smul_schrodingerOp_mem_standardData {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (E P s) n ε) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hNq : ((N * q : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hΨ : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hlq : ¬l ∣ q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card n) : ℕ) : ℂ) •
        V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V) ∈ standardData (p := l) V N := by sorry

lemma vacuumScale_pow_smul_vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val =
      ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).schrodingerOp 𝔪.places
        (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) := by sorry

lemma smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hqN : ((q * N : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix n' n 𝔪.ResidueRing, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) : ℕ) : ℂ) •
        P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val ∈
      standardData (p := l) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N := by sorry

lemma isAdmissibleCombination_vacuumDatum_of_sum_le {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ x : n' × n → 𝔪.ResidueRing, ‖σ (Ψ (vecToMatrix x))‖ ≤ B) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) B
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by sorry

lemma isAdmissibleCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by sorry

lemma isVacuumCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
      (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by sorry

lemma isAdmissibleCombination_vacuumDatum_indicator (y₀ : Matrix n' n 𝔪.ResidueRing) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) 1
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 (Pi.single y₀ 1)).val) := by sorry

end New.Parameters
