import Lib.PadicHodge.Kisin.PeriodMatrixBasis

namespace New.Lift.Chart

open Period BPlus Algebra Matrix MulSemiringAction Function Witt RingHom Ideal Quotient PreTilt
open WittVector renaming constantCoeff → π

variable {p : ℕ} [ThePrime p] {d : Type _} {c : Chart} [Fintype d] [DecidableEq d]

lemma exists_det_ne_zero {S D : Type*} [CommRing S] [Semiring D] [Nontrivial D] (R : S →+* D)
    (X : Set (d → S)) (h_sep : ∀ t : d → S, (∀ x ∈ X, R (t ⬝ᵥ x) = 0) → ∀ i : d, R (t i) = 0) :
    ∃ N : Matrix d d S, R (det N) ≠ 0 ∧ ∀ k : d, N k ∈ X := by sorry

lemma _root_.New.exists_mulVec_eq_zero_and_forall_comp_eq {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] {M : Matrix d d R} (h_det : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧ ∀ g : R →+* R, M *ᵥ g ∘ a = 0 → g ∘ a = a := by sorry

lemma exists_det_ne_zero_and_mulVec_eq_coord {Q : Matrix d d Ainf}
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0) :
    ∃ (N : Matrix d d c.S) (σ : d → c.adicBasis.Index) (τ : d → d),
      π N.det.val ≠ 0 ∧
      ∀ (k : d) (t : d → c.S),
        (N *ᵥ t) k = c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (t i : Ainf)) (τ k)) := by sorry

lemma _root_.RingHom.map_det_eq_zero_of_map_mulVec_eq_zero {S T : Type*} [CommRing S]
    [CommRing T] (ψ : S →+* T) {M : Matrix d d S} {s : d → S}
    (hMs : ∀ k : d, ψ ((M *ᵥ s) k) = 0) {ν : d} (hν : ψ (s ν) = 1) : ψ M.det = 0 := by sorry

omit [DecidableEq d] in

lemma map_mulVec_comp_eq_zero_of_eq_mul_smul {Q ρ C : Matrix d d Ainf} {m : FrobGal}
    {a : d → OFlat} (hC : C = ρ * m • Q) (ha : Q.map π *ᵥ a = 0) :
    C.map π *ᵥ toRingHom FrobGal OFlat m ∘ a = 0 := by sorry

lemma not_dvd_det_of_frobenius {Q ρ : Matrix d d Ainf} {B : Matrix d d c.S}
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0)
    (hφ : Q * B.map (↑) = ρ * ((Multiplicative.ofAdd 1, 1) : FrobGal) • Q) (hB : π B.det.val ≠ 0)
    (hgal : ∀ g : Gp p, (∀ s : c.S, g • s.val = s) → ∃ ρ' : Matrix d d Ainf,
       Q = ρ' * ((1, g) : FrobGal) • Q) :
    ¬↑p ∣ Q.det := by sorry

lemma mul_smul_mul_smul_eq_smul_map_of_mul_eq {U Z : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) (m : FrobGal) (ρ : Matrix d d Ainf)
    (F : Matrix d d BPlus) (w : BPlus) (r : Ainf) (hU : ρ.map ainfToBPlus * m • U = U * F)
    (hE : w * ainfToBPlus (m • c.E.val) = ainfToBPlus (c.E.val * r)) :
    U * w ^ h • (F * m • Z) = c.E.val ^ h • (r ^ h • ρ * m • Q).map ainfToBPlus := by sorry

lemma map_dvd_of_forall_mul_eq_smul_map {U U' : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hUU' : U * U' = (c.E * tau) ^ h • 1)
    (hQ : ∀ {X : Matrix d d Ainf} {Y : Matrix d d BPlus},
      U * Y = c.E.val ^ h • X.map ainfToBPlus → ∃ L : Matrix d d Ainf, Q * L = X) :
    Q.map ainfToBPlus ∣ U := by sorry

lemma constantCoeff_det_ne_zero {Q : Matrix d d Ainf} {B : Matrix d d c.S} {v : Ainfˣ}
    (hQ₀ : Q.det ≠ 0) (hB : Q.map frobEnd = v • (Q * B.map (↑))) :
    π B.det.val ≠ 0 := by sorry

lemma exists_mul_map_eq_frobenius_smul {U Z F : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    {v : Ainfˣ} {u : BPlus} (hZ : ∀ i j : d, Z i j ∈ c.bicommutant)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hF : ∀ i j : d, F i j ∈ c.bicommutant) (hφU : U.map frobEnd = v • (U * F))
    (hu : u ∈ c.bicommutant) (huE : u * ainfToBPlus (c.φ c.E) = 1) :
    ∃ B : Matrix d d c.S, Q * B.map (↑) = (v⁻¹ • 1) * ((.ofAdd 1, 1) : FrobGal) • Q := by sorry

lemma IsPeriodMatrix.exists_mul_smul_eq_of_fixesThetaZ {U Z : Matrix d d BPlus}
    {Q : Matrix d d Ainf} {h : ℕ} {v : Ainfˣ} (hU : c.IsPeriodMatrix U h v)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) {g : Gp p} (hg : c.FixesThetaZ g) :
    ∃ ρ : Matrix d d Ainf,
      U * g • Z = c.E.val ^ h • (ρ * ((1, g) : FrobGal) • Q).map ainfToBPlus := by sorry

lemma constantCoeff_eq_zero_of_p_dvd_mulVec {U Z : Matrix d d BPlus} {Q : Matrix d d Ainf}
    {h : ℕ} {q : BPlus} (hQ₀ : Q.det ≠ 0) (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hq : q ∈ c.bicommutant) (hqp : q * p = 1)
    (s : d → c.S) (hs : ∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (s i : Ainf)) j) (i : d) :
    π (s i).val = 0 := by sorry

lemma IsPeriodMatrix.exists_eq_mul_smul_of_forall_smul_eq {U Z : Matrix d d BPlus}
    {Q : Matrix d d Ainf} {h : ℕ} {v : Ainfˣ} (hU : c.IsPeriodMatrix U h v)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (g : Gp p) (hg : ∀ s : c.S, g • s.val = s) :
    ∃ ρ : Matrix d d Ainf, Q = ρ * ((1, g) : FrobGal) • Q := by sorry

lemma exists_mul_eq_of_mul_eq_smul {U : Matrix d d BPlus} {Q : Matrix d d Ainf} {h : ℕ}
    (hQ₀ : Q.det ≠ 0)
    (hdvd : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x)
    (hp : ¬↑p ∣ Q.det) {X : Matrix d d Ainf} {Y : Matrix d d BPlus}
    (hY : U * Y = c.E.val ^ h • X.map ainfToBPlus) :
    ∃ L : Matrix d d Ainf, Q * L = X := by sorry

lemma IsPeriodMatrix.exists_frame {U : Matrix d d BPlus} {h : ℕ} {v : Ainfˣ}
    (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q L : Matrix d d Ainf) (Z Z' : Matrix d d BPlus) (B : Matrix d d c.S),
      Q * L = tau ^ h • 1 ∧
      (∀ (i : d) (j : d), Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      Z' * Z = c.E.val ^ h • 1 ∧
      Q.map frobEnd = v • (Q * B.map (↑)) ∧
      ∀ g : Gp p, c.FixesThetaZ g → ∃ G : Matrix d d Ainf,
        g • Z = Z * Matrix.map G ainfToBPlus := by sorry

end New.Lift.Chart
