import New.Derivatives.Sharpness.OneCurve

section LeastValuation

open MvPowerSeries Finset Nat

namespace New

section LowestTerm
variable {X R : Type} [CommRing R]

def IsLowestTerm (w : X → ℕ) (f : MvPowerSeries X R) (m : X →₀ ℕ) (c : R) : Prop :=
  ∀ d : X →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = (monomial m c).coeff d

lemma IsLowestTerm.mul {w : X → ℕ} {f g : MvPowerSeries X R} {D D' : X →₀ ℕ} {c d : R}
    (hf : IsLowestTerm w f D c) (hg : IsLowestTerm w g D' d) :
    IsLowestTerm w (f * g) (D + D') (c * d) := by sorry

end LowestTerm

lemma IsLowestTerm.prod {X R ι : Type} [Fintype X] [CommRing R] {w : X → ℕ} {s : Finset ι}
    {f : ι → MvPowerSeries X R} {α : ι → X →₀ ℕ} {c : ι → R}
    (hf : ∀ i ∈ s, IsLowestTerm w (f i) (α i) (c i)) :
    IsLowestTerm w (∏ i ∈ s, f i) (∑ i ∈ s, α i) (∏ i ∈ s, c i) := by sorry

lemma IsLowestTerm.pow {X R : Type} [Fintype X] [CommRing R] {w : X → ℕ} {f : MvPowerSeries X R}
    {α : X →₀ ℕ} {c : R} (hf : IsLowestTerm w f α c) (k : ℕ) :
    IsLowestTerm w (f ^ k) (k • α) (c ^ k) := by sorry

noncomputable def copySubst {X K R : Type} [Fintype X] [Fintype K] [CommRing R] (a : K → R) :
    MvPowerSeries X R →ₐ[R] MvPowerSeries (X × K) R :=
  substAlgHom (a := fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k))
    (hasSubst_of_constantCoeff_zero (by simp))

section copySubst
variable {X K R : Type} [Fintype X] [Fintype K] [CommRing R]

lemma hasSubst_sum_smul_X (a : K → R) :
    HasSubst fun x : X ↦ ∑ k : K, a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R) := by sorry

lemma copySubst_apply (a : K → R) (F : MvPowerSeries X R) :
    copySubst a F = F.subst fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k) := by sorry

lemma pderiv_copySubst (a : K → R) (F : MvPowerSeries X R) (x : X) (k : K) :
    pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by sorry

lemma map_copySubst {S : Type} [CommRing S] (f : R →+* S) (a : K → R) (F : MvPowerSeries X R) :
    map f (copySubst a F) = copySubst (fun k : K ↦ f (a k)) (map f F) := by sorry

lemma killCompl_copySubst (a : K → R) (F : MvPowerSeries X R) (k : K) :
    killCompl (Function.Embedding.sectL X k) (copySubst a F) = rescale (fun _ : X ↦ a k) F := by sorry

lemma rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries X R) :
    rescale (fun _ : X × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : X ↦ r) F) := by sorry

lemma mapDomain_fst_apply (γ : X × K →₀ ℕ) (x : X) :
    γ.mapDomain Prod.fst x = ∑ k : K, γ (x, k) := by sorry

lemma prod_factorial_mapDomain_fst (γ : X × K →₀ ℕ) :
    ∏ x : X, (γ.mapDomain Prod.fst x)! =
      (∏ y : X × K, (γ y)!) * ∏ x : X, multinomial univ fun k : K ↦ γ (x, k) := by sorry

lemma prod_factorial_mul_coeff_copySubst (a : K → R) (F : MvPowerSeries X R) (γ : X × K →₀ ℕ) :
    (∏ y : X × K, ((γ y)! : R)) * coeff γ (copySubst a F) =
      (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) *
        coeff (γ.mapDomain Prod.fst) F := by sorry

lemma coeff_copySubst [IsDomain R] [CharZero R] (a : K → R) (F : MvPowerSeries X R)
    (γ : X × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y : X × K, a y.2 ^ γ y) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) * coeff (γ.mapDomain Prod.fst) F := by sorry

lemma norm_coeff_copySubst_le {p : ℕ} [Fact p.Prime] {a : K → ℂ_[p]} (ha : ∀ k : K, ‖a k‖ ≤ 1)
    (F : MvPowerSeries X ℂ_[p]) (γ : X × K →₀ ℕ) :
    ‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖ := by sorry

end copySubst

lemma padicInt_sum_four_squares {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = x := by sorry

namespace CMLattice

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]

def LeastValLE (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) (n : ℕ) (ν : X →₀ ℕ) (r : ℝ) :
    Prop :=
  ∃ H : Fin n → MvPowerSeries X ℂ_[p], (∀ c : Fin n, H c ∈ C.multiSeriesRing μ) ∧
    ∃ α : Fin n → X →₀ ℕ, ∑ c : Fin n, α c = ν ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c) (H c * C.thetaProd μ m)‖

lemma constantCoeff_thetaProd {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} :
    constantCoeff (C.thetaProd μ m) = 1 := by sorry

lemma isLowestTerm_thetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    IsLowestTerm (fun _ : X ↦ 1) (C.thetaProd μ m) 0 1 := by sorry

lemma LeastValLE.mono {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {ν : X →₀ ℕ}
    {r r' : ℝ} (hν : C.LeastValLE μ m n ν r) (hr : r ≤ r') : C.LeastValLE μ m n ν r' := by sorry

lemma leastValLE_zero {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} :
    C.LeastValLE μ m n 0 0 := by sorry

lemma LeastValLE.add {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n n' : ℕ}
    {ν ν' : X →₀ ℕ} {r r' : ℝ} (hν : C.LeastValLE μ m n ν r)
    (hν' : C.LeastValLE μ m n' ν' r') : C.LeastValLE μ m (n + n') (ν + ν') (r + r') := by sorry

lemma leastValLE_of_copySubst {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {r : ℝ}
    {K : Type} [Fintype K] {A : Fin n → K → ℂ_[p]} (hA : ∀ (c : Fin n) (k : K), ‖A c k‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    {γ : X × K →₀ ℕ}
    (hγ : (p : ℝ) ^ (-r) ≤ ‖coeff γ (∏ c : Fin n, copySubst (A c) (H c * C.thetaProd μ m))‖) :
    C.LeastValLE μ m n (γ.mapDomain Prod.fst) r := by sorry

lemma leastValLE_of_rescale {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ}
    {ν : X →₀ ℕ} {r : ℝ} {δ : Fin n → ℂ_[p]} (hδ : ∀ c : Fin n, ‖δ c‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    (hν : (p : ℝ) ^ (-r) ≤
      ‖coeff ν (∏ c : Fin n, (H c * C.thetaProd μ m).rescale fun _ : X ↦ δ c)‖) :
    C.LeastValLE μ m n ν r := by sorry

lemma LeastValLE.exists_monomial {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ}
    {ν : X →₀ ℕ} {r : ℝ} (hν : C.LeastValLE μ m n ν r) :
    ∃ (α : Fin n → X →₀ ℕ) (e : Fin n → J →₀ ℕ),
      ∑ c : Fin n, α c = ν ∧
      (∀ c : Fin n, (e c).degree ≤ ν.degree) ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c)
        ((∏ i : J, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) ^ e c i) *
          C.thetaProd μ m)‖ := by sorry

lemma prod_rescale_theta_mem [PrimeSevenModEight d] (C : CMLattice d) {n : ℕ} {δ : Fin n → ℤ_[p]}
    (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) ∈
      C.integralSeriesRing := by sorry

noncomputable def scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) : MvPowerSeries X ℂ_[p] :=
  ∏ c : Fin n, (C.thetaProd μ m).rescale fun _ : X ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)

lemma constantCoeff_scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by sorry

lemma scaledThetaProd_eq_prod_subst (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    C.scaledThetaProd μ m δ = ∏ i : J, PowerSeries.subst (linearSeries (μ i))
      (∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c))) ^ m i := by sorry

variable [PrimeSevenModEight d]

lemma scaledThetaProd_mem (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ := by sorry

lemma exists_scaledThetaProd_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1 := by sorry

lemma exists_scaledThetaProd_mem_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
    (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by sorry

lemma leastValLE_of_unit_coefficients (C : CMLattice d) {μ : J → X → ℂ_[p]} (m : J → ℕ) {i₀ : J}
    (h_unit : ∀ x : X, ‖μ i₀ x‖ = 1) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν
      (gammaPrime d p * ν.degree - ∑ x : X, (padicValNat p (ν x)! : ℝ)) := by sorry

lemma leastValLE_zero_of_span [DecidableEq X] (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (m : J → ℕ) {a : X → J → valRingCp p} {s : ℂ_[p]} (hs : ‖s‖ = 1)
    (ha : ∀ x x' : X, ∑ i : J, (a x i : ℂ_[p]) * μ i x' = if x = x' then s else 0) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν 0 := by sorry

lemma rescale_mem_range_seriesToCp_of_mem_multiSeriesRing (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing μ) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by sorry

end CMLattice

end New

end LeastValuation
