import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability

namespace New

section HolomorphicMinor

open Finset DiscreteSeries Int MeasureTheory ComplexConjugate Complex Circle

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ} {Φ : Type}
  {F : (Φ → USign ε) → ℂ} [Fintype Φ] {u : Φ → n → ℤ}

theorem holMinors_ite_sign {a b : ℤ} (hab : a ≤ b) (g : USign ε) :
    holMinors ε (fun i : n ↦ if ε i = 1 then a else b) g =
      (g : Matrix n n ℂ).det ^ b / principalMinor g (fun i : n ↦ ε i = 1) ^ (b - a) := by sorry

@[simp]
theorem holMinorsPi_one : holMinorsPi ε u 1 = 1 := by sorry

theorem holMinorsPi_eq_div (u : Φ → n → ℤ) (h : Φ → USign ε) :
    let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
    holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) := by sorry

theorem holMinorsPi_diagTorus_mul (t : n → Circle) (h : Φ → USign ε) :
    holMinorsPi ε u ((fun _ : Φ ↦ diagTorus ε t) * h) =
      (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * holMinorsPi ε u h := by sorry

omit [DecidableEq n] [Fintype Φ] in

theorem IsPosFirstOrder.isKDominant_shift (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (τ : Φ) :
    (IsKDominant 1 o fun i : n ↦ u τ i + if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0) ∧
      IsKDominant 1 o fun i : n ↦ if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0 := by sorry

open scoped Matrix.Norms.L2Operator in

theorem isHolOfWeight_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) : IsHolOfWeight ε o u (holMinorsPi ε u) := by sorry

theorem IsHolOfWeight.circle_mean_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) :
    ∫ θ : UnitAddCircle, F ((fun _ : Φ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
        ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) =
      holMinorsPi ε u h * F 1 := by sorry

theorem IsHolOfWeight.integral_mul_conj_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hi : Integrable fun h : Φ → USign ε ↦ F h * conj (holMinorsPi ε u h)) :
    ∫ h : Φ → USign ε, F h * conj (holMinorsPi ε u h) =
      (∫ h : Φ → USign ε, ‖holMinorsPi ε u h‖ ^ 2 : ℝ) * F 1 := by sorry

theorem IsHolOfWeight.eq_holMinorsPi_mul (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hF_inv : ∀ g : Φ → USign ε, F g⁻¹ = conj (F g))
    (h : Φ → USign ε) : F h = holMinorsPi ε u h * F 1 := by sorry

end HolomorphicMinor

section HolomorphicChamber

open Matrix Finset Fintype Int Filter Topology ComplexOrder DiscreteSeries

section

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

def IsInCornerBlock (ε : n → ℤˣ) (s : ℤˣ) (y : Matrix n n ℂ) : Prop :=
  ∀ i j : n, ¬(ε i = s ∧ ε j = -s) → y i j = 0

theorem IsInCornerBlock.mul_mul {s : ℤˣ} {y p q : Matrix n n ℂ} (hy : IsInCornerBlock ε s y)
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) : IsInCornerBlock ε s (p * y * q) := by sorry

theorem IsInCornerBlock.conj_sub_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (k : maxCompactU ε) :
    IsInCornerBlock ε s ((k : Matrix n n ℂ)ᴴ * x * k - 1) := by sorry

theorem IsInCornerBlock.isBorelMatrix_and_diagChar_eq_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (ho : o.Injective)
    (h_first : ∀ i j : n, ε i = s → ε j = -s → o i < o j) :
    IsBorelMatrix o x ∧ ∀ w : n → ℤ, diagChar w x = 1 := by sorry

theorem IsBorelMatrix.of_mem_blockDiagAlg {o' : n → ℤ} {b : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb_mem : b ∈ blockDiagAlg ε) (h_order : ∀ i j : n, ε i = ε j → o' j < o' i → o j < o i) :
    IsBorelMatrix o' b := by sorry

open Norms.L2Operator in

theorem eventually_exists_eq_lower_mul_borel (ε : n → ℤˣ) (o : n → ℤ)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 1) :
    ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε → ∃ z b : Matrix n n ℂ,
      (∀ i j : n, ¬(o j < o i ∧ ε i = ε j) → z i j = 0) ∧
      b ∈ blockDiagAlg ε ∧
      IsBorelMatrix o b ∧
      1 + z ∈ P ∧
      b ∈ P ∧
      y = (1 + z) * b := by sorry

theorem eventually_exists_eq_corner_mul_mul_corner (ε : n → ℤˣ) {P : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 1) :
    ∀ᶠ g : Matrix n n ℂ in 𝓝 1, ∃ x' a x : Matrix n n ℂ,
      IsInCornerBlock ε (-1) (x' - 1) ∧
      a ∈ blockDiagAlg ε ∧
      a ∈ P ∧
      IsInCornerBlock ε 1 (x - 1) ∧
      g = x' * a * x := by sorry

theorem IsKDominant.weightMinors_mul_mul_of_isBorelMatrix {v : n → ℤ} (ho : o.Injective)
    (hv : IsKDominant 1 o v) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    weightMinors v (b' * y * b) = diagChar v b' * diagChar v b * weightMinors v y := by sorry

theorem holMinors_oppBorel_mul_mul_borel (ho : IsPosFirstOrder ε o) {w : n → ℤ}
    (hw : IsKDominant ε o w) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    holMinors ε w (b' * y * b) = diagChar w b' * diagChar w b * holMinors ε w y := by sorry

open Norms.L2Operator in

theorem analyticAt_holMinors (w : n → ℤ) (g : USign ε) : AnalyticAt ℂ (holMinors ε w) g := by sorry

open Norms.L2Operator in

theorem USign.eq_of_analyticAt_of_eventually_eq {f f' : Matrix n n ℂ → ℂ}
    (hf : ∀ g : USign ε, AnalyticAt ℂ f g) (hf' : ∀ g : USign ε, AnalyticAt ℂ f' g)
    (h_near : ∀ᶠ g : USign ε in 𝓝 1, f g = f' g) (g : USign ε) : f g = f' g := by sorry

variable {l : HCParam ε} {h : ℕ}

omit [DecidableEq n] in

theorem HCParam.HasGap.isKDominant_lowestKType_of_order (hl : l.HasGap h)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) : IsKDominant ε o l.lowestKType := by sorry

theorem flenstedJensen_corner_mul_mul_corner (hl : l.HasGap h)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) {x' a x : Matrix n n ℂ}
    (hx' : IsInCornerBlock ε (-1) (x' - 1)) (ha : a.det ≠ 0) (hx : IsInCornerBlock ε 1 (x - 1)) :
    l.flenstedJensen 1 (x' * a * x) = l.flenstedJensen 1 a := by sorry

theorem eventually_flenstedJensen_eq_holMinors_of_mem_blockDiagAlg (hl : l.HasGap h)
    (ho : IsPosFirstOrder ε o) (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) :
    ∀ᶠ a : Matrix n n ℂ in 𝓝 1,
      a ∈ blockDiagAlg ε → l.flenstedJensen 1 a = holMinors ε l.lowestKType a := by sorry

theorem dsCoeff_eq_holMinors_lowestKType (hl : l.HasGap h) (ho : IsPosFirstOrder ε o)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) (g : USign ε) :
    l.dsCoeff g = holMinors ε l.lowestKType g := by sorry

end

theorem dsCoeff_eq_holMinors {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
    (ho : IsPosFirstOrder ε o) [Nonempty n] (A γ : ℕ) (w : n → ℤ) (hw_dom : IsKDominant ε o w)
    (hw_gap : HasHolGap ε w γ) (hγ : 500 * Fintype.card n ^ 3 + A + Fintype.card n + 1 < γ) :
    let l : HCParam ε := 2 * w + twoRho (-o) ⊤
    l.HasLargeGap A ∧ ∀ g : USign ε, l.dsCoeff g = holMinors ε w g := by sorry

end HolomorphicChamber

end New
