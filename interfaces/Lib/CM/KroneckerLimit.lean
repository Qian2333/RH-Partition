import Lib.CM.Sigma.Basic

open Complex Nat Equiv MeasureTheory Set Real Function Periodic ModularForm intervalIntegral

lemma New.hasSum_pnat_rpow_neg (s : ℝ) (hs : 1 < s) :
    HasSum (fun m : ℕ+ ↦ (m : ℝ) ^ (-s)) ((s - 1)⁻¹ + (riemannZeta₀ s).re) := by sorry

lemma New.norm_rpow_sub_rpow_le {a b s : ℝ} (ha : 2 < a) (hab : |a - b| ≤ 1) (hs : s ∈ Icc 1 2) :
    ‖a ^ (-2 * s) - b ^ (-2 * s)‖ ≤ 4 * (2⁻¹ * a) ^ (-3 : ℝ) := by sorry

noncomputable def New.betaFactor (y s : ℝ) : ℝ :=
  √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * y ^ (1 - 2 * s)

lemma New.betaFactor_one (y : ℝ) : betaFactor y 1 = π / y := by sorry

lemma New.hasDerivAt_betaFactor {y : ℝ} (hy : 0 < y) :
    HasDerivAt (betaFactor y) (-2 * π / y * (Real.log 2 + Real.log y)) 1 := by sorry

lemma New.norm_eta_q_lt_one {x y : ℝ} (hy : 0 < y) (j : ℕ) : ‖eta_q j ⟨x, y⟩‖ < 1 := by sorry

lemma New.tprod_one_sub_eta_q {x y : ℝ} (hy : 0 < y) :
    let c (m j : ℕ) : ℂ := eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ
    Summable (uncurry c) ∧ ∏' j : ℕ, (1 - eta_q j ⟨x, y⟩) = cexp (-∑' m : ℕ, ∑' j : ℕ, c m j) := by sorry

lemma New.summable_norm_mul_add_rpow {x y r : ℝ} (hy : 0 < y) (hr : r < -2) :
    Summable fun p : ℤ × ℤ ↦ ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ r := by sorry

noncomputable def New.shiftedTerm (x y : ℝ) (p : ℕ+ × ℤ) (s u : ℝ) : ℝ :=
  ‖p.1 * (⟨x, y⟩ : ℂ) + (ofReal u + p.2)‖ ^ (-2 * s)

noncomputable def New.meanError (x y : ℝ) (p : ℕ+ × ℤ) (s : ℝ) : ℝ :=
  ∫ u in 0..1, shiftedTerm x y p s 0 - shiftedTerm x y p s u

lemma New.continuous_uncurry_shiftedTerm {x y : ℝ} (hy : 0 < y) (p : ℕ+ × ℤ) :
    Continuous (uncurry (shiftedTerm x y p)) := by sorry

lemma New.continuous_meanError {x y : ℝ} (hy : 0 < y) (p : ℕ+ × ℤ) :
    Continuous (meanError x y p) := by sorry

lemma New.tendstoUniformlyOn_sum_meanError {x y : ℝ} (hy : 0 < y) :
    TendstoUniformlyOn (fun (A : Finset (ℕ+ × ℤ)) (s : ℝ) ↦ ∑ p ∈ A, meanError x y p s)
      (fun s : ℝ ↦ ∑' p : ℕ+ × ℤ, meanError x y p s) .atTop (Icc 1 2) := by sorry

lemma New.summable_meanError {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Icc (1 : ℝ) 2) :
    Summable fun p : ℕ+ × ℤ ↦ meanError x y p s := by sorry

lemma New.continuousOn_tsum_meanError {x y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun s : ℝ ↦ ∑' p : ℕ+ × ℤ, meanError x y p s) (Icc 1 2) := by sorry

lemma New.integral_shiftedTerm {x y s : ℝ} (hy : 0 < y) (hs : 1 / 2 < s) (m : ℕ+) :
    ∫ t : ℝ, shiftedTerm x y (m, 0) s t = betaFactor y s * m ^ (1 - 2 * s) := by sorry

lemma New.hasSum_shiftedTerm {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Icc (1 : ℝ) 2) (m : ℕ+) :
    HasSum (fun n : ℤ ↦ shiftedTerm x y (m, n) s 0)
      (∑' n : ℤ, meanError x y (m, n) s + betaFactor y s * m ^ (1 - 2 * s)) := by sorry

lemma New.tsum_meanError_row_one {x y : ℝ} (hy : 0 < y) (m : ℕ) :
    ∑' n : ℤ, meanError x y (m.succPNat, n) 1 =
      2 * π / y * (∑' j : ℕ, eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ).re := by sorry

lemma New.tsum_meanError_one {x y : ℝ} (hy : 0 < y) :
    ∑' p : ℕ+ × ℤ, meanError x y p 1 =
      -2 * π / y * Real.log ‖∏' j : ℕ, (1 - eta_q j ⟨x, y⟩)‖ := by sorry

noncomputable def New.regularPart (x y s : ℝ) : ℝ :=
  2 * (∑' p : ℕ+ × ℤ, meanError x y p s + (2 * s - 1)⁻¹ + (riemannZeta₀ (2 * s)).re +
    betaFactor y s * (riemannZeta₀ (2 * s - 1)).re)

lemma New.continuousWithinAt_regularPart {x y : ℝ} (hy : 0 < y) :
    ContinuousWithinAt (regularPart x y) (Ioi 1) 1 := by sorry

lemma New.regularPart_one {x y : ℝ} (hy : 0 < y) :
    regularPart x y 1 = 2 * (-2 * π / y * Real.log ‖∏' j : ℕ, (1 - eta_q j ⟨x, y⟩)‖ + π ^ 2 / 6 +
      π / y * eulerMascheroniConstant) := by sorry

lemma New.sub_one_mul_tsum_norm_mul_add_rpow {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Ioo (1 : ℝ) 2) :
    (s - 1) * ∑' p : ℤ × ℤ, ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ (-2 * s) =
      (s - 1) * regularPart x y s + betaFactor y s := by sorry

lemma New.kronecker_limit (L : PeriodPair) (k : ℝ) (hk : 0 < k) :
    ∃ F : ℝ → ℝ,

      F 1 = π * k ∧

      HasDerivWithinAt F
        (F 1 *
          (2 * eulerMascheroniConstant - Real.log (PeriodPair.area L / k / π ^ 2) -
            Real.log ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ / 6))
        (Ioi 1) 1 ∧

      ∀ s ∈ Ioo 1 2,
        HasSum (fun l : L.lattice ↦ (s - 1) * (‖l.val‖ ^ 2 / k / L.area) ^ (-s)) (F s) := by sorry

