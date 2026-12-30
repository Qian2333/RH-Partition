import Lib.Shimura.GoodReduction.TorsionSizes

private lemma mul_mul_div_mul_eq_inv_mul_of_mul_mul_eq_one {u a b : ℂ} (h : u * a * b = 1)
    (d x y q : ℂ) : d * (u * (b * x / q * (a * y))) = q⁻¹ * (d * (x * y)) := by sorry

namespace New

open Module LinearMap Fintype Function QuotientAddGroup ValuationRing

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

lemma IsAppellHumbert.sum_shift_mul_shift (T : Type*) [Fintype T] (a : T → B.dualLattice)
    (ha : ∀ t : ↥(RealComplexForm.dualLattice B), ∃ e : T ≃ T,
      ∀ s : T, (t + a s - a (e s)).val ∈ L)
    (f g : B.thetaSpace χ) (z w : V) :
    (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt *
        ∑ s : T, B.thetaShift (-a s) g z * B.thetaShift (a s) f w =
      card T * f.val z * g.val w := by sorry

omit hB in

private lemma IsAppellHumbert.isUnit_natCard_dualLattice_quotient_of_nsmul_mem
    (hB : IsAppellHumbert B χ) {O : Type*} [CommRing O] {N : ℕ} (hN : IsUnit (N : O))
    (hN_kills : ∀ a ∈ B.dualLattice, N • a ∈ L) :
    IsUnit (Nat.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) : O) := by sorry

lemma IsAppellHumbert.exists_proportional_orbit_lattice {O : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ] {ι κ : Type} [Finite ι] [Finite κ]
    (f : ι → B.thetaSpace χ) (g : κ → B.thetaSpace χ) (i : ι) (k : κ) (c : V → ℂ) {N : ℕ}
    (hN : IsUnit (N : O)) (hN_kills : ∀ a ∈ B.dualLattice, N • a ∈ L) (hf : f i ≠ 0) (hg : g k ≠ 0)
    (hc : ∀ a ∈ B.dualLattice, ∃ e : Oˣ, algebraMap O ℂ e = c a * c (-a)) :
    ∃ γ ≠ (0 : ℂ), ∀ M : Submodule O (V → ℂ),
      (∀ a ∈ B.dualLattice, ∀ x ∈ M, c a • B.thetaShift a x ∈ M) →
      ((∀ k : κ, (g k).val ∈ M) ↔ ∀ i : ι, γ • (f i).val ∈ M) := by sorry

end New

namespace New.ThetaTori

open Module Submodule NNReal Valuation MvPolynomial Set IsLocalRing

variable {ι V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ} {u : V} {f : V → ℂ}
  {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring (V → ℂ)} (R : Type*)
  {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m : ℕ)

abbrev formSpan : Submodule R A := span R (range x) ^ m

lemma map_homogeneousSubmodule_eq_formSpan :
    (homogeneousSubmodule ι R m).map (aeval x).toLinearMap = formSpan R x m := by sorry

def IsIntegralCoords (w : ι → ℂ) (p : ι → v.valuationSubring) : Prop :=
  ∃ s : ℂ, (∀ j : ι, p j = w j / s) ∧ ∃ c : ι, v (p c) = 1

lemma thetaNorm_smul (c : ℂ) : B.thetaNorm v (c • f) = v c * B.thetaNorm v f := by sorry

@[simp]
lemma thetaNorm_zero : B.thetaNorm v 0 = 0 := by sorry

lemma thetaNorm_pow : (a • B).thetaNorm v (f ^ a) = B.thetaNorm v f ^ a := by sorry

lemma dualLattice_nsmul_le {L₀ : Submodule ℤ V} (hr : r ≠ 0) (h : ∀ u : V, r • u ∈ L → u ∈ L₀) :
    (r • B).dualLattice (L := L₀) ≤ B.dualLattice := by sorry

variable [IsFullRankLattice L]

lemma IsAmpleType.thetaNorm_thetaShift (G : IsAmpleType B χ) (hu : u ∈ B.dualLattice) :
    B.thetaNorm v (B.thetaShift u f) = B.thetaNorm v f := by sorry

namespace HasGoodReduction

noncomputable def normBall (_ : HasGoodReduction B χ v r) (f : V → ℂ) :
    Submodule v.valuationSubring (V → ℂ) :=
  (B.thetaSpace χ).restrictScalars v.valuationSubring ⊓
    ⨅ x : torsionPoints L,
      Submodule.comap ((LinearMap.proj 0 ∘ₗ B.thetaShift x).restrictScalars v.valuationSubring)
        (v.leSubmodule (B.thetaNorm v f))

variable (G : HasGoodReduction B χ v r)

@[local simp, local grind =]
lemma mem_normBall : f ∈ G.normBall g ↔ f ∈ B.thetaSpace χ ∧ B.thetaNorm v f ≤ B.thetaNorm v g := by sorry

@[local grind .]
lemma thetaShift_mem_normBall (hu : u ∈ B.dualLattice) (hf : f ∈ G.normBall g) :
    B.thetaShift u f ∈ G.normBall g := by sorry

include G

omit [IsFullRankLattice L] in

lemma pow (j : ℕ) : HasGoodReduction (r ^ j • B) (χ ^ r ^ j) v r := by sorry

variable (hf : f ∈ B.thetaSpace χ) (hf_ne : f ≠ 0) {L₀ : Submodule ℤ V} {ζ : V → ℂ}

include G hf

include hf_ne in

lemma exists_smul_thetaNorm_eq (h_le : L ≤ L₀) [IsFullRankLattice L₀]
    (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (hg_L₀ : g ∈ B.thetaSpace (L := L₀) ζ)
    (h_shift : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) :
    ∃ c : ℂ, ∃ x ∈ M,
      g = c • x ∧
      B.thetaNorm v g = v c * B.thetaNorm v f := by sorry

lemma mem_of_mem_normBall (h_le : L ≤ L₀) [IsFullRankLattice L₀]
    (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (hg_L₀ : g ∈ B.thetaSpace (L := L₀) ζ)
    (h_shift : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) (hg : g ∈ G.normBall f) :
    g ∈ M := by sorry

lemma normBall_pow [IsFullRankLattice L₀] (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ)
    (h_div : ∀ u : V, r • u ∈ L → u ∈ L₀) (G_nsmul : HasGoodReduction (r • B) (χ ^ r) v r) :
    G.normBall f ^ r = G_nsmul.normBall (f ^ r) := by sorry

lemma normBall_pow_pow [IsFullRankLattice L₀] (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (h_div : ∀ u : V, r • u ∈ L → u ∈ L₀) (j : ℕ) :
    G.normBall f ^ r ^ j = (G.pow j).normBall (f ^ r ^ j) := by sorry

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W]
  {ballMap : W →ₗ[v.valuationSubring] V → ℂ}

include hf_ne

lemma exists_eq_smul_normBall (hg : g ∈ B.thetaSpace χ) :
    ∃ c : ℂ, ∃ y ∈ G.normBall f,
      g = c • y ∧
      B.thetaNorm v g = v c * B.thetaNorm v f := by sorry

omit G hf hf_ne in

lemma finrank_reduction_eq (G : HasGoodReduction B χ v r) (hf : f ∈ B.thetaSpace χ)
    (hf_ne : f ≠ 0) {W : Type} [AddCommGroup W] [Module v.valuationSubring W]
    {ballMap : W →ₗ[v.valuationSubring] V → ℂ} (h_range : ballMap.range = G.normBall f)
    {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q] [Module.Finite v.valuationSubring W]
    {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ) {reduction : W →ₛₗ[φ] Q}
    (h_zero : ∀ w : W, reduction w = 0 ↔ B.thetaNorm v (ballMap w) < B.thetaNorm v f) :
    finrank k (span k (range reduction)) = finrank ℂ (B.thetaSpace χ) := by sorry

lemma thetaNorm_lt_iff_coords (h_range : ballMap.range = G.normBall f) {I : Sort*} {pt : I → V}
    (hpt_cover : ∀ u : B.dualLattice, ∃ b : I, pt b - u ∈ L) {scaled : I → W → v.valuationSubring}
    (h_scaled : ∀ b : I, IsIntegralCoords (fun w : W ↦ ballMap w (pt b)) (scaled b)) (w₀ : W) :
    B.thetaNorm v (ballMap w₀) < B.thetaNorm v f ↔ ∀ b : I, v (scaled b w₀) < 1 := by sorry

end HasGoodReduction

end New.ThetaTori
