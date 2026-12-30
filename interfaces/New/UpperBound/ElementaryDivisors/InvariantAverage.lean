import Lib.GLn.SchurModule.Basic
import Lib.General.Groups.BesselGroups

namespace New.Average

open MvPolynomial Matrix IsLocalRing Finsupp Module LinearMap Submodule Finset Nat Fintype

lemma cast_choose_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {f n m : ℕ} (h_lt : n + m < p ^ f) :
    ((n + m).choose n : O) ∣ p ^ f := by sorry

lemma cast_multinomial_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {κ : Type*} {f : ℕ} (s : Finset κ) (α : κ → ℕ)
    (h_lt : ∑ i ∈ s, α i < p ^ f) : (multinomial s α : O) ∣ p ^ (#s * f) := by sorry

def IsAdjointWeight {O σ : Type} [CommRing O] [Fintype σ] (η : (σ →₀ ℕ) → O) : Prop :=
  ∀ (A : Matrix σ σ O) (α β : σ →₀ ℕ),
    (linSubst A (monomial β 1)).coeff α * η α = η β * (linSubst Aᵀ (monomial α 1)).coeff β

lemma prod_factorial_mul_coeff_linSubst {O σ : Type} [CommRing O] [Fintype σ] (A : Matrix σ σ O)
    (α β : σ →₀ ℕ) :
    (∏ i : σ, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α =
      (∏ i : σ, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β := by sorry

lemma coeff_linSubst_monomial_eq_zero {O σ : Type} [CommRing O] [Fintype σ] (B : Matrix σ σ O)
    {γ δ : σ →₀ ℕ} (h_ne : ∑ i : σ, γ i ≠ ∑ i : σ, δ i) :
    (linSubst B (monomial δ 1)).coeff γ = 0 := by sorry

lemma exists_isAdjointWeight {O : Type} (σ : Type) [CommRing O] [Fintype σ] [IsDomain O]
    [CharZero O] [ValuationRing O] {p : ℕ} (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) :
    ∃ η : (σ →₀ ℕ) → O,
      (∀ γ : σ →₀ ℕ, γ.degree < p ^ f → (p : O) ^ (Fintype.card σ * f) = γ.multinomial * η γ) ∧
      IsAdjointWeight η := by sorry

noncomputable def conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (a : GL (Fin k) W) :
    MvPolynomial (Fin k × Fin k) O →ₐ[O] MvPolynomial (Fin k × Fin k) O :=
  linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)

lemma conjSubst_diagGL_X {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Fin k → Wˣ) (v : Fin k × Fin k) :
    conjSubst ι (diagGL u) (X v) =
      ι ((u v.1)⁻¹ * u v.2 : Wˣ) • (X v : MvPolynomial (Fin k × Fin k) O) := by sorry

noncomputable def evalAtOne {k : ℕ} {O : Type} [CommRing O] (c : O) :
    Dual O (MvPolynomial (Fin k × Fin k) O) :=
  c • (aeval (vec (1 : Matrix (Fin k) (Fin k) O))).toLinearMap

lemma evalAtOne_apply {k : ℕ} {O : Type} [CommRing O] (c : O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c ψ = c * eval (vec (1 : Matrix (Fin k) (Fin k) O)) ψ := by sorry

lemma evalAtOne_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O) (c : O)
    (a : GL (Fin k) W) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c (conjSubst ι a ψ) = evalAtOne c ψ := by sorry

lemma prod_zpow_eq_zpow_sum {G κ : Type*} [CommGroup G] (x : G) (s : Finset κ) (e : κ → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by sorry

lemma conjSubst_diagGL_zpow_monomial {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Wˣ) (ρ : Fin k → ℤ) (α : Fin k × Fin k →₀ ℕ) :
    conjSubst ι (diagGL fun i : Fin k ↦ u ^ ρ i) (monomial α 1) =
      (Units.map (ι : W →* O) u ^ (weight (fun v : Fin k × Fin k ↦ ρ v.2) α -
        weight (fun v : Fin k × Fin k ↦ ρ v.1) α) : Oˣ).val •
          (monomial α 1 : MvPolynomial (Fin k × Fin k) O) := by sorry

lemma apply_monomial_eq_zero_of_weight_ne {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] {p : ℕ} (hp_pos : 0 < p)
    (hp : ¬IsUnit (p : O)) (ρ : Fin k → ℤ) {I : Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ)
    {α : Fin k × Fin k →₀ ℕ}
    (hα : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ weight (fun v : Fin k × Fin k ↦ ρ v.2) α) :
    I (monomial α 1) = 0 := by sorry

structure IsAverage {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    (ρ : Fin k → ℤ) (t : ℤ) (c : O) (D : ℕ)
    (I : Dual O (MvPolynomial (Fin k × Fin k) O)) : Prop where

  map_conjSubst : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ

  map_monomial_eq_zero : ∀ α : Fin k × Fin k →₀ ℕ,
    t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → I (monomial α 1) = 0

  sub_evalAtOne_mem : ∀ (J : Ideal O) (ψ : MvPolynomial (Fin k × Fin k) O), ψ.totalDegree ≤ D →
    (∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) →
    I ψ - evalAtOne c ψ ∈ J

lemma map_C_mul_mul_C {O σ : Type} [CommRing O] [Fintype σ] {ν : Type*} (A B : Matrix σ σ O)
    (X : Matrix σ σ (MvPolynomial ν O)) (l : Dual O (MvPolynomial ν O)) :
    (A.map C * X * B.map C).map l = A * X.map l * B := by sorry

lemma eq_top_of_forall_linearMap_residueField_eq_zero {W : Type} [CommRing W] [IsLocalRing W]
    {M : Type*} [AddCommGroup M] [Module W M] [Module.Finite W M] {V : Submodule W M}
    (h_zero : ∀ l : (M ⧸ V) →ₗ[W] ResidueField W, l = 0) :
    V = ⊤ := by sorry

lemma eq_top_of_eval_monomial {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (ι : W →+* O) [Fintype σ] [DecidableEq σ] (n : ℕ) {e : ℕ} {g : MvPolynomial σ W}
    (hg : g.IsHomogeneous e) (hW : n + e ≤ Nat.card (ResidueField W)) {b₀ : σ → W}
    (hb₀ : IsUnit (eval b₀ g)) {V : Submodule O (Monomials σ n → O)}
    (hV : ∀ b : σ → W, IsUnit (eval b g) →
      (fun γ : Monomials σ n ↦ ι (eval b (monomial γ.val 1))) ∈ V) : V = ⊤ := by sorry

section SchurAlgebra

noncomputable def leviGeneric {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  of fun i j : Fin k ↦ C (if τ i = τ j then 1 else 0) * X (j, i)

noncomputable def leviTensor {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    Matrix (Fin d → Fin k) (Fin d → Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  kroneckerPi fun _ : Fin d ↦ leviGeneric O τ

noncomputable def schurMap {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  (Pi.basisFun O (Monomials (Fin k × Fin k) d)).constr O fun γ : Monomials (Fin k × Fin k) d ↦
    (leviTensor O τ d).map (·.coeff γ.val)

noncomputable def leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) (d : ℕ) (a : levi W τ) : Monomials (Fin k × Fin k) d → O :=
  fun γ ↦ aeval (ι ∘ vec (a.val : Matrix (Fin k) (Fin k) W)) (monomial γ.val (1 : O))

noncomputable def scaledCoeff {k : ℕ} {O : Type} [CommRing O] (η : (Fin k × Fin k →₀ ℕ) → O)
    (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Monomials (Fin k × Fin k) d → O :=
  pi fun γ : Monomials (Fin k × Fin k) d ↦ (lcoeff O γ.val).smulRight (η γ.val)

noncomputable def dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (η : (Fin k × Fin k →₀ ℕ) → O) (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  schurMap O τ d ∘ₗ scaledCoeff η d

noncomputable def tensorOrbit {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) : (Monomials (Fin k × Fin k) d → O) →ₗ[O] (Fin d → Fin k) → O :=
  toLin'.toLinearMap.flip (Pi.single j 1) ∘ₗ schurMap O τ d

noncomputable def largeWeightSubmodule {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ)
    (ρ : Fin k → ℤ) (t : ℤ) (d : ℕ) : Submodule O ((Fin d → Fin k) → O) :=
  ⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}, range (tensorOrbit O τ j.val)

instance finite_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) :
    Module.Finite O (largeWeightSubmodule O τ ρ t d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "O", "inst._@.New.UpperBound.ElementaryDivisors.InvariantAverage.2698145936._hygCtx._hyg.6", "τ", "d", "ρ", "t"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma tensorOrbit_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) (c : Monomials (Fin k × Fin k) d → O) :
    tensorOrbit O τ j c = schurMap O τ d c *ᵥ Pi.single j 1 := by sorry

lemma schurMap_mulVec_single_mem_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O]
    (τ : Fin k → ℕ) {d : ℕ} {ρ : Fin k → ℤ} {t : ℤ} {j : Fin d → Fin k}
    (hj : t < ∑ l : Fin d, ρ (j l)) (c : Monomials (Fin k × Fin k) d → O) :
    schurMap O τ d c *ᵥ Pi.single j 1 ∈ largeWeightSubmodule O τ ρ t d := by sorry

lemma leviTensor_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) :
    leviTensor O τ d i j = monomial (∑ l : Fin d, single (j l, i l) 1)
      (∏ l : Fin d, if τ (i l) = τ (j l) then 1 else 0) := by sorry

lemma scaledCoeff_apply {k : ℕ} {O : Type} [CommRing O] {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O)
    (ψ : MvPolynomial (Fin k × Fin k) O) (γ : Monomials (Fin k × Fin k) d) :
    scaledCoeff η d ψ γ = ψ.coeff γ.val * η γ.val := by sorry

lemma dualOperator_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d ψ = schurMap O τ d (scaledCoeff η d ψ) := by sorry

lemma weight_eq_of_coeff_leviTensor_ne_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (i j : Fin d → Fin k) (α : Fin k × Fin k →₀ ℕ) (w : Fin k × Fin k → ℤ)
    (h_coeff : (leviTensor O τ d i j).coeff α ≠ 0) :
    weight w α = ∑ l : Fin d, w (j l, i l) := by sorry

lemma isHomogeneous_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) : (leviTensor O τ d i j).IsHomogeneous d := by sorry

lemma schurMap_apply_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (l : Dual O (MvPolynomial (Fin k × Fin k) O)) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ l (monomial γ.val 1)) =
      (leviTensor O τ d).map l := by sorry

lemma schurMap_aeval {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    {d : ℕ} (b : Fin k × Fin k → W) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      kroneckerPi fun _ : Fin d ↦ ((leviGeneric W τ).map (eval b)).map ι := by sorry

lemma leviGeneric_map_eval {k : ℕ} {W : Type} [CommRing W] (τ : Fin k → ℕ) (a : levi W τ) :
    (leviGeneric W τ).map (eval (vec (a.val : Matrix (Fin k) (Fin k) W))) = a.val := by sorry

lemma schurMap_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a) =
      kroneckerPi fun _ : Fin d ↦ (a.val : Matrix (Fin k) (Fin k) W).map ι := by sorry

lemma dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    dualOperator τ η d (monomial α 1) = (leviTensor O τ d).map (η α • lcoeff O α) := by sorry

lemma dualOperator_monomial_mulVec_single_eq_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O) (ρ : Fin k → ℤ) {α : Fin k × Fin k →₀ ℕ}
    {j : Fin d → Fin k} (h_ne : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 = 0 := by sorry

lemma trace_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ} :
    (leviTensor O τ d).trace =
      (∑ v : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) v • X v) ^ d := by sorry

lemma trace_dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    (dualOperator τ η d (monomial α 1)).trace =
      if degree α = d then evalAtOne (α.multinomial * η α) (monomial α 1) else 0 := by sorry

lemma ite_inv_mul_eq_of_mem_levi {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) (i j s t : Fin k) :
    (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) =
      if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0 := by sorry

lemma leviGeneric_map_linSubst_transpose {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) :
    (leviGeneric O τ).map (linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)ᵀ) =
      (a.val.map ι).map C * leviGeneric O τ * (a⁻¹.val.map ι).map C := by sorry

lemma dualOperator_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} {η : (Fin k × Fin k →₀ ℕ) → O} (h_adj : IsAdjointWeight η)
    (a : levi W τ) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d (conjSubst ι a.val ψ) =
      schurMap O τ d (leviMonomialValues τ ι d a) * dualOperator τ η d ψ *
        schurMap O τ d (leviMonomialValues τ ι d a⁻¹) := by sorry

lemma schurMap_leviMonomialValues_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a a' : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d (a * a')) =
      schurMap O τ d (leviMonomialValues τ ι d a) *
        schurMap O τ d (leviMonomialValues τ ι d a') := by sorry

lemma schurMap_leviMonomialValues_inv_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a⁻¹) * schurMap O τ d (leviMonomialValues τ ι d a) =
      1 := by sorry

lemma isHomogeneous_det_leviGeneric {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) :
    (leviGeneric O τ).det.IsHomogeneous k := by sorry

lemma eq_top_of_schurMap_eq_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (V : Submodule O (Monomials (Fin k × Fin k) d → O))
    (hV : ∀ {c : Monomials (Fin k × Fin k) d → O} (a : levi W τ),
      schurMap O τ d c = schurMap O τ d (leviMonomialValues τ ι d a) → c ∈ V) :
    V = ⊤ := by sorry

lemma largeWeightSubmodule_le_of_forall_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W]
    [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ}
    (hW : d + k ≤ Nat.card (ResidueField W)) {ρ : Fin k → ℤ} {t : ℤ}
    {N : Submodule O ((Fin d → Fin k) → O)}
    (hN : ∀ (a : levi W τ) (j : Fin d → Fin k), t < ∑ l : Fin d, ρ (j l) →
      schurMap O τ d (leviMonomialValues τ ι d a) *ᵥ Pi.single j 1 ∈ N) :
    largeWeightSubmodule O τ ρ t d ≤ N := by sorry

lemma schurMap_mem_largeWeightSubmodule {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      (schurMap O τ d c).toLin' v ∈ largeWeightSubmodule O τ ρ t d := by sorry

noncomputable def largeWeightRep {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] End O (largeWeightSubmodule O τ ρ t d) where
  toFun c := (schurMap O τ d c).toLin'.restrict (schurMap_mem_largeWeightSubmodule τ ι hW ρ t c)
  map_add' := by simp [LinearMap.ext_iff, restrict_apply]
  map_smul' := by simp [LinearMap.ext_iff, restrict_apply]

lemma coe_largeWeightRep_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) (v : largeWeightSubmodule O τ ρ t d) :
    (largeWeightRep τ ι hW ρ t c v : (Fin d → Fin k) → O) = schurMap O τ d c *ᵥ v.val := by sorry

end SchurAlgebra

section Trace

lemma trace_mem_of_forall_mem_smul_top {O : Type} [CommRing O] {M : Type*} [AddCommGroup M]
    [Module O M] [Free O M] [Module.Finite O M] {J : Ideal O} {f : End O M}
    (hf : ∀ v : M, f v ∈ J • (⊤ : Submodule O M)) : trace O M f ∈ J := by sorry

noncomputable def largeWeightTrace {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  trace O (largeWeightSubmodule O τ ρ t d) ∘ₗ largeWeightRep τ ι hW ρ t ∘ₗ scaledCoeff η d

lemma largeWeightTrace_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    largeWeightTrace τ ι hW ρ t η ψ =
      trace O (largeWeightSubmodule O τ ρ t d) (largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ)) := by sorry

noncomputable def averagePart {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  traceLinearMap (Fin d → Fin k) O O ∘ₗ dualOperator τ η d - largeWeightTrace τ ι hW ρ t η

lemma averagePart_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η ψ = (dualOperator τ η d ψ).trace - largeWeightTrace τ ι hW ρ t η ψ := by sorry

lemma averagePart_conjSubst {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) (a : levi W τ)
    (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η (conjSubst ι a.val ψ) = averagePart τ ι hW ρ t η ψ := by sorry

lemma range_dualOperator_monomial_le {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {α : Fin k × Fin k →₀ ℕ}
    (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    (dualOperator τ η d (monomial α 1)).toLin'.range ≤ largeWeightSubmodule O τ ρ t d := by sorry

lemma dualOperator_mulVec_single_mem_smul {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ α : Fin k × Fin k →₀ ℕ, t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → ψ.coeff α ∈ J)
    {j : Fin d → Fin k} (hj : t < ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d ψ *ᵥ Pi.single j 1 ∈ J • largeWeightSubmodule O τ ρ t d := by sorry

lemma dualOperator_mulVec_mem_smul {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      dualOperator τ η d ψ *ᵥ v ∈ J • largeWeightSubmodule O τ ρ t d := by sorry

lemma free_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    [IsDomain O] [ValuationRing O] (ρ : Fin k → ℤ) (t : ℤ) :
    Free O (largeWeightSubmodule O τ ρ t d) := by sorry

lemma averagePart_monomial_eq_zero_of_lt {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    {α : Fin k × Fin k →₀ ℕ} (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    averagePart τ ι hW ρ t η (monomial α 1) = 0 := by sorry

lemma largeWeightTrace_mem {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    (h_adj : IsAdjointWeight η) {J : Ideal O} {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    largeWeightTrace τ ι hW ρ t η ψ ∈ J := by sorry

end Trace

lemma sum_trace_dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {η : (Fin k × Fin k →₀ ℕ) → O} {c : O} {D : ℕ}
    (hc : ∀ α : Fin k × Fin k →₀ ℕ, degree α ≤ D → c = α.multinomial * η α)
    {ψ : MvPolynomial (Fin k × Fin k) O} (h_deg : ψ.totalDegree ≤ D) :
    ∑ d : Fin (D + 1), (dualOperator τ η d ψ).trace = evalAtOne c ψ := by sorry

theorem exists_isAverage {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) {D : ℕ} (hD : D < p ^ f)
    (hW : D + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ) (t : ℤ) :
    ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage τ ι ρ t ((p : O) ^ (k ^ 2 * f)) D I := by sorry

end New.Average
