import Lib.General.LinearAlgebra.HermiteForm
import Lib.LocalGL.Green.HallAlgebra
import New.UpperBound.ElementaryDivisors.InvariantAverage
import New.UpperBound.ElementaryDivisors.RootLemma

noncomputable section

namespace New

open MvPolynomial Matrix IsLocalRing Function Module Finset Fintype Ideal

abbrev ParahoricCosets (W : Type) [CommRing W] [IsLocalRing W] (k r : ℕ) : Type :=
  GL (Fin k) W ⧸ parahoric W (twoBlock k r)

lemma exists_mul_inv_eq_mul_diagonal {O I I' : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (ι : I ↪ I') (J : Matrix I' I O) :
    ∃ (Q : Matrix I' I O) (R : Matrix I I' O) (P : GL I O) (t : I → O),
      R * Q = 1 ∧ J * P⁻¹.val = Q * diagonal t := by sorry

lemma card_le_mul_finrank_of_dual_rows {O X I E : Type*} [CommRing O] [IsLocalRing O] [Fintype X]
    [Fintype I] [DecidableEq E] (Q : Matrix (X × I) E O) (R : Matrix E (X × I) O) {s : Finset E}
    {S : Submodule (ResidueField O) (I → ResidueField O)}
    (h_dual : ∀ j ∈ s, ∀ i : E, (R * Q) i j = if i = j then 1 else 0)
    (h_mem : ∀ j ∈ s, ∀ x : X, (fun i : I ↦ residue O (Q (x, i) j)) ∈ S) :
    #s ≤ Fintype.card X * finrank (ResidueField O) S := by sorry

lemma prod_dvd_pow_sum_card {O I : Type*} [CommRing O] [DecidableRel fun y z : O ↦ y ∣ z]
    [Fintype I] {t : I → O} {w : O} {x : ℕ} (ht : ∀ i : I, t i ∣ w ^ x) :
    ∏ i : I, t i ∣ w ^ ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by sorry

lemma pow_sub_dvd_of_pow_dvd_pow_mul {O : Type} [CommRing O] [IsDomain O] {w x : O} (hw : w ≠ 0)
    {m d : ℕ} (h_dvd : w ^ m ∣ w ^ d * x) : w ^ (m - d) ∣ x := by sorry

section Lattices

open Nat

variable {N k n : ℕ} [NeZero N] (O K : Type) [CommRing O] [CommRing K] [Algebra O K]

def dividedPowerCoeff (β : Exponents N k n) : ℕ :=
  n ! ^ N / ∏ s : ZMod N, ∏ b : Fin k, ((β s).val b)!

lemma dividedPowerCoeff_eq_prod_multinomial (β : Exponents N k n) :
    dividedPowerCoeff β = ∏ s : ZMod N, multinomial univ (β s).val := by sorry

variable (N k n) in

def monomialLattice : Submodule O (MvPolynomial (Fin k × ZMod N) K) :=
  Submodule.span O (Set.range fun β : Exponents N k n ↦ monomial (exponentOf β) (1 : K))

variable (N k n) in

def dividedPowerLattice : Submodule O (MvPolynomial (Fin k × ZMod N) K) :=
  Submodule.span O
    (Set.range fun β : Exponents N k n ↦ monomial (exponentOf β) (dividedPowerCoeff β : K))

theorem dividedPowerLattice_le_monomialLattice :
    dividedPowerLattice N k n O K ≤ monomialLattice N k n O K := by sorry

lemma symPowMatrix_mul_multinomial {σ O : Type} [Fintype σ] [DecidableEq σ] [CommRing O]
    [IsDomain O] [CharZero O] {n : ℕ} (A : Matrix σ σ O) (α β : Monomials σ n) :
    symPowMatrix n A α β * multinomial univ β.val =
      multinomial univ α.val * symPowMatrix n Aᵀ β α := by sorry

end Lattices

namespace FrobeniusCycle

section Edges
variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

lemma mem_translatesIn_iff {τ : Fin k → ℕ} {I : Ideal O} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} :
    v ∈ T.translatesIn n τ I B ↔ ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ v) β ∈ I := by sorry

lemma residue_mem_translatesIn [IsLocalRing O] {τ : Fin k → ℕ} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} (hv : v ∈ T.translatesIn n τ (maximalIdeal O) B) :
    (fun β : Exponents N k n ↦ residue O (v β)) ∈
      (T.map (residue O)).translatesIn n τ (⊥ : Ideal (ResidueField O)) B := by sorry

lemma polyAction_map_monomial {K : Type} [CommRing K] [Algebra O K] (g : GL (Fin k) W)
    (β : Exponents N k n) (c : O) :
    (T.map (algebraMap O K)).polyAction g (monomial (exponentOf β) (algebraMap O K c)) =
      ∑ α : Exponents N k n,
        monomial (exponentOf α) (algebraMap O K (T.letterRep n g α β * c)) := by sorry

theorem polyAction_mem_monomialLattice {K : Type} [CommRing K] [Algebra O K] (g : GL (Fin k) W)
    {h : MvPolynomial (Fin k × ZMod N) K} (h_mem : h ∈ monomialLattice N k n O K) :
    (T.map (algebraMap O K)).polyAction g h ∈ monomialLattice N k n O K := by sorry

theorem polyAction_mem_dividedPowerLattice [IsDomain O] [CharZero O] {K : Type} [CommRing K]
    [Algebra O K] (g : GL (Fin k) W) {h : MvPolynomial (Fin k × ZMod N) K}
    (h_mem : h ∈ dividedPowerLattice N k n O K) :
    (T.map (algebraMap O K)).polyAction g h ∈ dividedPowerLattice N k n O K := by sorry

def depthScaling (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ T.sqrtPrime ^ T.depth k n r β

lemma depthScaling_mulVec_apply (r : ℕ) (h : Exponents N k n → O) (β : Exponents N k n) :
    (T.depthScaling k n r *ᵥ h) β = T.sqrtPrime ^ T.depth k n r β * h β := by sorry

lemma depthScaling_eq_kroneckerPi (r : ℕ) :
    T.depthScaling k n r = kroneckerPi fun s : ZMod N ↦
      symPowMatrix n (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) := by sorry

lemma exists_depthScaling_mul_letterRep_eq {r : ℕ} {u : GL (Fin k) W}
    (hu : u ∈ parahoric W (twoBlock k r)) :
    ∃ A : Matrix (Exponents N k n) (Exponents N k n) O,
      T.depthScaling k n r * T.letterRep n u = A * T.depthScaling k n r := by sorry

omit [NeZero N] in

lemma letterMatrix_eq_zero_of_mem_levi {τ : Fin k → ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W τ)
    (s : ZMod N) {i j : Fin k} (hij : τ i ≠ τ j) : T.letterMatrix s g i j = 0 := by sorry

lemma commute_depthScaling_letterRep {r : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) :
    Commute (T.depthScaling k n r) (T.letterRep n g) := by sorry

def allEdgesForms (k n r : ℕ) : Submodule O (Exponents N k n → O) where
  carrier := {v : Exponents N k n → O | ∃ (m : ℕ) (h : Exponents N k n → O),
    T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ h ∧
    ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ (T.depthScaling k n r *ᵥ T.letterRep n g *ᵥ h) β}
  add_mem' := by
    rintro v v' ⟨m, h, hv, h_dvd⟩ ⟨m', h', hv', h_dvd'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • h + T.sqrtPrime ^ m • h', ?_, fun g β ↦ ?_⟩
    · simp only [mulVec_add, mulVec_smul, ← hv, ← hv', pow_add]
      module
    · simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add]
      exact dvd_add (by simpa [mul_comm] using mul_dvd_mul_left (T.sqrtPrime ^ m') (h_dvd g β))
        (mul_dvd_mul_left _ (h_dvd' g β))
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c v ⟨m, h, hv, h_dvd⟩
    refine ⟨m, c • h, ?_, fun g β ↦ ?_⟩
    · rw [mulVec_smul, ← hv, smul_comm]
    · simpa only [mulVec_smul, Pi.smul_apply, smul_eq_mul] using (h_dvd g β).mul_left c

lemma depthScaling_mulVec_mem_allEdgesForms (r : ℕ) (h : Exponents N k n → O) :
    T.depthScaling k n r *ᵥ h ∈ T.allEdgesForms k n r := by sorry

def multinomialExponent (k : ℕ) : ℕ := k ^ 2 * (T.frobExp * N)

structure IsEdgePairing (b b' : Exponents N k n → O) : Prop where

  adjoint : ∀ (g : GL (Fin k) W) (α β : Exponents N k n),
    b β * T.letterRep n (transposeGL g) β α = b α * T.letterRep n g α β

  mul_eq_pow : ∀ β : Exponents N k n, b β * b' β = (T.p : O) ^ (N * T.multinomialExponent k)

lemma IsEdgePairing.dotProduct_letterRep_mulVec {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (g : GL (Fin k) W)
    (h h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * T.letterRep n g *ᵥ h) = (T.letterRep n (transposeGL g) *ᵥ h') ⬝ᵥ (b * h) := by sorry

lemma IsEdgePairing.pairing_mul_eq_pow_mul_dotProduct {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (η h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * (b' * η)) = (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ η := by sorry

lemma exists_isEdgePairing [IsDomain O] [ValuationRing O] [CharZero O] (hp : ¬IsUnit (T.p : O))
    (hn : n < T.q) : ∃ b b' : Exponents N k n → O, T.IsEdgePairing b b' := by sorry

section Global

variable {X E : Type*} [Fintype X] [DecidableEq X]

def edgeRestriction (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Matrix (E × Exponents N k n) (X × Exponents N k n) O :=
  of fun (x : E × Exponents N k n) (y : X × Exponents N k n) ↦
    if src x.1 = y.1 then (T.depthScaling k n r * T.letterRep n (g x.1)) x.2 y.2 else 0

def originFunctions (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Submodule O (E × Exponents N k n → O) where
  carrier := {ψ : E × Exponents N k n → O | ∃ (m : ℕ) (φ : X × Exponents N k n → O),
    T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ}
  add_mem' := by
    rintro ψ ψ' ⟨m, φ, hψ⟩ ⟨m', φ', hψ'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • φ + T.sqrtPrime ^ m • φ', ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_smul, ← hψ, ← hψ', pow_add]
    module
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c ψ ⟨m, φ, hψ⟩
    exact ⟨m, c • φ, by rw [mulVec_smul, ← hψ, smul_comm]⟩

lemma edgeRestriction_mulVec_apply {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (φ : X × Exponents N k n → O) (e : E) (β : Exponents N k n) :
    (T.edgeRestriction n r src g *ᵥ φ) (e, β) =
      (T.depthScaling k n r *ᵥ T.letterRep n (g e) *ᵥ
        fun α : Exponents N k n ↦ φ (src e, α)) β := by sorry

omit [Fintype X] in

lemma transpose_edgeRestriction_mulVec [Fintype E] {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (ψ : E × Exponents N k n → O) (x : X) (α : Exponents N k n) :
    ((T.edgeRestriction n r src g)ᵀ *ᵥ ψ) (x, α) = ∑ e : E with src e = x,
      ((T.depthScaling k n r * T.letterRep n (g e))ᵀ *ᵥ
        fun β : Exponents N k n ↦ ψ (e, β)) α := by sorry

lemma dvd_depthScaling_mulVec_of_dvd_edgeRestriction {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {z : O} {φ : X × Exponents N k n → O}
    (hz : ∀ x : E × Exponents N k n, z ∣ (T.edgeRestriction n r src g *ᵥ φ) x) (y : X)
    (γ : GL (Fin k) W) (β : Exponents N k n) :
    z ∣ (T.depthScaling k n r *ᵥ T.letterRep n γ *ᵥ fun α : Exponents N k n ↦ φ (y, α)) β := by sorry

lemma apply_mem_allEdgesForms {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {ψ : E × Exponents N k n → O} (hψ : ψ ∈ T.originFunctions n r src g) (e : E) :
    (fun β : Exponents N k n ↦ ψ (e, β)) ∈ T.allEdgesForms k n r := by sorry

lemma dvd_of_forall_dvd_mul_inv_apply {I : Type*} [Fintype I] [DecidableEq I] (P : GL I O)
    {z c : O} {i : I} (h_col : ∀ j : I, z ∣ c * P⁻¹.val j i) : z ∣ c := by sorry

lemma exists_originFunctions_factorization_det_dvd [Fintype E] [DecidableEq E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [ValuationRing O]
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {x : ℕ} (h_depth : ∀ β : Exponents N k n, T.depth k n r β ≤ x) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      (∀ φ : X × Exponents N k n → O, Q *ᵥ φ ∈ T.originFunctions n r src g) ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ∑ δ ∈ range x,
        finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1))) := by sorry

lemma mulVec_mulVec_eq_self_of_mem_originFunctions [Fintype E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [CharZero O]
    {Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O}
    {R : Matrix (X × Exponents N k n) (E × Exponents N k n) O}
    {d : Matrix (X × Exponents N k n) (X × Exponents N k n) O} (hRQ : R * Q = 1)
    (hQd : Q * d = T.edgeRestriction n r src g) {ψ : E × Exponents N k n → O}
    (hψ : ψ ∈ T.originFunctions n r src g) :
    Q *ᵥ R *ᵥ ψ = ψ := by sorry

end Global

end Edges

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
variable (T : FrobeniusCycle N W O) [IsDomain O] [CharZero O]
variable {a r : Fin k}

lemma pow_add_dvd_of_le_defect {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by sorry

lemma pow_dvd_letterRep_mulVec_of_mem_allEdgesForms (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {j : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ j ∣ (T.letterRep n g *ᵥ v) β := by sorry

lemma allEdgesForms_le_defectConditions (ha : a < r) (c : ℕ) :
    T.allEdgesForms k n r ≤ T.defectConditions n a r (span {T.sqrtPrime ^ c})
      (3 * defectThreshold k c) := by sorry

lemma IsEdgePairing.pow_dvd_pairing_letterRep {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {c : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : defectThreshold k c < (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ c ∣ v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) := by sorry

end FrobeniusCycle

end New

end
